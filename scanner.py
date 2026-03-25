#!/usr/bin/env python3
"""
╔══════════════════════════════════════════════════════════════════════╗
║  MOMENTUM SCANNER  v5.0  —  7-Factor Confluence Engine              ║
║                                                                      ║
║  Indicators (all computed live from bar data):                       ║
║    VWAP   — price vs session volume-weighted avg → trend direction   ║
║    RSI14  — momentum strength (50-70 = trending, not exhausted)     ║
║    MACD   — 5/13/6 fast params for intraday speed                   ║
║    EMA    — 9/21 crossover → short-term trend                       ║
║    RVOL   — relative volume vs session avg (2x+ = confirmed)        ║
║    OBV    — on-balance volume → accumulation/distribution            ║
║    ROC    — rate of change acceleration (multi-timeframe)            ║
║                                                                      ║
║  Signal fires only when 4+/7 factors align (confluence gate)        ║
║  SELL fires when: drop 2%+ from peak + ask orders dominant          ║
║  False signal suppression: sell pressure must exceed 57% to SELL    ║
║                                                                      ║
║  Data sources:                                                       ║
║    Polygon A.* WebSocket — live per-second bars                      ║
║    Polygon REST /v2/snapshot — full market sweep every 60s           ║
║    Polygon REST /v2/reference/news — news info (display only)        ║
║    Polygon REST /v2/snapshot (bid/ask) — order book every 5s         ║
║                                                                      ║
║  Price range: $0.20 – $20.00                                         ║
║  Requires: Polygon Starter ($29/mo) for WebSocket                    ║
╚══════════════════════════════════════════════════════════════════════╝
  set POLYGON_API_KEY=your_key
  py -3.12 scanner.py
  open http://localhost:8765
"""

import asyncio, json, os, time, threading, math
from collections import deque
from contextlib import asynccontextmanager
from datetime import datetime

import httpx, pytz, uvicorn
from fastapi import FastAPI, WebSocket, WebSocketDisconnect
from fastapi.responses import HTMLResponse
from polygon import WebSocketClient
from polygon.websocket.models import Market

# ─────────────────────────────────────────────────────────────────
# CONFIG
# ─────────────────────────────────────────────────────────────────
POLYGON_API_KEY = os.getenv("POLYGON_API_KEY", "YOUR_KEY_HERE")
HOST  = os.getenv("HOST",  "0.0.0.0")
PORT  = int(os.getenv("PORT", "8765"))
ET    = pytz.timezone("America/New_York")

MIN_PRICE   = 0.20
MAX_PRICE   = 20.00
TOP_N       = 10
PUSH_HZ     = 1.0     # browser push interval (seconds)
SNAP_HZ     = 5.0     # bid/ask snapshot interval
SWEEP_HZ    = 60.0    # full market sweep interval
NEWS_HZ     = 90.0    # news poll interval

# Signal thresholds
MIN_CONFLUENCE = 4      # out of 7 factors needed for BUY
SELL_DROP_PCT  = 2.0    # % drop from peak to trigger SELL check
SELL_ASK_RATIO = 0.57   # ask-side dominance to confirm SELL
BUY_CONFIRM    = 3      # consecutive ticks to confirm BUY
SELL_CONFIRM   = 2      # consecutive ticks to confirm SELL
MIN_RVOL       = 1.5    # minimum relative volume to qualify
MIN_DVOL_1M    = 500    # minimum dollar volume per minute

# Extended hold: if trending up for this many minutes, flag as "long hold"
LONG_HOLD_MINS = 5

# ─────────────────────────────────────────────────────────────────
# HELPERS
# ─────────────────────────────────────────────────────────────────
def get_session():
    h = datetime.now(ET)
    f = h.hour + h.minute / 60 + h.second / 3600
    if   4.0  <= f <  9.5:  return "PRE-MARKET",  "#d97706"
    elif 9.5  <= f < 16.0:  return "MARKET",       "#2563eb"
    elif 16.0 <= f < 20.0:  return "AFTER-HOURS",  "#7c3aed"
    return "CLOSED", "#6b7280"

def et_clock(): return datetime.now(ET).strftime("%H:%M:%S")

def ema_calc(values: list[float], period: int) -> float:
    """Exponential Moving Average — fast implementation."""
    if len(values) < period:
        return sum(values) / len(values) if values else 0.0
    k = 2 / (period + 1)
    e = sum(values[:period]) / period
    for v in values[period:]:
        e = v * k + e * (1 - k)
    return e

def rsi_calc(closes: list[float], period: int = 14) -> float:
    """RSI — Wilder smoothing."""
    if len(closes) < period + 1:
        return 50.0
    gains, losses = [], []
    for i in range(1, len(closes)):
        d = closes[i] - closes[i-1]
        gains.append(max(d, 0))
        losses.append(max(-d, 0))
    ag = sum(gains[:period]) / period
    al = sum(losses[:period]) / period
    for i in range(period, len(gains)):
        ag = (ag * (period - 1) + gains[i]) / period
        al = (al * (period - 1) + losses[i]) / period
    if al == 0: return 100.0
    rs = ag / al
    return 100 - 100 / (1 + rs)

def macd_calc(closes: list[float], fast=5, slow=13, sig=6):
    """MACD line, signal, histogram — fast intraday settings."""
    if len(closes) < slow:
        return 0.0, 0.0, 0.0
    e_fast  = ema_calc(closes, fast)
    e_slow  = ema_calc(closes, slow)
    macd_line = e_fast - e_slow
    # Signal line from recent MACD values
    macd_series = []
    for i in range(sig, len(closes)+1):
        ef = ema_calc(closes[:i], fast)
        es = ema_calc(closes[:i], slow)
        macd_series.append(ef - es)
    if len(macd_series) >= sig:
        sig_line = ema_calc(macd_series, sig)
    else:
        sig_line = macd_line
    return macd_line, sig_line, macd_line - sig_line


# ─────────────────────────────────────────────────────────────────
# SIGNAL STATE MACHINE
# ─────────────────────────────────────────────────────────────────
class SignalSM:
    __slots__ = ("confirmed", "_pend", "_cnt")
    def __init__(self):
        self.confirmed = "HOLD"; self._pend = "HOLD"; self._cnt = 0

    def tick(self, raw: str) -> str:
        if raw == self._pend: self._cnt += 1
        else: self._pend = raw; self._cnt = 1
        needed = BUY_CONFIRM if raw == "BUY" else SELL_CONFIRM
        if self._cnt >= needed: self.confirmed = raw
        return self.confirmed

    def reset(self):
        self.confirmed = "HOLD"; self._pend = "HOLD"; self._cnt = 0


# ─────────────────────────────────────────────────────────────────
# SYMBOL ENGINE  —  7-factor confluence
# ─────────────────────────────────────────────────────────────────
class Engine:
    def __init__(self, sym: str):
        self.sym        = sym
        self.bars       = deque(maxlen=900)   # 15 min of 1s bars
        self.news_score = 0.0
        self.news_head  = ""
        self.signal_sm  = SignalSM()
        self.score_hist = deque(maxlen=5)
        self.bid_sz     = 0
        self.ask_sz     = 0
        self._reset_sess("NONE")

    def _reset_sess(self, name: str):
        self.sess_name  = name
        self.sess_open  = 0.0
        self.sess_high  = 0.0
        self.sess_low   = 999_999.0
        self.sess_vol   = 0
        self.sess_dvol  = 0.0
        self.sess_start = 0.0
        self.upticks    = 0
        self.downticks  = 0
        self.last_close = 0.0
        self.peak_price = 0.0
        self.peak_pct   = 0.0
        self.obv        = 0.0     # on-balance volume running total
        self.vwap_sum   = 0.0     # cumulative(price*vol)
        self.vwap_vol   = 0       # cumulative vol for VWAP

    def reset_session(self, name: str):
        self.bars.clear()
        self._reset_sess(name)
        self.signal_sm.reset()
        self.score_hist.clear()

    def ingest(self, ts, open_, high, low, close, vol):
        if not (MIN_PRICE <= close <= MAX_PRICE) or close <= 0 or vol < 0:
            return

        # Tick direction
        if self.last_close > 0:
            if   close > self.last_close: self.upticks   += 1; self.obv += vol
            elif close < self.last_close: self.downticks += 1; self.obv -= vol

        # VWAP accumulation
        tp = (high + low + close) / 3     # typical price
        self.vwap_sum += tp * vol
        self.vwap_vol += vol

        self.bars.append((ts, close, high, low, vol))
        self.sess_vol  += vol
        self.sess_dvol += close * vol
        self.last_close = close

        if not self.sess_open:
            self.sess_open  = close
            self.sess_start = ts

        if close > self.sess_high: self.sess_high = close
        if close < self.sess_low:  self.sess_low  = close
        if close > self.peak_price:
            self.peak_price = close
            self.peak_pct   = (close - self.sess_open) / self.sess_open * 100 \
                              if self.sess_open else 0.0

    def _p(self, now: float, secs: float) -> float:
        if not self.bars: return 0.0
        t = now - secs; best = self.bars[-1][1]; bd = float("inf")
        for ts, c, *_ in self.bars:
            d = abs(ts - t)
            if d < bd: bd = d; best = c
        return best

    # ── Core compute ────────────────────────────────────────────
    def compute(self, now: float) -> dict | None:
        if len(self.bars) < 14 or not self.sess_open:
            return None
        price = self.bars[-1][1]
        if not (MIN_PRICE <= price <= MAX_PRICE):
            return None

        closes = [b[1] for b in self.bars]
        so     = self.sess_open

        # ── Multi-timeframe gains ────────────────────────────────
        p1m   = self._p(now, 60);   g1m  = (price-p1m)  / p1m  * 100 if p1m  else 0.0
        p5m   = self._p(now, 300);  g5m  = (price-p5m)  / p5m  * 100 if p5m  else g1m
        p10m  = self._p(now, 600);  g10m = (price-p10m) / p10m * 100 if p10m else g5m
        p30s  = self._p(now, 30);   g30s = (price-p30s) / p30s * 100 if p30s else 0.0
        gsess = (price - so) / so * 100

        # Need at least 2% in 1 min to qualify
        if g1m < 2.0: return None

        # ── VWAP ────────────────────────────────────────────────
        vwap    = self.vwap_sum / self.vwap_vol if self.vwap_vol > 0 else price
        vwap_pct= (price - vwap) / vwap * 100
        above_vwap = price > vwap                         # Factor 1

        # ── RSI (14) ─────────────────────────────────────────────
        rsi = rsi_calc(closes[-50:], 14)
        # For momentum: RSI 50-80 = trending bullish (not overbought, not stalling)
        rsi_bull = 48 <= rsi <= 82                        # Factor 2

        # ── MACD (5,13,6) ────────────────────────────────────────
        macd_l, macd_s, macd_h = macd_calc(closes[-60:], 5, 13, 6)
        macd_bull = macd_l > macd_s and macd_h > 0       # Factor 3

        # ── EMA crossover (9/21) ─────────────────────────────────
        ema9  = ema_calc(closes, 9)
        ema21 = ema_calc(closes, 21)
        ema_bull = ema9 > ema21                           # Factor 4

        # ── Relative Volume ──────────────────────────────────────
        win1m  = [b for b in self.bars if b[0] >= now - 60]
        vol1m  = sum(b[4] for b in win1m)
        dvol1m = sum(b[1]*b[4] for b in win1m)
        elapsed = max(now - self.sess_start, 1.0)
        avg60   = self.sess_vol / elapsed * 60
        rvol    = vol1m / avg60 if avg60 > 0 else 1.0
        rvol_bull = rvol >= MIN_RVOL                      # Factor 5

        # ── OBV trend ────────────────────────────────────────────
        # OBV is positive and rising = accumulation
        recent_bars = list(self.bars)[-20:]
        obv_recent  = sum((b[4] if i > 0 and b[1] >= recent_bars[i-1][1] else -b[4])
                          for i, b in enumerate(recent_bars))
        obv_bull = obv_recent > 0 and self.obv > 0       # Factor 6

        # ── Rate of Change acceleration ──────────────────────────
        rate_1m = g1m   / 60.0
        rate_5m = g5m   / 300.0 if g5m  > 0 else 0.0
        rate_10m= g10m  / 600.0 if g10m > 0 else 0.0
        # Accelerating if 1m rate > 5m rate (speeding up)
        roc_bull = rate_1m > max(rate_5m, 0.0001) * 1.05  # Factor 7

        # ── Confluence score ─────────────────────────────────────
        factors = [above_vwap, rsi_bull, macd_bull, ema_bull, rvol_bull, obv_bull, roc_bull]
        confluence = sum(factors)
        factor_detail = {
            "vwap": above_vwap, "rsi": rsi_bull, "macd": macd_bull,
            "ema": ema_bull, "rvol": rvol_bull, "obv": obv_bull, "roc": roc_bull
        }

        # ── Order flow ──────────────────────────────────────────
        total_q = self.bid_sz + self.ask_sz
        if total_q >= 10:
            op = self.bid_sz / total_q
            sp = self.ask_sz / total_q
        else:
            total_t = self.upticks + self.downticks
            op = self.upticks / total_t if total_t > 0 else 0.5
            sp = 1 - op

        buy_pct  = round(op * 100)
        sell_pct = 100 - buy_pct

        # ── From peak ────────────────────────────────────────────
        from_peak = (price - self.peak_price) / self.peak_price * 100 \
                    if self.peak_price else 0.0

        # ── Uptick streak ────────────────────────────────────────
        recent6 = list(self.bars)[-6:]
        streak  = 0
        for i in range(len(recent6)-1, 0, -1):
            if recent6[i][1] >= recent6[i-1][1]: streak += 1
            else: break

        # ── Extended hold: trending up for 5+ minutes ────────────
        long_hold = (g5m >= 4.0 and g10m >= 2.0 and ema_bull and above_vwap)

        # ── Raw signal ───────────────────────────────────────────
        raw = self._raw_signal(confluence, g1m, g30s, op, sp, from_peak, dvol1m)
        signal = self.signal_sm.tick(raw)

        # ── Composite momentum score (0-100) ─────────────────────
        score = min(100.0, max(0.0, (
            confluence / 7.0    * 25  +   # 25 pts: indicator confluence
            min(g1m/8.0*25,25)        +   # 25 pts: 1m speed
            min(dvol1m/15000*15,15)   +   # 15 pts: dollar volume
            max((op-0.5)*20,0)        +   # 10 pts: buy dominance
            min(rvol/8.0*10,10)       +   # 10 pts: relative volume
            min(g5m/10.0*10,10)       +   # 10 pts: sustained 5m
            (5.0 if roc_bull else 0)      # 5 pts:  accelerating
        )))
        self.score_hist.append(score)
        smooth_score = sum(self.score_hist) / len(self.score_hist)

        # ── Rising star check ─────────────────────────────────────
        is_rs = (gsess >= 5.0 and -8.0 <= from_peak <= -1.5 and
                 op >= 0.52 and g30s >= 0.5 and confluence >= 3)

        return {
            "sym":        self.sym,
            "price":      round(price, 4),
            "g30s":       round(g30s,  2),
            "g1m":        round(g1m,   2),
            "g5m":        round(g5m,   2),
            "g10m":       round(g10m,  2),
            "gsess":      round(gsess, 2),
            "peak":       round(self.peak_pct, 1),
            "from_peak":  round(from_peak, 2),
            "vwap":       round(vwap, 4),
            "vwap_pct":   round(vwap_pct, 2),
            "rsi":        round(rsi, 1),
            "macd_h":     round(macd_h, 4),
            "ema9":       round(ema9, 4),
            "ema21":      round(ema21, 4),
            "rvol":       round(rvol, 1),
            "obv_dir":    1 if obv_recent > 0 else -1,
            "dvol1m":     int(dvol1m),
            "confluence": confluence,
            "factors":    factor_detail,
            "buy_pct":    buy_pct,
            "sell_pct":   sell_pct,
            "op":         round(op, 3),
            "sp":         round(sp, 3),
            "streak":     streak,
            "score":      round(smooth_score, 1),
            "signal":     signal,
            "long_hold":  long_hold,
            "news_score": round(self.news_score, 2),
            "news_head":  self.news_head[:80],
            "bid_sz":     self.bid_sz,
            "ask_sz":     self.ask_sz,
            "is_rs":      is_rs,
            "spark":      [round(b[1], 4) for b in list(self.bars)[-30:]],
        }

    @staticmethod
    def _raw_signal(confluence, g1m, g30s, op, sp, from_peak, dvol1m) -> str:
        if dvol1m < MIN_DVOL_1M: return "HOLD"

        # SELL: meaningful drop from peak AND sell orders actually heavy
        if from_peak <= -SELL_DROP_PCT and sp >= SELL_ASK_RATIO: return "SELL"
        if g30s <= -1.5 and sp >= SELL_ASK_RATIO + 0.05:         return "SELL"

        # False signal suppression: dipped but not enough sellers → wait
        if from_peak <= -1.5 and sp >= 0.52 and op < 0.50:        return "HOLD"

        # BUY: confluence gate (4+ of 7 indicators aligned)
        if confluence >= MIN_CONFLUENCE and g1m >= 2.0 and op >= 0.52: return "BUY"
        if confluence >= 3 and g1m >= 3.0 and op >= 0.55:              return "BUY"

        return "HOLD"


# ─────────────────────────────────────────────────────────────────
# GLOBAL STATE
# ─────────────────────────────────────────────────────────────────
engines:      dict[str, Engine] = {}
clients:      list[WebSocket]   = []
top10_cache:  list[dict]        = []
watchlist_cache: list[dict]     = []
_watchlist:   dict[str, dict]   = {}   # sym → stored state when SELL fired
stats = {"bars": 0, "errors": 0, "connected": False, "symbols": 0, "sweep_syms": 0}
_lock = threading.Lock()


# ─────────────────────────────────────────────────────────────────
# SESSION RESET
# ─────────────────────────────────────────────────────────────────
def reset_all(session_name: str):
    with _lock:
        for e in engines.values():
            e.reset_session(session_name)
    _watchlist.clear()
    print(f"[Reset] {session_name} — all engines reset")


# ─────────────────────────────────────────────────────────────────
# POLYGON WEBSOCKET (live 1s bars)
# ─────────────────────────────────────────────────────────────────
def on_bars(msgs):
    for m in msgs:
        try:
            sym = m.symbol
            ts  = m.end_timestamp / 1000.0
            with _lock:
                if sym not in engines: engines[sym] = Engine(sym)
                engines[sym].ingest(
                    ts,
                    getattr(m, "open",  m.close),
                    getattr(m, "high",  m.close),
                    getattr(m, "low",   m.close),
                    m.close, m.volume or 0,
                )
            stats["bars"] += 1
        except Exception:
            stats["errors"] += 1

def run_polygon():
    stats["connected"] = False
    while True:
        try:
            wsc = WebSocketClient(
                api_key=POLYGON_API_KEY, market=Market.Stocks,
                subscriptions=["A.*"],
            )
            stats["connected"] = True
            print("[Polygon WS] Connected — streaming A.*")
            wsc.run(handle_msg=on_bars)
        except Exception as e:
            stats["connected"] = False
            print(f"[Polygon WS] {e} — retry 5s")
            time.sleep(5)


# ─────────────────────────────────────────────────────────────────
# REST POLLER  —  sweep + bid/ask + news
# ─────────────────────────────────────────────────────────────────
async def rest_poller():
    last_sweep = 0.0
    last_news  = 0.0
    snap_ts    = 0.0

    async with httpx.AsyncClient(timeout=12.0) as http:
        while True:
            await asyncio.sleep(1.0)
            now = time.time()

            # ── Full market sweep every 60s ───────────────────────
            # One REST call → all US stocks → inject qualifying ones
            if now - last_sweep >= SWEEP_HZ:
                last_sweep = now
                url = (f"https://api.polygon.io/v2/snapshot/locale/us"
                       f"/markets/stocks/tickers?include_otc=false"
                       f"&apiKey={POLYGON_API_KEY}")
                try:
                    r = await http.get(url)
                    if r.status_code == 200:
                        found = 0
                        snap_ts = time.time()
                        for t in (r.json().get("tickers") or []):
                            sym  = t.get("ticker", "")
                            day  = t.get("day")      or {}
                            prev = t.get("prevDay")  or {}

                            close_px = float(day.get("c")  or 0)
                            prev_cl  = float(prev.get("c") or 0)
                            vol      = int(day.get("v")    or 0)

                            if not sym or close_px <= 0: continue
                            if not (MIN_PRICE <= close_px <= MAX_PRICE): continue
                            # Qualify: meaningful volume and some gain
                            if prev_cl > 0:
                                change_pct = (close_px - prev_cl) / prev_cl * 100
                            else:
                                change_pct = 0.0
                            # Add to engine pool even if not yet qualifying —
                            # the WS will pick it up. But prime engines
                            # for stocks already moving.
                            if vol >= 10_000 or change_pct >= 1.0:
                                with _lock:
                                    if sym not in engines:
                                        engines[sym] = Engine(sym)
                                        found += 1
                        stats["sweep_syms"] = len(engines)
                        print(f"[Sweep] {len(engines)} symbols tracked, {found} new")
                except Exception as e:
                    print(f"[Sweep] Error: {e}")

            # ── Bid/ask snapshot every 5s ─────────────────────────
            if now - snap_ts >= SNAP_HZ:
                snap_ts = now
                with _lock:
                    # Poll top symbols + watchlist symbols
                    active = list(engines.keys())[:60]
                chunk = ",".join(active)
                if chunk:
                    url = (f"https://api.polygon.io/v2/snapshot/locale/us"
                           f"/markets/stocks/tickers?tickers={chunk}"
                           f"&apiKey={POLYGON_API_KEY}")
                    try:
                        r = await http.get(url)
                        if r.status_code == 200:
                            for t in (r.json().get("tickers") or []):
                                sym = t.get("ticker", "")
                                q   = t.get("lastQuote") or {}
                                with _lock:
                                    e = engines.get(sym)
                                    if e:
                                        e.bid_sz = int(q.get("p", 0) or 0)
                                        e.ask_sz = int(q.get("s", 0) or 0)
                    except Exception:
                        pass

            # ── News every 90s (info only, never affects signal) ──
            if now - last_news >= NEWS_HZ:
                last_news = now
                with _lock:
                    cands = [s for s, e in engines.items() if e.sess_open > 0][:12]
                for sym in cands:
                    url = (f"https://api.polygon.io/v2/reference/news"
                           f"?ticker={sym}&limit=2&order=desc"
                           f"&apiKey={POLYGON_API_KEY}")
                    try:
                        r = await http.get(url)
                        if r.status_code == 200:
                            arts = r.json().get("results") or []
                            sc, hd = _parse_news(arts)
                            with _lock:
                                e = engines.get(sym)
                                if e: e.news_score = sc; e.news_head = hd
                    except Exception:
                        pass
                    await asyncio.sleep(0.12)

def _parse_news(arts):
    if not arts: return 0.0, ""
    title = (arts[0].get("title") or "").lower()
    pos = sum(1 for w in ["surge","soar","rally","beat","jump","rise","gain",
                           "record","approve","strong","upgrade","bullish"] if w in title)
    neg = sum(1 for w in ["plunge","crash","fall","miss","cut","drop","loss",
                           "decline","weak","fail","bearish","downgrade","probe"] if w in title)
    s = min(1.0, pos*0.35) if pos > neg else (max(-1.0, -neg*0.35) if neg > pos else 0.0)
    return s, arts[0].get("title", "")


# ─────────────────────────────────────────────────────────────────
# SCAN + PUSH LOOP
# ─────────────────────────────────────────────────────────────────
async def scan_loop():
    global top10_cache, watchlist_cache
    prev_sess = ""

    while True:
        await asyncio.sleep(PUSH_HZ)
        now = time.time()
        session, color = get_session()

        # ── Session transition → reset everything ────────────────
        if session != prev_sess:
            prev_sess = session
            reset_all(session)
            msg = json.dumps({"t":"session_change","session":session,"color":color,"clock":et_clock()})
            for ws in list(clients):
                try: await ws.send_text(msg)
                except Exception: pass

        # ── Compute all symbols ──────────────────────────────────
        results = []
        with _lock: syms = list(engines.keys())

        for sym in syms:
            with _lock: eng = engines.get(sym)
            if not eng: continue
            m = eng.compute(now)
            if m is None: continue
            results.append(m)

            # Manage watchlist
            if m["signal"] == "SELL" and sym not in _watchlist:
                _watchlist[sym] = dict(m); _watchlist[sym]["watch_since"] = now
            elif m["signal"] == "BUY" and sym in _watchlist:
                del _watchlist[sym]   # re-entered → remove from watchlist

        results.sort(key=lambda x: x["score"], reverse=True)
        watch_set = set(_watchlist.keys())
        top10 = [m for m in results if m["sym"] not in watch_set][:TOP_N]
        top10_cache = top10

        # Update watchlist entries with fresh data
        wl = []
        for sym, stored in list(_watchlist.items()):
            with _lock: eng = engines.get(sym)
            if not eng: continue
            fresh = eng.compute(now)
            if fresh:
                fresh["watch_since"]   = stored.get("watch_since", now)
                fresh["peak_at_sell"]  = stored.get("peak", 0)
                wl.append(fresh)
            elif now - stored.get("watch_since", now) > 600:
                del _watchlist[sym]

        # Rising stars: not in top10, dipped and recovering
        rs_cands = [m for m in results
                    if m["is_rs"] and m["sym"] not in {t["sym"] for t in top10}]
        rs_cands.sort(key=lambda x: x["gsess"], reverse=True)
        watchlist_cache = wl

        stats["symbols"] = len(engines)

        payload = json.dumps({
            "t":         "update",
            "session":   session,
            "color":     color,
            "clock":     et_clock(),
            "tracked":   stats["symbols"],
            "found":     len(results),
            "bars":      stats["bars"],
            "connected": stats["connected"],
            "top10":     top10,
            "watchlist": wl[:10],
            "rs":        rs_cands[:8],
        })

        dead = []
        for ws in clients:
            try: await ws.send_text(payload)
            except Exception: dead.append(ws)
        for ws in dead:
            if ws in clients: clients.remove(ws)


# ─────────────────────────────────────────────────────────────────
# FASTAPI
# ─────────────────────────────────────────────────────────────────
@asynccontextmanager
async def lifespan(app: FastAPI):
    threading.Thread(target=run_polygon, daemon=True).start()
    asyncio.create_task(rest_poller())
    asyncio.create_task(scan_loop())
    yield

app = FastAPI(title="Momentum Scanner", lifespan=lifespan)

@app.get("/", response_class=HTMLResponse)
async def root(): return HTML

@app.websocket("/ws")
async def ws_ep(ws: WebSocket):
    await ws.accept(); clients.append(ws)
    sess, col = get_session()
    try:
        await ws.send_text(json.dumps({
            "t":"update","top10":top10_cache,"watchlist":watchlist_cache,"rs":[],
            "session":sess,"color":col,"clock":et_clock(),
            "tracked":stats["symbols"],"found":len(top10_cache),
            "bars":stats["bars"],"connected":stats["connected"],
        }))
    except Exception: pass
    try:
        while True: await ws.receive_text()
    except WebSocketDisconnect:
        if ws in clients: clients.remove(ws)

if __name__ == "__main__":
    uvicorn.run("scanner:app", host=HOST, port=PORT, reload=False)


# ─────────────────────────────────────────────────────────────────
# FRONTEND  —  2/3 scanner, 1/3 watchlist+rising stars
# ─────────────────────────────────────────────────────────────────
HTML = r"""<!DOCTYPE html>
<html lang="en">
<head>
<meta charset="UTF-8">
<meta name="viewport" content="width=device-width,initial-scale=1.0">
<title>Momentum Scanner v5</title>
<link rel="preconnect" href="https://fonts.googleapis.com">
<link href="https://fonts.googleapis.com/css2?family=Inter:wght@400;500;600;700&family=JetBrains+Mono:wght@400;500;600;700&display=swap" rel="stylesheet">
<style>
:root{
  --bg:#eef0f5;--S:#fff;--S2:#f7f9fc;--S3:#f0f2f7;
  --B:#e2e6ed;--B2:#cdd3de;
  --T:#0f1729;--T2:#4b5a72;--T3:#9ca8bc;
  --G:#059669;--Gl:#d1fae5;--Gm:#6ee7b7;--Gd:#064e3b;
  --R:#dc2626;--Rl:#fee2e2;--Rm:#fca5a5;
  --A:#d97706;--Al:#fef3c7;--Am:#fcd34d;
  --Bl:#2563eb;--Bll:#dbeafe;--Blm:#93c5fd;
  --Pu:#7c3aed;--Pul:#ede9fe;--Pum:#c4b5fd;
  --sh:0 1px 3px rgba(0,0,0,.07),0 1px 2px rgba(0,0,0,.04);
  --sh2:0 6px 20px rgba(0,0,0,.10);
  --r:10px;--mono:'JetBrains Mono',monospace;--sans:'Inter',sans-serif;
}
*,*::before,*::after{box-sizing:border-box;margin:0;padding:0}
html,body{height:100%;overflow:hidden}
body{background:var(--bg);color:var(--T);font-family:var(--sans);font-size:12px;display:flex;flex-direction:column}

/* ── HEADER ──────────────────────────────────────────────── */
.hdr{background:var(--S);border-bottom:1px solid var(--B);padding:0 16px;display:flex;align-items:center;justify-content:space-between;height:48px;flex-shrink:0;box-shadow:var(--sh);z-index:100}
.logo{display:flex;align-items:center;gap:8px;font-size:14px;font-weight:700}
.li{width:24px;height:24px;border-radius:6px;background:linear-gradient(135deg,#059669,#10b981);display:flex;align-items:center;justify-content:center;font-size:12px;color:#fff}
.hc{display:flex;align-items:center;gap:8px}
.sc{font-size:11px;font-weight:600;letter-spacing:.04em;padding:3px 10px;border-radius:20px;border:1.5px solid;transition:all .4s}
.hr{display:flex;align-items:center;gap:12px}
.ck{font-family:var(--mono);font-size:13px;font-weight:500;color:var(--T2)}
.dw{display:flex;align-items:center;gap:5px}
.dot{width:7px;height:7px;border-radius:50%;background:#cbd5e1;transition:background .3s}
.dot.on{background:var(--G);box-shadow:0 0 0 3px rgba(5,150,105,.2);animation:dp 2s infinite}
.dot.er{background:var(--R)}
@keyframes dp{0%,100%{opacity:1}50%{opacity:.4}}
.dlbl{font-size:11px;font-weight:500;color:var(--T3)}

/* ── BANNER ───────────────────────────────────────────────── */
.bnr{display:none;align-items:center;gap:10px;padding:7px 16px;font-size:12px;font-weight:500;border-bottom:1px solid;flex-shrink:0;animation:bni .4s ease}
.bnr.show{display:flex}
@keyframes bni{from{opacity:0;transform:translateY(-6px)}to{opacity:1;transform:none}}

/* ── STATS STRIP ─────────────────────────────────────────── */
.sts{display:grid;grid-template-columns:repeat(7,1fr);gap:1px;background:var(--B);border-bottom:1px solid var(--B);flex-shrink:0}
.sc2{background:var(--S);padding:7px 12px}
.sl{font-size:9px;font-weight:600;text-transform:uppercase;letter-spacing:.06em;color:var(--T3);margin-bottom:2px}
.sv{font-size:18px;font-weight:700;color:var(--T);line-height:1;font-family:var(--mono)}
.sv.g{color:var(--G)}.sv.a{color:var(--A)}.sv.b{color:var(--Bl)}
.ss2{font-size:10px;color:var(--T3);margin-top:1px}

/* ── CONTROLS ────────────────────────────────────────────── */
.ct{background:var(--S);border-bottom:1px solid var(--B);padding:5px 16px;display:flex;align-items:center;gap:12px;flex-wrap:wrap;flex-shrink:0}
.cg{display:flex;align-items:center;gap:6px}
.cl{font-size:9px;font-weight:700;text-transform:uppercase;letter-spacing:.07em;color:var(--T3)}
.tg{font-size:10px;font-weight:600;padding:3px 10px;border-radius:5px;border:1.5px solid var(--B2);background:var(--S2);color:var(--T2);cursor:pointer;transition:all .15s}
.tg.on{background:var(--Gl);border-color:var(--Gm);color:var(--G)}
.tg.pl{animation:tgp 1.1s ease}
@keyframes tgp{0%{box-shadow:0 0 0 0 rgba(5,150,105,.5)}70%{box-shadow:0 0 0 8px transparent}100%{}}
.vl{width:1px;height:18px;background:var(--B)}
.rg{display:flex;align-items:center;gap:6px}
input[type=range]{-webkit-appearance:none;width:75px;height:3px;background:var(--B2);border-radius:2px;outline:none;cursor:pointer}
input[type=range]::-webkit-slider-thumb{-webkit-appearance:none;width:13px;height:13px;border-radius:50%;background:var(--G);cursor:pointer}
.rv{font-family:var(--mono);font-size:11px;font-weight:600;color:var(--G);min-width:34px}
.sbt{font-size:10px;font-weight:600;padding:3px 10px;border-radius:5px;border:1.5px solid var(--B2);background:var(--S2);color:var(--T2);cursor:pointer;transition:all .15s}
.sbt.on{background:var(--Al);border-color:var(--Am);color:var(--A)}

/* ── MAIN LAYOUT ─────────────────────────────────────────── */
.lay{display:flex;flex:1;overflow:hidden;min-height:0}

/* LEFT (2/3) */
.lp{flex:2;overflow-y:auto;padding:12px;min-width:0;border-right:1px solid var(--B)}

/* RIGHT (1/3) */
.rp{flex:1;overflow-y:auto;padding:12px;min-width:220px;background:var(--S2)}

.pt{font-size:10px;font-weight:700;text-transform:uppercase;letter-spacing:.08em;color:var(--T3);margin-bottom:10px;display:flex;align-items:center;gap:7px}
.pc{background:var(--Gl);color:var(--G);font-size:9px;font-weight:700;padding:1px 6px;border-radius:10px}

/* ── CARD GRID ────────────────────────────────────────────── */
.cg2{display:grid;grid-template-columns:repeat(auto-fill,minmax(290px,1fr));gap:10px}

/* CARD */
.card{background:var(--S);border-radius:var(--r);border:1.5px solid var(--B);padding:12px;box-shadow:var(--sh);position:relative;transition:box-shadow .2s,border-color .2s;cursor:default}
.card:hover{box-shadow:var(--sh2)}
.card.sb{border-left:3px solid var(--G)}.card.ss{border-left:3px solid var(--R)}.card.sca{border-left:3px solid var(--A)}
.card.nc{animation:cni .35s cubic-bezier(.34,1.56,.64,1)}
@keyframes cni{from{opacity:0;transform:scale(.95) translateY(6px)}to{opacity:1;transform:none}}
.card.fl{animation:cfl .5s ease}
@keyframes cfl{0%{background:#ecfdf5}100%{background:var(--S)}}

.rk{position:absolute;top:9px;right:9px;font-family:var(--mono);font-size:10px;font-weight:700;padding:2px 7px;border-radius:11px;background:var(--S3);color:var(--T3);border:1px solid var(--B)}
.rk.r1{background:#fef9c3;color:#854d0e;border-color:#fde68a}
.rk.r2{background:#f1f5f9;color:#475569;border-color:#cbd5e1}
.rk.r3{background:#fff7ed;color:#9a3412;border-color:#fed7aa}

/* card header */
.ch{display:flex;align-items:flex-start;justify-content:space-between;margin-bottom:8px}
.sym{font-size:17px;font-weight:700;letter-spacing:-.2px}
.sub{display:flex;align-items:center;gap:6px;margin-top:2px}
.px{font-family:var(--mono);font-size:12px;color:var(--T2)}
.gb{font-family:var(--mono);font-size:11px;font-weight:700;padding:2px 8px;border-radius:5px}
.hot{background:var(--Gl);color:var(--G)}.warm{background:var(--Al);color:var(--A)}
.cool{background:var(--S3);color:var(--T2)}.neg{background:var(--Rl);color:var(--R)}
.pi{text-align:right;min-width:70px}
.pv{font-family:var(--mono);font-size:11px;font-weight:600;color:var(--G)}
.ps{font-size:10px;color:var(--T3);margin-top:1px}
.ps.wr{color:var(--R);font-weight:600}
.ps.hold-lbl{color:var(--Pu);font-weight:600;font-size:9px}

/* SCORE */
.sr{display:flex;align-items:center;gap:8px;margin-bottom:7px}
.sn{font-family:var(--mono);font-size:22px;font-weight:700;min-width:38px}
.sn.e{color:var(--G)}.sn.h{color:#059669}.sn.m{color:var(--A)}.sn.l{color:var(--T3)}
.sb2{flex:1}
.sbg{height:6px;background:var(--S3);border-radius:3px;overflow:hidden}
.sbf{height:100%;border-radius:3px;transition:width .7s cubic-bezier(.4,0,.2,1)}
.sbl{font-size:9px;font-weight:600;text-transform:uppercase;letter-spacing:.06em;color:var(--T3);margin-top:2px}

/* CONFLUENCE DOTS */
.cf{display:flex;align-items:center;gap:3px;margin-bottom:7px}
.cfl{font-size:9px;font-weight:600;text-transform:uppercase;letter-spacing:.06em;color:var(--T3);margin-right:4px}
.cfd{display:flex;gap:3px}
.dot2{width:12px;height:12px;border-radius:3px;border:1.5px solid}
.dot2.on{background:var(--G);border-color:var(--Gd)}
.dot2.off{background:var(--S3);border-color:var(--B2)}
.dot2.t{border-radius:50%}
.cf-num{font-family:var(--mono);font-size:11px;font-weight:700;color:var(--G);margin-left:4px}

/* INDICATORS GRID */
.ig{display:grid;grid-template-columns:repeat(4,1fr);gap:4px;margin-bottom:7px}
.im{background:var(--S3);border-radius:5px;padding:5px 4px;text-align:center}
.iv{font-family:var(--mono);font-size:10px;font-weight:600}
.iv.u{color:var(--G)}.iv.d{color:var(--R)}.iv.n{color:var(--T2)}.iv.w{color:var(--A)}
.il{font-size:8px;font-weight:600;text-transform:uppercase;letter-spacing:.05em;color:var(--T3);margin-top:1px}

/* TIMEFRAMES */
.tf{display:grid;grid-template-columns:repeat(4,1fr);gap:4px;margin-bottom:7px}
.tm{background:var(--S3);border-radius:5px;padding:5px 4px;text-align:center}
.tv{font-family:var(--mono);font-size:10px;font-weight:600}
.tv.u{color:var(--G)}.tv.d{color:var(--R)}
.tl{font-size:8px;font-weight:600;text-transform:uppercase;letter-spacing:.05em;color:var(--T3);margin-top:1px}

/* ORDER FLOW BAR */
.of{margin-bottom:7px}
.ofh{display:flex;justify-content:space-between;align-items:center;margin-bottom:3px}
.oft{font-size:9px;font-weight:700;text-transform:uppercase;letter-spacing:.06em;color:var(--T3)}
.ofd{font-size:9px;color:var(--T3);font-family:var(--mono)}
.ofbg{height:9px;background:var(--Rl);border-radius:5px;overflow:hidden;position:relative}
.off{height:100%;background:linear-gradient(90deg,#059669,#10b981);border-radius:5px;transition:width .5s}
.ofm{position:absolute;left:50%;top:0;bottom:0;width:1px;background:rgba(255,255,255,.6)}
.ofn{display:flex;justify-content:space-between;margin-top:2px}
.bnn{font-size:10px;font-weight:700;color:var(--G);font-family:var(--mono)}
.snn{font-size:10px;font-weight:700;color:var(--R);font-family:var(--mono)}

/* SPARK */
.spkr{margin-bottom:7px}

/* NEWS */
.nwr{display:flex;align-items:flex-start;gap:5px;margin-bottom:7px}
.nb{font-size:8px;font-weight:700;letter-spacing:.06em;padding:2px 6px;border-radius:4px;border:1px solid;flex-shrink:0;margin-top:1px}
.np{background:var(--Gl);color:var(--Gd);border-color:var(--Gm)}
.nn{background:var(--Rl);color:#991b1b;border-color:var(--Rm)}
.nu{background:var(--S3);color:var(--T3);border-color:var(--B2)}
.nt{font-size:9px;color:var(--T3);line-height:1.4}

/* BUY/SELL BUTTONS */
.ar{display:grid;grid-template-columns:1fr 1fr;gap:6px}
.ab{display:flex;align-items:center;justify-content:center;gap:5px;padding:9px 0;border-radius:7px;border:2px solid;font-size:12px;font-weight:700;cursor:pointer;transition:all .2s;flex-direction:column}
.ab:active{transform:scale(.97)}
.ai{font-size:13px;margin-bottom:1px}
.at{font-size:11px;font-weight:700}
.as2{font-size:8px;font-weight:500;opacity:.7}
.aby{background:var(--S3);border-color:var(--B2);color:var(--T3)}
.aby.lit{background:var(--Gl);border-color:var(--G);color:var(--G);box-shadow:0 0 0 3px rgba(5,150,105,.12);animation:bg 1.6s ease-in-out infinite}
@keyframes bg{0%,100%{box-shadow:0 0 0 3px rgba(5,150,105,.12)}50%{box-shadow:0 0 0 7px rgba(5,150,105,.22)}}
.aby.lit .ai{animation:bb .7s ease infinite alternate}
@keyframes bb{from{transform:translateY(0)}to{transform:translateY(-3px)}}
.asl{background:var(--S3);border-color:var(--B2);color:var(--T3)}
.asl.lit{background:var(--Rl);border-color:var(--R);color:var(--R);box-shadow:0 0 0 3px rgba(220,38,38,.12);animation:sg .9s ease-in-out infinite}
@keyframes sg{0%,100%{box-shadow:0 0 0 3px rgba(220,38,38,.12)}50%{box-shadow:0 0 0 8px rgba(220,38,38,.22)}}
.asl.lit .ai{animation:ss .4s ease infinite}
@keyframes ss{0%,100%{transform:rotate(0)}25%{transform:rotate(-8deg)}75%{transform:rotate(8deg)}}
.aca{background:var(--Al);border-color:var(--Am);color:var(--A)}
.aca.lit{border-color:var(--A);box-shadow:0 0 0 3px rgba(217,119,6,.15)}
/* LONG HOLD indicator */
.lh-badge{display:inline-flex;align-items:center;gap:4px;font-size:9px;font-weight:700;padding:2px 8px;border-radius:12px;background:var(--Pul);color:var(--Pu);border:1px solid var(--Pum);margin-top:5px}

/* FLAGS */
.fl{display:flex;gap:3px;flex-wrap:wrap;margin-top:5px}
.fg{font-size:8px;font-weight:700;letter-spacing:.06em;padding:2px 6px;border-radius:4px;border:1px solid}
.fa{background:var(--Gl);color:var(--Gd);border-color:var(--Gm)}
.fh{background:#fef9c3;color:#854d0e;border-color:#fde68a}
.fv{background:var(--Bll);color:var(--Bl);border-color:var(--Blm)}
.fe{background:var(--Pul);color:var(--Pu);border-color:var(--Pum)}
.fw{background:var(--Al);color:#92400e;border-color:var(--Am)}

/* ── RIGHT PANEL ─────────────────────────────────────────── */
.tabs{display:flex;gap:1px;background:var(--B);border-radius:7px;overflow:hidden;margin-bottom:10px}
.tab{flex:1;padding:5px;text-align:center;font-size:10px;font-weight:600;color:var(--T3);cursor:pointer;background:var(--S2);transition:all .15s}
.tab.on{background:var(--S);color:var(--T)}

/* WATCHLIST CARD */
.wc{background:var(--S);border-radius:8px;border:1.5px solid var(--B);padding:10px;margin-bottom:7px;box-shadow:var(--sh)}
.wc.re{border-color:var(--Gm);background:linear-gradient(135deg,#fff,#f0fdf4)}
.wc.sa{border-color:var(--Rm)}
.wh{display:flex;justify-content:space-between;align-items:center;margin-bottom:6px}
.ws2{font-size:14px;font-weight:700}
.wp{font-family:var(--mono);font-size:11px;color:var(--T2)}
.wg{display:grid;grid-template-columns:repeat(3,1fr);gap:3px;margin-bottom:6px}
.wm{text-align:center;background:var(--S3);border-radius:5px;padding:4px 3px}
.wmv{font-family:var(--mono);font-size:10px;font-weight:600}
.wmv.u{color:var(--G)}.wmv.d{color:var(--R)}.wmv.a{color:var(--A)}
.wml{font-size:8px;color:var(--T3);text-transform:uppercase;letter-spacing:.05em;margin-top:1px}
.wob{height:6px;background:var(--Rl);border-radius:3px;overflow:hidden;margin-bottom:5px}
.wof{height:100%;background:var(--G);border-radius:3px;transition:width .5s}
/* mini confluence dots for watchlist */
.wcf{display:flex;gap:2px;margin-bottom:5px}
.wcfd{width:9px;height:9px;border-radius:2px;border:1px solid}
.wcfd.on{background:var(--G);border-color:var(--Gd)}
.wcfd.off{background:var(--S3);border-color:var(--B2)}
.wsig{font-size:9px;font-weight:700;letter-spacing:.06em;padding:2px 8px;border-radius:4px;border:1px solid;display:inline-block}
.wsb{background:var(--Gl);color:var(--Gd);border-color:var(--Gm)}
.wss{background:var(--Rl);color:#991b1b;border-color:var(--Rm)}
.wsc{background:var(--Al);color:#92400e;border-color:var(--Am)}
.wsh{background:var(--S3);color:var(--T3);border-color:var(--B2)}
.wnw{font-size:9px;color:var(--T3);margin-top:4px;line-height:1.3}
.spark-wl{margin-bottom:5px}

/* EMPTY STATE */
.ew{display:flex;flex-direction:column;align-items:center;justify-content:center;padding:50px 16px;text-align:center}
.er{width:44px;height:44px;border-radius:50%;border:2px solid var(--Gm);position:relative;margin-bottom:14px}
.er::after{content:'';position:absolute;inset:-9px;border-radius:50%;border:1.5px solid var(--G);animation:ro 2s ease-out infinite;opacity:0}
@keyframes ro{0%{opacity:.5;transform:scale(1)}100%{opacity:0;transform:scale(1.7)}}
.ed{width:12px;height:12px;background:var(--G);border-radius:50%;position:absolute;top:50%;left:50%;transform:translate(-50%,-50%);animation:dp 1.5s ease-in-out infinite}
.et{font-size:13px;font-weight:600;color:var(--T2);margin-bottom:4px}
.es{font-size:11px;color:var(--T3)}

/* FOOTER */
.ft{padding:6px 16px;border-top:1px solid var(--B);background:var(--S);display:flex;gap:12px;align-items:center;flex-wrap:wrap;flex-shrink:0;font-size:9px;color:var(--T3)}
.ft strong{color:var(--T2)}
::-webkit-scrollbar{width:5px;height:5px}
::-webkit-scrollbar-track{background:var(--bg)}
::-webkit-scrollbar-thumb{background:var(--B2);border-radius:3px}
</style>
</head>
<body>

<div class="hdr">
  <div class="logo"><div class="li">⚡</div>Momentum Scanner <span style="font-size:10px;color:var(--T3);font-weight:400;margin-left:4px">v5 · 7-Factor Confluence</span></div>
  <div class="hc"><div class="sc" id="sessChip">CONNECTING</div></div>
  <div class="hr"><div class="ck" id="ck">--:--:--</div><div class="dw"><div class="dot" id="dot"></div><div class="dlbl" id="dlbl">OFFLINE</div></div></div>
</div>

<div class="bnr" id="bnr"><span id="bi"></span><span id="bt"></span></div>

<div class="sts">
  <div class="sc2"><div class="sl">Session</div><div class="sv" id="ssSess" style="font-size:12px;line-height:1.8">—</div></div>
  <div class="sc2"><div class="sl">Tracked</div><div class="sv b" id="ssTrack">—</div><div class="ss2">symbols</div></div>
  <div class="sc2"><div class="sl">Active</div><div class="sv g" id="ssFound">—</div><div class="ss2">qualifying</div></div>
  <div class="sc2"><div class="sl">Best 1m</div><div class="sv g" id="ssBest">—</div><div class="ss2" id="ssBestSym">—</div></div>
  <div class="sc2"><div class="sl">Best 5m</div><div class="sv g" id="ssBest5">—</div><div class="ss2" id="ssBest5Sym">—</div></div>
  <div class="sc2"><div class="sl">Watchlist</div><div class="sv a" id="ssWL">0</div><div class="ss2">monitoring</div></div>
  <div class="sc2"><div class="sl">Feed bars</div><div class="sv" id="ssBars">0</div><div class="ss2">live</div></div>
</div>

<div class="ct">
  <div class="cg"><span class="cl">Scan</span>
    <button class="tg on" id="tp" onclick="tS('PRE-MARKET')">PRE-MKT</button>
    <button class="tg on" id="tm" onclick="tS('MARKET')">MARKET</button>
    <button class="tg on" id="ta" onclick="tS('AFTER-HOURS')">AFTER-HRS</button>
  </div>
  <div class="vl"></div>
  <div class="cg"><span class="cl">Min 1m%</span><div class="rg"><input type="range" id="rp" min="1" max="15" step=".5" value="2" oninput="document.getElementById('rvp').textContent=parseFloat(this.value).toFixed(1)+'%'"><span class="rv" id="rvp">2.0%</span></div></div>
  <div class="cg"><span class="cl">Min 5m%</span><div class="rg"><input type="range" id="r5" min="0" max="20" step="1" value="4" oninput="document.getElementById('rv5').textContent=this.value+'%'"><span class="rv" id="rv5">4%</span></div></div>
  <div class="cg"><span class="cl">Min $vol</span><div class="rg"><input type="range" id="rd" min="0" max="5" step="1" value="1" oninput="uD()"><span class="rv" id="rvd">$1K</span></div></div>
  <div class="cg"><span class="cl">Confluence</span><div class="rg"><input type="range" id="rcf" min="2" max="7" step="1" value="3" oninput="document.getElementById('rvcf').textContent=this.value+'/7'"><span class="rv" id="rvcf">3/7</span></div></div>
  <div class="vl"></div>
  <button class="sbt" id="snd" onclick="tSnd()">🔔 Sound: OFF</button>
</div>

<div class="lay">
  <div class="lp">
    <div class="pt">TOP 10 MOMENTUM <span class="pc" id="tc">0</span></div>
    <div class="cg2" id="grid">
      <div class="ew"><div class="er"><div class="ed"></div></div><div class="et">Connecting to Polygon feed…</div><div class="es">Waiting for explosive moves across all markets</div></div>
    </div>
  </div>

  <div class="rp">
    <div class="tabs">
      <div class="tab on" id="tabW" onclick="showTab('w')">Watchlist <span id="wlCnt"></span></div>
      <div class="tab" id="tabR" onclick="showTab('r')">Rising Stars <span id="rsCnt"></span></div>
    </div>
    <div id="wlPanel"></div>
    <div id="rsPanel" style="display:none"></div>
  </div>
</div>

<div class="ft">
  <span>⚡ <strong>Polygon A.* WS</strong> + REST sweep every 60s</span>
  <span>📊 7 factors: VWAP · RSI14 · MACD(5,13,6) · EMA(9/21) · RVOL · OBV · ROC</span>
  <span>🟢 BUY = 3-tick confirmed, confluence ≥ threshold</span>
  <span>🔴 SELL = 2%+ off peak + ask orders >57%</span>
  <span>⏸ % resets: 4am/9:30am/4pm/8pm ET</span>
  <span id="fBars">0 bars</span>
</div>

<script>
const DVOL=[200,1000,2500,5000,10000,25000];
let ws,rec; let sndOn=false,ax; let aS=new Set(['PRE-MARKET','MARKET','AFTER-HOURS']);
let curS=''; const prevSig={};

function uD(){const v=DVOL[+document.getElementById('rd').value];document.getElementById('rvd').textContent=v>=1000?'$'+(v/1000)+'K':'$'+v}uD();
function tS(s){if(aS.has(s))aS.delete(s);else aS.add(s);const m={'PRE-MARKET':'tp','MARKET':'tm','AFTER-HOURS':'ta'};document.getElementById(m[s]).classList.toggle('on',aS.has(s))}
function tSnd(){sndOn=!sndOn;document.getElementById('snd').textContent='🔔 Sound: '+(sndOn?'ON':'OFF');document.getElementById('snd').classList.toggle('on',sndOn);if(sndOn&&!ax)ax=new AudioContext()}
function beep(f,d,dl=0){if(!sndOn||!ax)return;setTimeout(()=>{const o=ax.createOscillator(),g=ax.createGain();o.connect(g);g.connect(ax.destination);o.frequency.value=f;o.type='sine';g.gain.setValueAtTime(.08,ax.currentTime);g.gain.exponentialRampToValueAtTime(.001,ax.currentTime+d);o.start();o.stop(ax.currentTime+d)},dl)}
function pBuy(){beep(660,.1);beep(880,.15,130);beep(1100,.2,290)}
function pSell(){beep(880,.1);beep(660,.15,130);beep(440,.2,290)}
function sSUI(s,c){curS=s;const ch=document.getElementById('sessChip');ch.textContent=s;ch.style.color=c;ch.style.borderColor=c;ch.style.background=c+'18';document.getElementById('ssSess').textContent=s;document.getElementById('ssSess').style.color=c}
function showBanner(s,c){const msgs={'PRE-MARKET':{i:'⚡',t:'Pre-market — all % reset from 0'},'MARKET':{i:'🟢',t:'Market hours — all % reset from 0'},'AFTER-HOURS':{i:'🌙',t:'After-hours — all % reset from 0'},'CLOSED':{i:'⏸',t:'Market closed'}};const m=msgs[s]||{i:'📡',t:s};document.getElementById('bi').textContent=m.i;document.getElementById('bt').textContent=m.t;const b=document.getElementById('bnr');b.style.color=c;b.style.borderColor=c;b.style.background=c+'12';b.classList.add('show');setTimeout(()=>b.classList.remove('show'),7000);const map={'PRE-MARKET':'tp','MARKET':'tm','AFTER-HOURS':'ta'};const btn=document.getElementById(map[s]);if(btn){btn.classList.add('pl');setTimeout(()=>btn.classList.remove('pl'),1200)}}
let activeTab='w';
function showTab(t){activeTab=t;document.getElementById('tabW').classList.toggle('on',t==='w');document.getElementById('tabR').classList.toggle('on',t==='r');document.getElementById('wlPanel').style.display=t==='w'?'':'none';document.getElementById('rsPanel').style.display=t==='r'?'':'none'}

function connect(){
  const p=location.protocol==='https:'?'wss':'ws';ws=new WebSocket(p+'://'+location.host+'/ws');
  ws.onopen=()=>{clearTimeout(rec);document.getElementById('dot').className='dot on';document.getElementById('dlbl').textContent='LIVE'};
  ws.onmessage=e=>{
    const d=JSON.parse(e.data);
    if(d.t==='session_change'){sSUI(d.session,d.color);showBanner(d.session,d.color);return}
    if(d.t!=='update')return;
    document.getElementById('ck').textContent=d.clock;
    document.getElementById('ssTrack').textContent=(d.tracked||0).toLocaleString();
    document.getElementById('ssFound').textContent=(d.found||0).toLocaleString();
    document.getElementById('ssBars').textContent=(d.bars||0).toLocaleString();
    document.getElementById('fBars').textContent=(d.bars||0).toLocaleString()+' bars';
    document.getElementById('ssWL').textContent=(d.watchlist||[]).length;
    sSUI(d.session,d.color);
    if(d.top10&&d.top10.length){
      const b1=d.top10.reduce((a,c)=>c.g1m>a.g1m?c:a);
      document.getElementById('ssBest').textContent='+'+b1.g1m.toFixed(2)+'%';document.getElementById('ssBestSym').textContent=b1.sym;
      const b5=d.top10.reduce((a,c)=>c.g5m>a.g5m?c:a);
      document.getElementById('ssBest5').textContent='+'+b5.g5m.toFixed(2)+'%';document.getElementById('ssBest5Sym').textContent=b5.sym;
    }
    rGrid(d.top10||[],d.session);
    rWL(d.watchlist||[]);
    rRS(d.rs||[]);
    document.getElementById('wlCnt').textContent=(d.watchlist||[]).length?'('+d.watchlist.length+')':'';
    document.getElementById('rsCnt').textContent=(d.rs||[]).length?'('+d.rs.length+')':'';
  };
  ws.onclose=()=>{document.getElementById('dot').className='dot er';document.getElementById('dlbl').textContent='RECONNECTING';rec=setTimeout(connect,3000)};
  ws.onerror=()=>ws.close();
}

function passes(it){
  if(!aS.has(curS))return false;
  const mp=parseFloat(document.getElementById('rp').value);
  const m5=parseFloat(document.getElementById('r5').value);
  const md=DVOL[+document.getElementById('rd').value];
  const mcf=parseInt(document.getElementById('rcf').value);
  return it.g1m>=mp && it.g5m>=m5 && it.dvol1m>=md && it.confluence>=mcf;
}

// RENDER TOP10 GRID — smooth reorder, no flash
function rGrid(data,sess){
  const grid=document.getElementById('grid');
  const fil=data.filter(d=>passes(d)).slice(0,10);
  document.getElementById('tc').textContent=fil.length;
  if(!fil.length){grid.innerHTML=`<div class="ew"><div class="er"><div class="ed"></div></div><div class="et">Scanning all markets…</div><div class="es">Waiting for stocks matching your filters</div></div>`;return}
  const ex={};grid.querySelectorAll('[data-sym]').forEach(el=>ex[el.dataset.sym]=el);
  const prev=new Set(Object.keys(ex)),nxt=new Set(fil.map(d=>d.sym));
  // Remove dropped
  prev.forEach(s=>{if(!nxt.has(s)&&ex[s]){const el=ex[s];el.style.transition='all .3s';el.style.opacity='0';el.style.transform='scale(.94)';setTimeout(()=>el.remove(),320)}});
  fil.forEach((it,idx)=>{
    const isN=!ex[it.sym];let card=isN?document.createElement('div'):ex[it.sym];
    const ps=prevSig[it.sym];
    if(it.signal!==ps){if(it.signal==='BUY')pBuy();if(it.signal==='SELL')pSell();prevSig[it.sym]=it.signal}
    if(isN){card.dataset.sym=it.sym;card.className='card nc'}
    else{const pv=parseFloat(card.dataset.g1m||0);if(it.g1m>pv+.5){card.classList.add('fl');setTimeout(()=>card.classList.remove('fl'),600)}}
    card.dataset.g1m=it.g1m;card.dataset.score=it.score;
    card.innerHTML=bCard(it,idx+1);
    const cards=[...grid.querySelectorAll('[data-sym]')];
    const after=cards.find(c=>parseFloat(c.dataset.score||0)<it.score);
    if(isN){if(after)grid.insertBefore(card,after);else grid.appendChild(card)}
    else if(after&&after!==card&&after!==card.nextSibling)grid.insertBefore(card,after);
    else if(!after&&card!==grid.lastElementChild)grid.appendChild(card);
    requestAnimationFrame(()=>{const cv=card.querySelector('canvas');if(cv&&it.spark&&it.spark.length>1)dSpark(cv,it.spark,it.g1m>=0)});
  });
}

function bCard(d,rank){
  const rc=rank===1?'r1':rank===2?'r2':rank===3?'r3':'';
  const sigCls=d.signal==='BUY'?'sb':d.signal==='SELL'?'ss':d.signal==='CAUTION'?'sca':'';
  const gC=v=>v>=6?'hot':v>=3?'warm':v>=0?'cool':'neg';
  const tC=v=>v>0?'u':v<0?'d':'';
  const fp=v=>(v>=0?'+':'')+v.toFixed(2)+'%';
  const fpx=v=>v<1?'$'+v.toFixed(4):'$'+v.toFixed(2);
  const fv=v=>v>=1e6?'$'+(v/1e6).toFixed(1)+'M':v>=1000?'$'+(v/1000).toFixed(0)+'K':'$'+v;
  const snC=d.score>=75?'e':d.score>=55?'h':d.score>=35?'m':'l';
  const bC=d.score>=75?'linear-gradient(90deg,#059669,#10b981)':d.score>=55?'#059669':d.score>=35?'#d97706':'#d1d5db';
  const nbC=d.news_score>0.1?'np':d.news_score<-0.1?'nn':'nu';
  const nbT=d.news_score>0.1?'NEWS+':d.news_score<-0.1?'NEWS-':'NO NEWS';
  const bL=d.signal==='BUY',sL=d.signal==='SELL',cL=d.signal==='CAUTION';
  const bCls=`ab aby${bL?' lit':''}`,sCls=sL?`ab asl lit`:cL?`ab aca lit`:`ab asl`;
  const peakW=d.from_peak<=-3;
  const peakStr=d.from_peak<=-1?`<span class="ps${peakW?' wr':''}">${d.from_peak.toFixed(1)}% off peak</span>`:
    `<span class="ps">Peak +${d.peak.toFixed(1)}%</span>`;
  // Confluence dots (7 factors)
  const fnames=['VWAP','RSI','MACD','EMA','RVOL','OBV','ROC'];
  const fkeys=['vwap','rsi','macd','ema','rvol','obv','roc'];
  const dots=fkeys.map((k,i)=>`<span class="dot2 t${d.factors&&d.factors[k]?' on':' off'}" title="${fnames[i]}"></span>`).join('');
  // Indicator values
  const rsiC=d.rsi>=70?'w':d.rsi>=50?'u':d.rsi<=30?'d':'n';
  const macdC=d.macd_h>0?'u':'d';
  const emaC=d.ema9>d.ema21?'u':'d';
  const vwapC=d.vwap_pct>0?'u':'d';
  // Long hold badge
  const lhBadge=d.long_hold?`<span class="lh-badge">⭐ LONG HOLD ${fp(d.g5m)} 5m</span>`:'';
  // Flags
  let flags='';
  if(d.g1m>=8)flags+='<span class="fg fe">EXPLOSIVE</span>';
  if(d.long_hold)flags+='<span class="fg fw">TRENDING ▲</span>';
  if(d.rvol>=8)flags+='<span class="fg fv">HIGH VOL</span>';
  if(d.from_peak>=-0.5&&d.peak>=8)flags+='<span class="fg fh">AT HIGH</span>';
  const bkTot=d.bid_sz+d.ask_sz;
  const bookStr=bkTot>0?`${d.bid_sz}/${d.ask_sz}`:`${d.streak}str`;
  return `
  <span class="rk ${rc}">#${rank}</span>
  <div class="ch">
    <div><div class="sym">${d.sym}</div><div class="sub"><span class="px">${fpx(d.price)}</span><span class="gb ${gC(d.g1m)}">${fp(d.g1m)}</span></div></div>
    <div class="pi"><div class="pv">+${d.gsess.toFixed(1)}% sess</div>${peakStr}${lhBadge}</div>
  </div>
  <div class="sr"><span class="sn ${snC}">${Math.round(d.score)}</span><div class="sb2"><div class="sbg"><div class="sbf" style="width:${d.score}%;background:${bC}"></div></div><div class="sbl">Momentum score</div></div></div>
  <div class="cf"><span class="cfl">Confluence</span><div class="cfd">${dots}</div><span class="cf-num">${d.confluence}/7</span></div>
  <div class="ig">
    <div class="im"><div class="iv ${vwapC}">${d.vwap_pct>0?'+':''}${d.vwap_pct.toFixed(1)}%</div><div class="il">vs VWAP</div></div>
    <div class="im"><div class="iv ${rsiC}">${d.rsi.toFixed(0)}</div><div class="il">RSI 14</div></div>
    <div class="im"><div class="iv ${macdC}">${d.macd_h>0?'↑':'↓'} ${Math.abs(d.macd_h).toFixed(3)}</div><div class="il">MACD Δ</div></div>
    <div class="im"><div class="iv ${emaC}">${d.ema9>d.ema21?'↑':'↓'} EMA</div><div class="il">9/21</div></div>
  </div>
  <div class="tf">
    <div class="tm"><div class="tv ${d.g30s>0?'u':'d'}">${fp(d.g30s)}</div><div class="tl">30s</div></div>
    <div class="tm"><div class="tv ${d.g1m>0?'u':'d'}">${fp(d.g1m)}</div><div class="tl">1 min</div></div>
    <div class="tm"><div class="tv ${d.g5m>0?'u':'d'}">${fp(d.g5m)}</div><div class="tl">5 min</div></div>
    <div class="tm"><div class="tv ${d.g10m>0?'u':'d'}">${fp(d.g10m)}</div><div class="tl">10 min</div></div>
  </div>
  <div class="of">
    <div class="ofh"><span class="oft">Order flow</span><span class="ofd">${bookStr}</span></div>
    <div class="ofbg"><div class="off" style="width:${d.buy_pct}%"></div><div class="ofm"></div></div>
    <div class="ofn"><span class="bnn">▲ ${d.buy_pct}% buy</span><span class="snn">${d.sell_pct}% sell ▼</span></div>
  </div>
  <div class="spkr"><canvas height="32" style="width:100%;display:block"></canvas></div>
  <div class="nwr"><span class="nb ${nbC}">${nbT}</span><span class="nt">${d.news_head||'No news — signal driven by price + order flow only'}</span></div>
  <div class="ar">
    <button class="${bCls}"><span class="ai">▲</span><span class="at">BUY NOW</span><span class="as2">${bL?'SIGNAL ACTIVE':'WAITING'}</span></button>
    <button class="${sCls}"><span class="ai">▼</span><span class="at">${sL?'SELL NOW':cL?'CAUTION':'SELL'}</span><span class="as2">${sL?'EXIT NOW':cL?'WEAKENING':'WATCHING'}</span></button>
  </div>
  ${flags?'<div class="fl">'+flags+'</div>':''}`;
}

// RENDER WATCHLIST
function rWL(data){
  const panel=document.getElementById('wlPanel');
  if(!data.length){panel.innerHTML='<div class="ew" style="padding:30px 10px"><div class="et" style="font-size:12px">No watchlist entries</div><div class="es">SELL signals move here for re-entry monitoring</div></div>';return}
  panel.innerHTML=data.map(d=>{
    const fp=v=>(v>=0?'+':'')+v.toFixed(2)+'%';
    const fpx=v=>v<1?'$'+v.toFixed(4):'$'+v.toFixed(2);
    const re=d.signal==='BUY'||d.is_rs;
    const sc=d.signal==='BUY'?'wsb':d.signal==='SELL'?'wss':d.signal==='CAUTION'?'wsc':'wsh';
    const st=d.signal==='BUY'?'RE-ENTER ↑':d.signal==='SELL'?'SELLING':d.signal==='CAUTION'?'CAUTION':'WATCH';
    const fkeys=['vwap','rsi','macd','ema','rvol','obv','roc'];
    const dots=fkeys.map(k=>`<span class="wcfd${d.factors&&d.factors[k]?' on':' off'}"></span>`).join('');
    const nbC=d.news_score>0.1?'np':d.news_score<-0.1?'nn':'nu';
    return `<div class="wc${re?' re':d.signal==='SELL'?' sa':''}">
      <div class="wh"><span class="ws2">${d.sym}</span><span class="wp">${fpx(d.price)}</span></div>
      <div class="wg">
        <div class="wm"><div class="wmv ${d.gsess>=0?'u':'d'}">${fp(d.gsess)}</div><div class="wml">Sess</div></div>
        <div class="wm"><div class="wmv ${d.g1m>=0?'u':'d'}">${fp(d.g1m)}</div><div class="wml">1min</div></div>
        <div class="wm"><div class="wmv ${d.g5m>=0?'u':'d'}">${fp(d.g5m)}</div><div class="wml">5min</div></div>
      </div>
      <canvas class="spark-wl" height="28" style="width:100%;display:block;margin-bottom:5px"></canvas>
      <div class="wcf">${dots}</div>
      <div class="wob"><div class="wof" style="width:${d.buy_pct}%"></div></div>
      <span class="wsig ${sc}">${st}</span>
      ${d.news_head?`<div class="wnw"><span class="nb ${nbC}" style="font-size:7px">${d.news_score>0.1?'POS':d.news_score<-0.1?'NEG':'NEU'}</span> ${d.news_head.slice(0,60)}…</div>`:''}
    </div>`
  }).join('');
  // draw sparks
  document.querySelectorAll('.spark-wl').forEach((cv,i)=>{if(data[i]&&data[i].spark)dSpark(cv,data[i].spark,data[i].g1m>=0)});
}

// RENDER RISING STARS
function rRS(data){
  const panel=document.getElementById('rsPanel');
  if(!data.length){panel.innerHTML='<div class="ew" style="padding:30px 10px"><div class="et" style="font-size:12px">No rising stars</div><div class="es">Dip-and-recover plays appear here</div></div>';return}
  panel.innerHTML=data.map(d=>{
    const fp=v=>(v>=0?'+':'')+v.toFixed(2)+'%';
    const fpx=v=>v<1?'$'+v.toFixed(4):'$'+v.toFixed(2);
    const sc=d.signal==='BUY'?'wsb':'wsh';
    const fkeys=['vwap','rsi','macd','ema','rvol','obv','roc'];
    const dots=fkeys.map(k=>`<span class="wcfd${d.factors&&d.factors[k]?' on':' off'}"></span>`).join('');
    return `<div class="wc${d.signal==='BUY'?' re':''}">
      <div class="wh"><span class="ws2">⭐ ${d.sym}</span><span class="wp">${fpx(d.price)}</span></div>
      <div class="wg">
        <div class="wm"><div class="wmv u">${fp(d.gsess)}</div><div class="wml">Sess</div></div>
        <div class="wm"><div class="wmv ${d.g1m>=0?'u':'d'}">${fp(d.g1m)}</div><div class="wml">1min</div></div>
        <div class="wm"><div class="wmv a">${d.from_peak.toFixed(1)}%</div><div class="wml">↓Peak</div></div>
      </div>
      <canvas height="28" style="width:100%;display:block;margin-bottom:5px"></canvas>
      <div class="wcf">${dots}</div>
      <div class="wob"><div class="wof" style="width:${d.buy_pct}%"></div></div>
      <span class="wsig ${sc}">${d.signal==='BUY'?'RE-ENTRY ↑':'RECOVERING'}</span>
    </div>`
  }).join('');
  document.querySelectorAll('#rsPanel canvas').forEach((cv,i)=>{if(data[i]&&data[i].spark)dSpark(cv,data[i].spark,data[i].g1m>=0)});
}

// SPARKLINE
function dSpark(cv,prices,isUp){
  const W=cv.parentElement.offsetWidth||240,H=parseInt(cv.getAttribute('height'))||32;
  cv.width=W;cv.height=H;const ctx=cv.getContext('2d');ctx.clearRect(0,0,W,H);if(prices.length<2)return;
  const mn=Math.min(...prices),mx=Math.max(...prices),rng=mx-mn||.001,n=prices.length;
  const lc=isUp?'#059669':'#dc2626',fg=isUp?'rgba(5,150,105,.12)':'rgba(220,38,38,.09)';
  ctx.beginPath();prices.forEach((p,i)=>{const x=i/(n-1)*W,y=H-((p-mn)/rng)*(H-4)-2;i?ctx.lineTo(x,y):ctx.moveTo(x,y)});
  ctx.lineTo(W,H);ctx.lineTo(0,H);ctx.closePath();
  const gr=ctx.createLinearGradient(0,0,0,H);gr.addColorStop(0,fg);gr.addColorStop(1,'rgba(255,255,255,0)');ctx.fillStyle=gr;ctx.fill();
  ctx.beginPath();prices.forEach((p,i)=>{const x=i/(n-1)*W,y=H-((p-mn)/rng)*(H-4)-2;i?ctx.lineTo(x,y):ctx.moveTo(x,y)});
  ctx.strokeStyle=lc;ctx.lineWidth=1.6;ctx.stroke();
  const ly=H-((prices[n-1]-mn)/rng)*(H-4)-2;ctx.beginPath();ctx.arc(W-2,ly,2.5,0,Math.PI*2);ctx.fillStyle=lc;ctx.fill();
}

setInterval(()=>{if(ws&&ws.readyState===WebSocket.OPEN)return;document.getElementById('ck').textContent=new Date().toLocaleTimeString('en-US',{timeZone:'America/New_York',hour:'2-digit',minute:'2-digit',second:'2-digit',hour12:false})},1000);
connect();
</script>
</body>
</html>
"""
