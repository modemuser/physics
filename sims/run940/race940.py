"""Run 940: mark races driven by E8-roof wall bits (run 928's source), vs memoryless controls.

Tick = one read of the walls = 0.5 time units = 5 RK4 steps (dt 0.1) of run 928's E8 top.
Outcome i reads K = 15 wall bits; it fires when its 15-bit word is in its fire set, tuned (greedy) so the
fire chance under i.i.d. Bernoulli(3/4) bits is the largest value <= 1 - exp(-w_i/T).
Race: the first tick at which exactly one outcome fires marks it; ties (>= 2 fire) are thrown away and the
race goes on. Triggered races start at every tick (gap-weighted), back-to-back marks are the single ticks.
"""
import json
import os
import time

import numpy as np

K = 15
THETA = 0.75
WEIGHTS = {3: np.array([0.50, 0.30, 0.20]),
           8: np.array([0.30, 0.20, 0.15, 0.12, 0.09, 0.07, 0.04, 0.03])}
TGRID = [int(x) for x in np.unique(np.round(np.geomspace(4, 3000, 20)).astype(int))]
DELTAS = [1, 2, 4, 8, 16, 32, 64, 128]
LAGS = [1, 2, 3, 4, 6, 8, 11, 16, 23, 32, 45, 64, 91, 128, 181, 256, 362, 512, 724, 1024]
READS = ("sign", "share")
HERE = os.path.dirname(os.path.abspath(__file__))

_POW = (1 << np.arange(K)).astype(np.int64)


# ----------------------------------------------------------------------------- fire sets
def _ones():
    w = np.arange(2 ** K)
    return np.array([bin(x).count("1") for x in w])


_ONES = _ones()
WORD_P = THETA ** _ONES * (1 - THETA) ** (K - _ONES)          # probability of each 15-bit word


def fire_set(target):
    """Greedy: most probable words first (fewest cold bits), word-index order inside a class."""
    table = np.zeros(2 ** K, bool)
    rem, got = float(target), 0.0
    zeros = K - _ONES
    for z in range(K + 1):
        v = THETA ** (K - z) * (1 - THETA) ** z
        mem = np.flatnonzero(zeros == z)
        m = min(len(mem), int(np.floor(rem / v + 1e-9)))
        if m * v > rem:            # guard against the epsilon above
            m -= 1
        if m > 0:
            table[mem[:m]] = True
            rem -= m * v
            got += m * v
    return table, got


_TABLES = {}


def tables(N, T):
    key = (N, T)
    if key not in _TABLES:
        tgt = 1 - np.exp(-WEIGHTS[N] / T)
        tb, got = zip(*(fire_set(t) for t in tgt))
        _TABLES[key] = (np.stack(tb), np.array(got), tgt)
    return _TABLES[key]


def ml_law(p):
    """Memoryless race winner law given no tie (independent outcomes): r/sum r, r = p/(1-p)."""
    r = p / (1 - p)
    return r / r.sum()


def zeros_profile(N, T):
    """Mean number of cold bits required by each outcome's fire set (probability-weighted)."""
    tb, got, _ = tables(N, T)
    z = K - _ONES
    return np.array([(WORD_P[t] * z[t]).sum() / WORD_P[t].sum() for t in tb])


# ----------------------------------------------------------------------------- race statistics
def race_stats(F):
    """F: (n, C, N) bool fire matrix. Returns per column (C) arrays.
    gapsum[c, i]: number of start ticks whose race is won by i (triggered races);
    b2b[c, i]: number of ticks where i fires alone (back-to-back marks);
    rep[c, i]: back-to-back marks of i followed by another mark of i; nmarks[c, i] same marks that have a successor;
    durs[c]: sum over starts of race duration (ticks); starts[c]; fires[c, i]; entries[c, i]; ties[c]; n."""
    n, C, N = F.shape
    nf = F.sum(2, dtype=np.int16)
    single = nf == 1
    win = np.argmax(F, axis=2)
    t = np.arange(n, dtype=np.int64)[:, None]
    marks = np.where(single, t, -1)
    last = np.maximum.accumulate(marks, axis=0)
    prev = np.empty_like(last)
    prev[0] = -1
    prev[1:] = last[:-1]
    gap = (t - prev)[single].astype(np.float64)
    colix = np.broadcast_to(np.arange(C), (n, C))[single]
    wi = win[single]
    key = colix * N + wi
    gapsum = np.bincount(key, weights=gap, minlength=C * N).reshape(C, N)
    b2b = np.bincount(key, minlength=C * N).reshape(C, N).astype(np.float64)
    durs = np.bincount(colix, weights=gap * (gap + 1) / 2, minlength=C)
    starts = (last[-1] + 1).astype(np.float64)
    # repeats, in time order per column
    sT = single.T.ravel()
    wseq = win.T.ravel()[sT]
    cseq = np.broadcast_to(np.arange(C)[:, None], (C, n)).ravel()[sT]
    same_col = cseq[1:] == cseq[:-1]
    k2 = cseq[:-1][same_col] * N + wseq[:-1][same_col]
    rep = np.bincount(k2, weights=(wseq[1:] == wseq[:-1])[same_col], minlength=C * N).reshape(C, N)
    nmk = np.bincount(k2, minlength=C * N).reshape(C, N).astype(np.float64)
    fires = F.sum(0, dtype=np.int64).astype(np.float64)
    entries = (F[1:] & ~F[:-1]).sum(0, dtype=np.int64).astype(np.float64)
    ties = (nf >= 2).sum(0, dtype=np.int64).astype(np.float64)
    return dict(gapsum=gapsum, b2b=b2b, rep=rep, nmk=nmk, durs=durs, starts=starts, fires=fires,
                entries=entries, ties=ties, n=np.full(C, float(n)))


def race_stats_delta(F, R, delta):
    """Read every delta-th tick, all delta phase offsets; sums the offsets back onto the R replicas."""
    n = (F.shape[0] // delta) * delta
    Fd = F[:n].reshape(n // delta, delta, R, F.shape[2]).reshape(n // delta, delta * R, F.shape[2])
    st = race_stats(Fd)
    return {k: v.reshape(delta, R, *v.shape[1:]).sum(0) for k, v in st.items()}


def analyse_words(idx, deltas, Ns=(3, 8)):
    """idx: dict N -> (n, R, N) uint16 words. Returns dict of stacked arrays per N:
    shape (nT, nDelta, R, ...)."""
    out = {}
    for N in Ns:
        words = idx[N]
        n, R, _ = words.shape
        acc = {}
        for iT, T in enumerate(TGRID):
            tb = tables(N, T)[0]
            F = np.empty(words.shape, bool)
            for i in range(N):
                F[:, :, i] = tb[i][words[:, :, i]]
            for iD, d in enumerate(deltas):
                st = race_stats_delta(F, R, d) if d > 1 else race_stats(F)
                for k, v in st.items():
                    if k not in acc:
                        acc[k] = np.zeros((len(TGRID), len(deltas)) + v.shape)
                    acc[k][iT, iD] = v
        out[N] = acc
    return out


# ----------------------------------------------------------------------------- lagged covariance (t_half)
def lag_cov(H, lags=LAGS):
    """H: (n, R, W) uint8 bits. Returns per replica sum over walls and origins of x_t x_{t+d}, and counts."""
    X = H.astype(np.float32) - np.float32(THETA)
    n, R, W = X.shape
    cs = np.zeros((R, len(lags)))
    no = np.zeros(len(lags))
    for j, d in enumerate(lags):
        if d >= n:
            continue
        cs[:, j] = np.einsum("trw,trw->r", X[:-d], X[d:], dtype=np.float64)
        no[j] = (n - d) * W
    return cs, no


# ----------------------------------------------------------------------------- roof job
def words_from_bits(bits, N):
    """bits: (R, W) uint8 -> (R, N) words of K bits (outcome i = walls K*i .. K*i+K-1)."""
    R = bits.shape[0]
    b = bits[:, :N * K].reshape(R, N, K).astype(np.int64)
    return (b @ _POW).astype(np.uint16)


def run_roof(spec, outdir, progress_path=None):
    import roof928
    import world905
    alg = roof928.algebra("e8")
    D = alg["n"]
    I = roof928.inertia(D, spec["seed"])
    top = world905.Top(alg["a"], alg["b"], alg["c"], alg["f"], D, I)
    R, L = spec["R"], spec["L"]
    M = np.ascontiguousarray(roof928.start(R, D, spec["rep_seed"]))
    pairs = roof928.pairings("e8", D)["generic"]
    q = roof928.share_threshold(D)
    perm = np.random.default_rng(940).permutation(D)
    ct = roof928.CTop(top)
    dt, per = 0.1, 5
    nburn = int(round(spec["burn"] / dt))
    nlag = min(spec.get("nlag", 2048), L)
    E0 = top.energy(M)
    t0 = time.time()

    def prog(done, phase):
        if progress_path:
            el = time.time() - t0
            json.dump({"id": spec["id"], "done": done, "total": L, "elapsed": el, "phase": phase,
                       "eta": el / max(done, 1) * (L - done) if phase == "run" else None, "status": "running"},
                      open(progress_path, "w"))

    ct.advance(M, dt, nburn)
    words = {(rd, N): np.empty((L, R, N), np.uint16) for rd in READS for N in (3, 8)}
    lagbits = {"sign": np.empty((nlag, R, len(pairs)), np.uint8), "share": np.empty((nlag, R, D), np.uint8)}
    for s in range(L):
        pos = M > 0
        sb = (~(pos[:, pairs[:, 0]] & pos[:, pairs[:, 1]])).astype(np.uint8)
        sh = (M * M / np.sum(M * M, axis=1, keepdims=True) > q)[:, perm].astype(np.uint8)
        for N in (3, 8):
            words[("sign", N)][s] = words_from_bits(sb, N)
            words[("share", N)][s] = words_from_bits(sh, N)
        if s < nlag:
            lagbits["sign"][s] = sb
            lagbits["share"][s] = sh
        ct.advance(M, dt, per)
        if s % 500 == 0:
            prog(s, "run")
    integ = time.time() - t0
    E1 = top.energy(M)
    prog(L, "analyse")
    out = dict(spec=json.dumps(spec), integ_seconds=integ, drift=float(np.abs(E1 - E0).max()),
               norm_drift=float(np.abs(np.sum(M * M, 1) - 1).max()))
    deltas = spec.get("deltas", DELTAS)
    out["deltas"] = np.array(deltas)
    out["tgrid"] = np.array(TGRID)
    for rd in READS:
        res = analyse_words({N: words[(rd, N)] for N in (3, 8)}, deltas)
        for N, acc in res.items():
            for k, v in acc.items():
                out[f"{rd}_N{N}_{k}"] = v
        cs, no = lag_cov(lagbits[rd])
        out[f"{rd}_lagcs"], out[f"{rd}_lagno"] = cs, no
        out[f"{rd}_hmean"] = lagbits[rd].mean(axis=(0, 2))
    out["analyse_seconds"] = time.time() - t0 - integ
    path = os.path.join(outdir, spec["id"] + ".npz")
    np.savez_compressed(path, **out)
    if spec.get("save_words"):
        np.savez_compressed(os.path.join(outdir, spec["id"] + "_words.npz"),
                            **{f"{rd}_N{N}": w for (rd, N), w in words.items()})
    secs = time.time() - t0
    if progress_path:
        json.dump({"id": spec["id"], "done": L, "total": L, "elapsed": secs, "eta": 0, "phase": "done",
                   "status": "done"}, open(progress_path, "w"))
    return path, secs


# ----------------------------------------------------------------------------- memoryless controls
def run_control(spec, outdir, progress_path=None):
    """kind 'iidbits': i.i.d. Bernoulli(3/4) words through the fire sets; 'ideal': i.i.d. fires with exact p."""
    rng = np.random.default_rng(spec["seed"])
    R, L = spec["R"], spec["L"]
    t0 = time.time()
    out = dict(spec=json.dumps(spec), deltas=np.array([1]), tgrid=np.array(TGRID))
    pw = WORD_P / WORD_P.sum()
    cdf = np.cumsum(pw)
    for N in (3, 8):
        acc = {}
        if spec["mode"] == "iidbits":
            words = np.empty((L, R, N), np.uint16)
            for i in range(N):
                words[:, :, i] = np.minimum(np.searchsorted(cdf, rng.random((L, R))), 2 ** K - 1)
        for iT, T in enumerate(TGRID):
            tb, got, tgt = tables(N, T)
            if spec["mode"] == "iidbits":
                F = np.empty((L, R, N), bool)
                for i in range(N):
                    F[:, :, i] = tb[i][words[:, :, i]]
            else:
                F = np.empty((L, R, N), bool)
                for i in range(N):
                    F[:, :, i] = rng.random((L, R)) < tgt[i]
            st = race_stats(F)
            for k, v in st.items():
                if k not in acc:
                    acc[k] = np.zeros((len(TGRID), 1) + v.shape)
                acc[k][iT, 0] = v
            if progress_path:
                json.dump({"id": spec["id"], "done": iT + 1, "total": len(TGRID), "elapsed": time.time() - t0,
                           "phase": f"N={N}", "status": "running"}, open(progress_path, "w"))
        for k, v in acc.items():
            out[f"{spec['mode']}_N{N}_{k}"] = v
    path = os.path.join(outdir, spec["id"] + ".npz")
    np.savez_compressed(path, **out)
    secs = time.time() - t0
    if progress_path:
        json.dump({"id": spec["id"], "done": 1, "total": 1, "elapsed": secs, "eta": 0, "phase": "done",
                   "status": "done"}, open(progress_path, "w"))
    return path, secs
