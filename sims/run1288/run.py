"""Run 1288: ring of the lossless gate of three with a wall (BOT-265). Bits only.
State X[..., L, 3] uint8, slots (p, q, r). Step = TopDown/Floor/GateOfThree.step with pi = finRotate 3, s = (-1, 1, -1)."""
import numpy as np, json, itertools, time, sys
PI = [1, 2, 0]            # new slot j takes old slot PI[j]  (finRotate 3)
PIINV = [2, 0, 1]
SH = [-1, 1, -1]
def gate(x):
    y = x.copy(); y[..., 2] = x[..., 2] ^ (1 - (x[..., 0] | x[..., 1])); return y
def step(x):
    g = gate(x); y = np.empty_like(x)
    for j in range(3):   # y(i,j) = g(i - s_j)(PI j)
        y[..., :, j] = np.roll(g[..., :, PI[j]], SH[j], axis=-1)
    return y
def back(y):
    z = np.empty_like(y)
    for k in range(3):   # z(m,k) = y(m + s(PIINV k), PIINV k)
        z[..., :, k] = np.roll(y[..., :, PIINV[k]], -SH[PIINV[k]], axis=-1)
    return gate(z)
def nor(a, b): return 1 - (a | b)
def maj(a, b, c): return (a & b) | (a & c) | (b & c)
# ---------- wall: majority of three copies, with the syndrome tape
def wall(X):          # X shape (..., 3 copies, L, 3); returns new X (all copies = majority), tape (..., 2, L, 3)
    a, b, c = X[..., 0, :, :], X[..., 1, :, :], X[..., 2, :, :]
    m = maj(a, b, c); s1 = a ^ b; s2 = b ^ c
    Y = np.stack([m, m, m], axis=-3); T = np.stack([s1, s2], axis=-3)
    return Y, T
def unwall(Y, T):
    m = Y[..., 0, :, :]; s1 = T[..., 0, :, :]; s2 = T[..., 1, :, :]
    a0 = np.zeros_like(m); b0 = a0 ^ s1; c0 = b0 ^ s2
    ok = (maj(a0, b0, c0) == m)
    a = np.where(ok, a0, 1 - a0); b = a ^ s1; c = b ^ s2
    return np.stack([a, b, c], axis=-3)
def stepc(X): return step(X)       # step acts on last two axes, any leading axes (copies)
def backc(X): return back(X)

R = {}
# ---------- 0. checks of the implementation
rng = np.random.default_rng(1288)
chk = {}
for L in (3, 4, 5):
    n = 3 * L
    allst = ((np.arange(2**n)[:, None] >> np.arange(n)) & 1).astype(np.uint8).reshape(-1, L, 3)
    img = step(allst)
    key = lambda A: (A.reshape(len(A), -1) * (1 << np.arange(n))).sum(1)
    chk[f"L{L}_bijective"] = bool(len(np.unique(key(img))) == 2**n)
    chk[f"L{L}_back_step"] = bool((back(img) == allst).all())
    # period of every orbit divides? every start returns
    x = allst.copy(); ret = np.zeros(2**n, bool); first = np.zeros(2**n, int)
    kx0 = key(allst)
    for t in range(1, 3000):
        x = step(x); hit = (key(x) == kx0) & ~ret; first[hit] = t; ret |= hit
        if ret.all(): break
    chk[f"L{L}_all_return"] = bool(ret.all()); chk[f"L{L}_max_period"] = int(first.max())
# majority and syndrome wall: bijection on 8 states, undo
tri = np.array(list(itertools.product([0,1],repeat=3)),dtype=np.uint8).reshape(8,1,1,3)  # fake shape (8, copies=3?) not used
a = np.array([[ (v>>k)&1 for k in range(3)] for v in range(8)],dtype=np.uint8)  # rows (a,b,c)
Xw = a.reshape(8, 3, 1, 1); Yw, Tw = wall(Xw); U = unwall(Yw, Tw)
chk["wall_unwall_all_8"] = bool((U == Xw).all())
chk["wall_pairs_distinct"] = len({(tuple(Yw[i].ravel()), tuple(Tw[i].ravel())) for i in range(8)}) == 8
chk["wall_image_codewords"] = sorted({tuple(Yw[i].ravel()) for i in range(8)}) == [(0,0,0),(1,1,1)]
R["checks"] = chk; print("checks", chk, flush=True)

# ---------- (a) smallest NOR-only majority (search over NOR circuits on truth tables)
def minimal_nor_circuit(target, maxg=9):
    A, B, C = 0b10101010, 0b11001100, 0b11110000
    full = 0xFF
    best = [None]
    def dfs(sigs, depth, limit):
        if sigs[-1] == target and depth > 0: return True
        if target in sigs[:-1] if depth > 0 else False: pass
        if depth == limit: return False
        n = len(sigs)
        for i in range(n):
            for j in range(i, n):
                v = full ^ (sigs[i] | sigs[j])
                if v in sigs: continue
                if dfs(sigs + [v], depth + 1, limit): return True
        return False
    for lim in range(1, maxg + 1):
        # target reached at the last gate; search
        found = None
        def go(sigs, depth, path):
            nonlocal found
            if found: return
            if sigs[-1] == target and depth > 0: found = path; return
            if depth == lim: return
            n = len(sigs)
            for i in range(n):
                for j in range(i, n):
                    v = full ^ (sigs[i] | sigs[j])
                    if v in sigs: continue
                    go(sigs + [v], depth + 1, path + [(i, j)])
                    if found: return
        go([A, B, C], 0, [])
        if found: return lim, found
    return None
A, B, C = 0b10101010, 0b11001100, 0b11110000
MAJ = (A & B) | (A & C) | (B & C)
t0 = time.time(); res = minimal_nor_circuit(MAJ, 8)
R["nor_majority"] = {"gates": res[0] if res else None, "wiring_(i,j)_of_signals(a,b,c,then gates)": res[1] if res else None, "secs": round(time.time() - t0, 1)}
XOR = A ^ B
t0 = time.time(); r2 = minimal_nor_circuit(XOR, 6)
R["nor_xor"] = {"gates": r2[0] if r2 else None}
print("nor majority", R["nor_majority"], "xor", R["nor_xor"], flush=True)
# verify the found circuit
if res:
    sigs = [A, B, C]
    for (i, j) in res[1]: sigs.append(0xFF ^ (sigs[i] | sigs[j]))
    R["nor_majority"]["verified"] = bool(sigs[-1] == MAJ)

# ---------- (b1) no wall: a flip stays for ever
def clean_start(L, rng): return rng.integers(0, 2, (L, 3), dtype=np.uint8)
out = {}
for L, allstarts in ((4, True), (8, False), (16, False), (32, False), (64, False)):
    n = 3 * L
    if allstarts:
        starts = ((np.arange(2**n)[:, None] >> np.arange(n)) & 1).astype(np.uint8).reshape(-1, L, 3)
    else:
        starts = rng.integers(0, 2, (40 if L <= 16 else 16, L, 3), dtype=np.uint8)
    ticks_flip = list(range(0, 3 * L)) if L == 4 else list(range(0, 3 * L, max(1, (3 * L) // (12 if L <= 16 else 4))))
    horizon = 15 * L if L <= 16 else 6 * L
    minham = 10**9; nruns = 0
    for tf in ticks_flip:
        X = starts.copy()
        for _ in range(tf): X = step(X)
        S_ = len(X)
        D = np.repeat(X[None], n, axis=0).reshape(n * S_, L, 3)     # index pos*S_ + start
        flat = D.reshape(n * S_, -1)
        flat[np.arange(n * S_), np.repeat(np.arange(n), S_)] ^= 1
        C = np.tile(X, (n, 1, 1))
        for t in range(horizon):
            D = step(D); C = step(C)
            d = (D != C).reshape(len(D), -1).sum(1)
            minham = min(minham, int(d.min()))
        nruns += n * S_
    out[f"L{L}"] = {"starts": len(starts), "flip_ticks": len(ticks_flip), "positions": n, "horizon_ticks": horizon, "runs": nruns, "min_hamming_distance_ever": minham, "undone_runs": int(minham == 0)}
    print("nowall", L, out[f"L{L}"], flush=True)
R["no_wall_flip_stays"] = out

# ---------- damage spread without a wall (mean Hamming distance after k ticks, one flip)
spread = {}
for L in (4, 8, 16, 32, 64):
    X = rng.integers(0, 2, (50, L, 3), dtype=np.uint8); n = 3 * L
    D = X.copy(); pos = rng.integers(0, n, 50); D.reshape(50, -1)[np.arange(50), pos] ^= 1
    row = {}
    for t in range(1, 6 * L + 1):
        X = step(X); D = step(D)
        if t in (1, 3, L, 3 * L, 6 * L): row[str(t)] = round(float((X != D).reshape(50, -1).sum(1).mean()), 2)
    spread[f"L{L}"] = {"bits": n, "mean_damage_after_ticks": row}
R["damage_spread_no_wall"] = spread; print("spread", spread, flush=True)

# ---------- (b2) global wall every W ticks, three copies. Two flips in different copies, same wall interval.
# Damage mask of a single flip at (pos, tau) measured at the wall: difference between damaged copy and clean copy after W-tau steps... flip happens after tau steps of the interval.
def masks(X0, L, W):
    """for a clean state X0 at interval start: masks[tau][pos] = damage (n bits) at the wall if bit pos flipped after tau ticks."""
    n = 3 * L; X = X0.copy(); M = []
    for tau in range(W):
        # flip each of n positions, evolve W - tau ticks
        D = np.repeat(X[None], n, axis=0); D.reshape(n, -1)[np.arange(n), np.arange(n)] ^= 1
        C = X.copy()
        for _ in range(W - tau): D = step(D); 
        for _ in range(W - tau): C = step(C)
        M.append((D != C[None]).reshape(n, -1).astype(np.uint8))
        X = step(X)
    return np.concatenate(M, axis=0)      # (W*n, n)
two = {}
def pair_stats(L, W, nstarts, exhaustive_starts=False, sample_pairs=None):
    n = 3 * L
    if exhaustive_starts: starts = ((np.arange(2**n)[:, None] >> np.arange(n)) & 1).astype(np.uint8).reshape(-1, L, 3)
    else: starts = rng.integers(0, 2, (nstarts, L, 3), dtype=np.uint8)
    ok = 0; tot = 0; wsum = 0; wmax = 0; single_ok = 0; single_tot = 0
    for X0 in starts:
        M = masks(X0, L, W).astype(np.float32); E = len(M)
        w = M.sum(1); wsum += w.sum(); wmax = max(wmax, int(w.max())); single_tot += E
        single_ok += E   # one damaged copy only: the others are clean, majority is right (checked directly below on samples)
        if sample_pairs is None or E * E <= sample_pairs:
            ov = (M @ M.T) > 0
            # pairs in DIFFERENT copies: ordered pairs (e1 in copy A, e2 in copy B); count all E*E
            ok += int((~ov).sum()); tot += E * E
        else:
            i = rng.integers(0, E, sample_pairs); j = rng.integers(0, E, sample_pairs)
            ov = ((M[i] * M[j]).sum(1) > 0); ok += int((~ov).sum()); tot += sample_pairs
    return {"starts": len(starts), "events_per_start": int(E), "two_flip_diff_copies_corrected_fraction": round(ok / tot, 5), "pairs_counted": tot,
            "mean_damage_bits_one_flip": round(float(wsum / (len(starts) * E)), 3), "max_damage_bits": wmax}
t0 = time.time()
cfg = [(4, [1, 3, 4, 12, 24], True), (8, [1, 3, 8, 24, 48], False), (16, [1, 3, 16, 48, 96], False), (32, [1, 3, 32, 96], False), (64, [1, 3, 64, 192], False)]
for L, Ws, ex in cfg:
    for W in Ws:
        ns = 4096 if ex else (12 if L <= 16 else 4)
        if L == 4 and W >= 12: ns = 4096
        sp = None if (L <= 32 and W * 3 * L <= 6000) else 400000
        st = pair_stats(L, W, ns, exhaustive_starts=(ex and W <= 12), sample_pairs=sp)
        st["exhaustive_over_starts"] = bool(ex and W <= 12); st["pairs_exhaustive"] = sp is None
        two[f"L{L}_W{W}"] = st
        print("pair", L, W, st, f"{time.time()-t0:.0f}s", flush=True)
R["global_wall_two_flips"] = two

# direct check of single flips through the real wall (not by argument): L=4,8, all positions/ticks/copies, W=3L
direct = {}
for L in (4, 8):
    n = 3 * L; W = 3 * L; bad = 0; tot = 0
    for X0 in rng.integers(0, 2, (20, L, 3), dtype=np.uint8):
        for cp in range(3):
            for tau in range(W):
                for pos in range(n):
                    S = np.stack([X0, X0, X0]); 
                    S = S.copy()
                    for t in range(W):
                        if t == tau: S[cp].reshape(-1)[pos] ^= 1
                        S = stepc(S)
                    clean = X0.copy()
                    for t in range(W): clean = step(clean)
                    Y, T = wall(S)
                    bad += int(not (Y == clean[None]).all()); tot += 1
    direct[f"L{L}"] = {"single_flips_tried": tot, "not_restored": bad}
R["global_wall_single_flip_direct"] = direct; print("direct", direct, flush=True)

# ---------- (b3) wall at ONE place, every tick, three copies; one damaged copy
def heal_time(L, X, pos, horizon):
    """damaged copy D flipped at pos; other two copies are clean C. After each step place 0's three wires get the majority of the three copies (= clean)."""
    n = 3 * L; B = len(pos)
    C = X.copy(); D = np.repeat(X[None], B, 0); D.reshape(B, -1)[np.arange(B), pos] ^= 1
    healed = np.full(B, -1); 
    for t in range(1, horizon + 1):
        C = step(C); D = step(D); D[:, 0, :] = C[0, :]
        eq = (D == C[None]).reshape(B, -1).all(1)
        newly = eq & (healed < 0); healed[newly] = t
        if (healed >= 0).all(): break
    return healed
loc = {}
for L in (4, 8, 16, 32, 64):
    n = 3 * L; res_ = []; Hz = 40 * 3 * L if L <= 16 else 12 * 3 * L
    for X in rng.integers(0, 2, (8, L, 3), dtype=np.uint8):
        h = heal_time(L, X, np.arange(n), Hz); res_.append(h)
    h = np.concatenate(res_); ok = h >= 0
    loc[f"L{L}"] = {"flips_tried": int(len(h)), "healed": int(ok.sum()), "fraction_healed": round(float(ok.mean()), 4), "horizon_ticks": Hz,
                    "median_heal_ticks": (float(np.median(h[ok])) if ok.any() else None), "max_heal_ticks": (int(h[ok].max()) if ok.any() else None)}
    print("local", L, loc[f"L{L}"], flush=True)
R["one_place_wall_single_flip"] = loc

# ---------- (c) the tape: rebuild every earlier state backward; count bits; recover the flip
tp = {}
def run_with_walls(S0, nint, W, flips):
    S = S0.copy(); tapes = []; pre = []
    for k in range(nint):
        for t in range(W):
            if (k, t) in flips:
                cp, pos = flips[(k, t)]; S[cp].reshape(-1)[pos] ^= 1
            S = stepc(S)
        pre.append(S.copy()); S, T = wall(S); tapes.append(T)
    return S, tapes, pre
for L, W in ((4, 1), (4, 3), (4, 12), (8, 24)):
    n = 3 * L; tot = 0; exact = 0; located = 0; unique = 0; tapew = []; tape_zero_noflip = True
    for X0 in rng.integers(0, 2, (6, L, 3), dtype=np.uint8):
        S0 = np.stack([X0, X0, X0])
        Sn, tn, pn = run_with_walls(S0, 2, W, {})
        tape_zero_noflip &= all(int(T.sum()) == 0 for T in tn)
        for cp in range(3):
            for tau in range(W):
                for pos in range(n):
                    S, tapes, pre = run_with_walls(S0, 2, W, {(0, tau): (cp, pos)})
                    # rewind from the final state and the tape alone; compare every pre-wall state and the start
                    Rb = S; good = True
                    for k in (1, 0):
                        Rb = unwall(Rb, tapes[k]); good &= bool((Rb == pre[k]).all())
                        hist = []
                        for t in range(W):
                            Rb = backc(Rb); hist.append(Rb.copy())
                        if k == 0:
                            hist0 = hist[::-1]       # hist0[m-1] = state at time W-m ... index: state after (W-1-i) steps
                    tot += 1; exact += int(good)
                    tapew.append(int(tapes[0].sum()))
                    # states at times 0..W of interval 0 in the rebuilt history: time W is pre[0], times W-1..0 are hist
                    states = [None] * (W + 1); states[W] = pre[0]
                    for i, st_ in enumerate(hist[::-1] if False else []): pass
                    # recompute simply: states[m] for m=W-1..0 are the back-run in order
                    Z = pre[0]
                    for m in range(W - 1, -1, -1):
                        Z = backc(Z); states[m] = Z
                    d = [int((st_[cp] != st_[(cp + 1) % 3]).sum() + 0) if True else 0 for st_ in states]
                    # damage = bits where the damaged copy differs from the two (equal) clean copies, measured against copy cp+1
                    d1 = [int((st_[cp] != st_[(cp + 1) % 3]).sum()) for st_ in states]
                    ones = [m for m, v in enumerate(d1) if v == 1]
                    # flip is written before step tau, so state time tau (after tau steps, flip just written) has damage 1 in the PRE-flip view: the rebuilt state at time tau is the flipped one
                    located += int(tau in ones); unique += int(ones == [tau])
    tp[f"L{L}_W{W}"] = {"runs": tot, "every_prewall_state_rebuilt_exactly_from_tape_and_end_state": exact,
        "flip_time_is_a_time_of_damage_weight_1": located, "flip_time_the_only_time_of_weight_1": unique,
        "tape_all_zero_when_no_flip": bool(tape_zero_noflip), "raw_tape_bits_per_wall": 2 * n,
        "mean_nonzero_tape_bits_at_next_wall": round(float(np.mean(tapew)), 3), "max_nonzero_tape_bits": int(max(tapew)),
        "min_nonzero_tape_bits": int(min(tapew))}
    print("tape", L, W, tp[f"L{L}_W{W}"], flush=True)
R["tape_rebuild"] = tp
json.dump(R, open(__import__("os").path.join(__import__("os").path.dirname(__import__("os").path.abspath(__file__)), "results.json"), "w"), indent=1, default=str)
print("done")
