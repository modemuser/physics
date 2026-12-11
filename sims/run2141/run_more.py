"""run2141, second script (written AFTER run.py's results were seen; said so in lab_notes.md).
(1) T2: a control that keeps what the plain shuffles destroy: the frame map is LINEAR in the root; the control is the
    frame map turned by a random element of E8's Weyl group (still linear, still odd).
(2) T3, layout (i): what the top singular pair is (Z over one period; is tau linear in the root).
(3) which roots are the five views; (4) how far the level pins the tick.
Appends to results.json under 'after_the_fact'.
"""
import sys, os, json
sys.dont_write_bytecode = True
HERE = os.path.dirname(os.path.abspath(__file__)); ROOT = os.path.dirname(os.path.dirname(HERE)); sys.path.insert(0, ROOT)
import numpy as np
from collections import Counter, defaultdict
from fractions import Fraction as Fr
from physics import e8, tick, frame as cframe

npz = np.load(os.path.join(ROOT, 'sims', 'run2139', 'hop_paths.npz'))
R = npz['roots']; WPERM = npz['wperm']; SPACE2 = npz['space_parts_times_2']; C = e8.CARTAN; INDEX = e8.INDEX
LAY = {'i': npz['layouts'][0], 'ii': npz['layouts'][1], 'iii': npz['layouts'][2]}
BITS = np.array([tick.bits(r) for r in e8.ROOTS], dtype=np.int64)
NT = 960
GT = BITS[:, np.arange(NT + 1) % 30]
D = np.zeros((240, NT + 1, 4), dtype=np.int64)
for t in range(NT):
    D[:, t + 1] = D[:, t]; D[:, t + 1, t % 4] += GT[:, t + 1]
WPOW = np.zeros((NT + 1, 240), dtype=np.int64); WPOW[0] = np.arange(240)
for t in range(NT):
    WPOW[t + 1] = WPERM[WPOW[t]]
U2 = np.array([1, 2, 2, 3, 2, 2, 1, 1]); PU2 = R @ C @ U2
FRAME = np.array([cframe.frame(r) for r in e8.ROOTS], dtype=np.int64)
OUT = {}
rng = np.random.default_rng(11)

# (1) -----------------------------------------------------------------------------------------------
def weyl_perm():
    perm = np.arange(240)
    for _ in range(60):
        k = int(rng.integers(1, 9))
        M = tick.S[k]
        perm = np.array([INDEX[tuple(int(v) for v in M @ R[i])] for i in perm])
    return perm

perms = [weyl_perm() for _ in range(200)]
TT = 240
res = {}
for name, L in LAY.items():
    P = (D[:, 1:TT + 1] @ L).astype(float)
    inpl = (FRAME @ L).astype(float)
    for conv in ('current root', 'starting root'):
        def share(q0):
            q = q0[WPOW[1:TT + 1].T] if conv == 'current root' else np.broadcast_to(q0[:, None, :], P.shape)
            num = (P * q).sum((0, 2)) ** 2; den = (q * q).sum((0, 2))
            return float((num / den).sum() / (P * P).sum())
        real = share(inpl)
        vals = np.array([share(inpl[p]) for p in perms])
        res[f"({name}) simple rule, {conv}"] = dict(explained=real, weyl_turned_mean=float(vals.mean()), weyl_turned_sd=float(vals.std()),
            weyl_turned_max=float(vals.max()), z=float((real - vals.mean()) / vals.std()), turned_at_or_above=int((vals >= real).sum()))
        print(name, conv, res[f"({name}) simple rule, {conv}"])
# the frame's in-plane part is linear in the root: f(C4^i a) = <a, b_i>; its angle to u2 (layouts ii, iii)
Gi = np.linalg.pinv((R @ C).astype(float))                       # recover the vectors w with q(a) = <a, w>
for name, L in LAY.items():
    inpl = (FRAME @ L).astype(float)
    Wv = Gi @ inpl                                                # (8, 2): columns w_1, w_2 in simple-root coordinates
    lin = float(np.abs((R @ C) @ Wv - inpl).max())
    n2 = [float(Wv[:, k] @ C @ Wv[:, k]) for k in range(2)]
    cu = [float(Wv[:, k] @ C @ U2) for k in range(2)]
    res[f"({name}) in-plane frame as <a, w_k>"] = dict(max_error_of_linearity=lin, w_k_squared=n2, w_k_dot_u2=cu,
        cos2_with_u2=[cu[k] ** 2 / (n2[k] * 2) if n2[k] > 0 else None for k in range(2)])
    print(name, res[f"({name}) in-plane frame as <a, w_k>"])
OUT['T2_linear_control'] = res

# (2) -----------------------------------------------------------------------------------------------
L = LAY['i']
P = (D[:, 1:61] @ L).astype(float)
MA = P.transpose(0, 2, 1).reshape(480, 60)
Um, s, Vt = np.linalg.svd(MA, full_matrices=False)
Z = Vt[0] * np.sign(Vt[0][29]); tau = Um[:, 0].reshape(240, 2) * np.sign(Vt[0][29])
tt = np.arange(1, 61)
X = (R @ C).astype(float)
coef = np.linalg.lstsq(X, tau, rcond=None)[0]
lin_share = 1 - ((X @ coef - tau) ** 2).sum() / (tau ** 2).sum()
sinfit = np.sin(np.pi * tt / 60)
OUT['T3_layout_i_top_pair'] = dict(share=float(s[0] ** 2 / (s ** 2).sum()), Z_of_t_1_to_60=[round(float(z), 4) for z in Z],
    Z_one_sign=bool((Z >= -1e-12).all()), Z_at_60=float(Z[59]), cos_Z_with_sin_pi_t_over_60=float(Z @ sinfit / np.sqrt((Z @ Z) * (sinfit @ sinfit))),
    tau_linear_in_root_share=float(lin_share),
    shares_cumulative_top4=[float(x) for x in np.cumsum(s[:4] ** 2) / (s ** 2).sum()])
print(OUT['T3_layout_i_top_pair'])
# W's eigenvalues: exponents
ev = np.linalg.eigvals(tick.tick_matrix().astype(float))
OUT['W_eigen_exponents_of_30'] = sorted(int(round(np.angle(e) / (2 * np.pi) * 30)) % 30 for e in ev)
print(OUT['W_eigen_exponents_of_30'])

# (3) -----------------------------------------------------------------------------------------------
UQ = [Fr(tick.counts(r)[1] - tick.counts(r)[0], 30) for r in e8.ROOTS]
OUT['views_by_Mercator_class'] = {str(v): {str(k): n for k, n in sorted(Counter(UQ[i] for i in range(240) if PU2[i] == v).items())} for v in (-2, -1, 0, 1, 2)}
OUT['day_sum_by_view'] = {str(v): {str(k): n for k, n in sorted(Counter(int(BITS[i].sum()) for i in range(240) if PU2[i] == v).items())} for v in (-2, -1, 0, 1, 2)}
print(OUT['views_by_Mercator_class']); print(OUT['day_sum_by_view'])

# (4) -----------------------------------------------------------------------------------------------
lev = -D.sum(-1); cur = WPOW.T; f = BITS.sum(1)
span = defaultdict(lambda: [10 ** 9, -1])
for i in range(240):
    for t in range(NT + 1):
        s_ = span[(int(cur[i, t]), int(lev[i, t]))]; s_[0] = min(s_[0], t); s_[1] = max(s_[1], t)
w = defaultdict(int)
for (c, l), (a, b) in span.items():
    w[c] = max(w[c], b - a)
OUT['level_pins_tick_to_within'] = dict(note="largest spread of ticks t <= 960 sharing one (current root, level), flat start",
    roots_f_nonzero_max_spread=int(max(w[c] for c in range(240) if f[c] != 0)), roots_f_zero_min_spread=int(min(w[c] for c in range(240) if f[c] == 0)),
    by_abs_f={str(k): int(max(w[c] for c in range(240) if abs(f[c]) == k)) for k in range(7)})
print(OUT['level_pins_tick_to_within'])
r = json.load(open(os.path.join(HERE, 'results.json'))); r['after_the_fact'] = OUT
json.dump(r, open(os.path.join(HERE, 'results.json'), 'w'), indent=1)
