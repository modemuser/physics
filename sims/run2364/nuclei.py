"""run2364 part 2: static spin-isospin ground states of t, He-3, He-4 (all pairs neighbours, distinct slots) with the
W layer (tau . tau', unitary sign); effective pull per pair; then the four lightest from run 2363's universal curves."""
import itertools, json
import numpy as np
from physics.light import nucleus as LN
from physics.matter import slots as S
slots = sorted({frozenset(S.slot(tuple(p))) for p in LN.nucleus_objects()["protons"]}, key=sorted)
t3 = np.diag([.5, -.5]); tp = np.array([[0, 1.], [0, 0]]); tm = tp.T; I2 = np.eye(2)
s = [np.array([[0, 1], [1, 0.]]) / 2, np.array([[0, -1j], [1j, 0]]) / 2, np.diag([.5, -.5])]
def op(A, mats):  # mats: {nucleon index: 4x4 on (isospin x spin)}
    out = np.array([[1.]])
    for i in range(A): out = np.kron(out, mats.get(i, np.eye(4)))
    return out
def pairH(A, i, j, b):
    """2 (V.V')_op SWAP_sigma for nucleons i, j; V.V' = 6 b - 9/2 + 30 (t.t'), t = tau/2; SWAP = 1/2 + 2 s.s'"""
    H = np.zeros((4 ** A, 4 ** A), complex)
    tt = [(np.kron(t3, I2), np.kron(t3, I2)), (np.kron(tp, I2), np.kron(tm, I2)), (np.kron(tm, I2), np.kron(tp, I2))]
    VV = (6 * b - 4.5) * op(A, {}) + 30 * (op(A, {i: tt[0][0], j: tt[0][1]}) + .5 * op(A, {i: tt[1][0], j: tt[1][1]}) + .5 * op(A, {i: tt[2][0], j: tt[2][1]}))
    SW = .5 * op(A, {}) + 2 * sum(op(A, {i: np.kron(I2, x), j: np.kron(I2, x)}) for x in s)
    return 2 * VV @ SW
def T3(A): return sum(op(A, {i: np.kron(t3, I2)}) for i in range(A))
res = {}
for name, A, z in (("deuteron", 2, 1), ("triton", 3, 1), ("helium-3", 3, 2), ("helium-4", 4, 2)):
    best = None
    tz = np.real(np.diag(T3(A))); sector = np.flatnonzero(np.isclose(tz, z - A / 2))
    for sl in itertools.combinations(slots, A):
        H = sum(pairH(A, i, j, len(sl[i] & sl[j])) for i, j in itertools.combinations(range(A), 2))
        E = np.linalg.eigvalsh(H[np.ix_(sector, sector)])[0].real
        pairs = A * (A - 1) // 2; g = -E / pairs
        if best is None or g > best[0]: best = (g, [len(sl[i] & sl[j]) for i, j in itertools.combinations(range(A), 2)])
    res[name] = best; print(f"{name}: best pull per pair {best[0]:.3f} w (pair slot relations b {best[1]})", flush=True)
json.dump(res, open("sims/run2364/results_nuclei.json", "w"), indent=1)
# the four lightest from the universal curves (run 2363): x_A = (g_A / g_d) x_t, one scale x_t
lo = json.load(open("sims/run2363/results_low.json")); hi = json.load(open("sims/run2363/results.json"))
def curve(A, R2lo, R2hi):
    c = {float(x): b for x, b in lo[f"{A}|{R2lo}"].items()}; c.update({float(x): b for x, b in hi[f"{A}|{R2hi}"].items() if float(x) > 1})
    xs = np.array(sorted(c)); return xs, np.array([c[x] for x in xs])
C = {2: curve(2, 162, 50), 3: curve(3, 32, 18), 4: curve(4, 8, 8)}
F = lambda A, x: float(np.interp(x, *C[A])) if x <= C[A][0][-1] else np.nan
rt = res["triton"][0] / res["deuteron"][0]; r4 = res["helium-4"][0] / res["deuteron"][0]
print(f"pull ratios to the deuteron's: t {rt:.3f}, He-4 {r4:.3f} (the table needs about 0.84 in Wigner's limit)")
print(" x_t   B_d/k   t/d    He-4/d")
for xt in [0.75, 0.8, 0.9, 1.0, 1.2, 1.5, 2.0, 3.0, 4.0, 6.0]:
    d = F(2, xt)
    if d > 0: print(f" {xt:4.2f}  {d:6.3f}  {F(3, rt*xt)/d:6.2f}  {F(4, r4*xt)/d:7.2f}")
