"""run2364: the W exchange completes the day's isospin term; two-nucleon channels; light nuclei in Wigner's limit."""
import itertools, collections, json
import numpy as np
from physics import e8
from physics.particles.feynman import eps
from physics.nuclei import census as LN
from physics.nuclei import slots as S
o = LN.nucleus_objects(); PR = [tuple(x) for x in o["protons"]]; NE = [tuple(x) for x in o["neutrons"]]
R = [tuple(r) for r in e8.ROOTS]; add = lambda a, b: tuple(x + y for x, y in zip(a, b)); neg = lambda a: tuple(-x for x in a)
P = {frozenset(S.slot(p)): p for p in PR}; N = {frozenset(S.slot(n)): n for n in NE}
W = next(s for s in R if all(add(P[k], s) == N[k] for k in P))
print("W root found: n_k = p_k + W on all 10 slots", flush=True)
signs = collections.Counter()
for k, l in itertools.product(P, P):
    if k == l: continue
    b = len(k & l); signs[(b, eps(W, P[k]) * eps(neg(W), N[l]))] += 1
print("W1: exchange sign eps(W, p_k) eps(-W, n_l) by slot relation b (k != l):", dict(signs), flush=True)
sgn = [s for (_, s) in signs][0] if len({s for (_, s) in signs}) == 1 else None
# two-nucleon channels: isospin basis |p>,|n> per nucleon; spin basis 2 per nucleon
t3 = np.diag([1., -1.]); tp = np.array([[0, 1.], [0, 0]]); tm = tp.T
I2 = np.eye(2); SW = np.array([[1, 0, 0, 0], [0, 0, 1, 0], [0, 1, 0, 0], [0, 0, 0, 1.]])
def channels(b, e):
    VV = (6 * b - 4.5) * np.kron(I2, I2) + 7.5 * (np.kron(t3, t3) + e * 2 * (np.kron(tp, tm) + np.kron(tm, tp)))
    H = 2 * np.kron(VV, SW)  # energy in units of w; spin event: +1 triplet, -1 singlet
    w, v = np.linalg.eigh(H); out = []
    Tsq = np.kron(np.kron(t3, t3) + 2 * (np.kron(tp, tm) + np.kron(tm, tp)), np.eye(4))  # tau.tau'
    for i in range(len(w)):
        vec = v[:, i]; tt = vec @ Tsq @ vec; ss = vec @ np.kron(np.eye(4), SW) @ vec
        out.append((round(-w[i], 3), "T=0" if tt < -1 else "T=1", "S=1" if ss > 0 else "S=0"))
    return sorted(set(out), reverse=True)
res = {"sign": sgn}
for e, lab in ((sgn or 1, "bracket's sign"), (-(sgn or 1), "opposite sign")):
    print(f"W2 ({lab}, e = {e}): pull in units of w by channel", flush=True)
    for b in (0, 1, 2):
        ch = channels(b, e); res[f"{lab}|{b}"] = ch
        print(f"   b = {b}: " + ", ".join(f"{T} {Sp}: {p:+g}" for p, T, Sp in ch), flush=True)
json.dump(res, open("sims/run2364/results.json", "w"), indent=1)

# W1': the phase-free sign: rescaling |n_k> by c_k = eps(W, p_k) turns the element into eps(W, p_l) eps(-W, n_l),
# the W seesaw's own loop p -> n -> p on one slot
loop = collections.Counter(eps(W, P[k]) * eps(neg(W), N[k]) for k in P)
print("W1': loop sign eps(W, p_k) eps(-W, n_k) over the 10 slots:", dict(loop), flush=True)
