"""Item 3: H and the seats: the ring E_(-1), E_0, E_1, E_2, E_3; F; old-label meaning."""
from lib1829 import *
from part1 import Hs, H16, H0, A4l, D5old
RES3 = {}
tau8 = NS["tau8"]
def FV(t): return tuple(Fr(v) for v in t)
tau1, tau2, tau3, tau4 = (FV(tau8[j]) for j in (1, 2, 3, 4))
al = lambda k: tuple(Fr(int(i == k - 1)) for i in range(8))
sub = lambda u, v: tuple(a - b for a, b in zip(u, v))
add = lambda u, v: tuple(a + b for a, b in zip(u, v))
E = {1: tau1, 2: tau2, 3: tau3}
E[0] = sub(tau1, al(6)); E[-1] = sub(E[0], al(5))
assert sub(tau2, tau1) == al(7) and sub(tau3, tau2) == al(8)
RES3["E_pairings_with_nodes"] = {a: [str(fip(E[a], al(j))) for j in range(1, 9)] for a in E}
RES3["E_gram"] = {f"{a},{b}": str(fip(E[a], E[b])) for a in sorted(E) for b in sorted(E) if a <= b}
RES3["day_reading_omega4_on_E"] = {a: str(E[a][3]) for a in sorted(E)}      # <omega_4, v> = coefficient of alpha_4
def matF(M, v):
    return tuple(sum(Fr(int(M[i][j])) * v[j] for j in range(8)) for i in range(8))
# H on the five objects: H E_a = E_{pi(a)} + s ?
rows = []
for M in H16:
    pi = {}; shifts = set()
    for a in E:
        im = matF(M, E[a])
        found = None
        for b in E:
            s = sub(im, E[b])
            # candidate: same shift for all a
            pass
        rows.append(None) if False else None
    # try each candidate permutation by shift consistency: s = H E_a - E_b must be the same for all a
    best = None
    for b0 in E:
        s0 = sub(matF(M, E[-1]), E[b0])
        ok = True; perm = {-1: b0}
        for a in E:
            if a == -1: continue
            im = matF(M, E[a]); cand = [b for b in E if sub(im, E[b]) == s0]
            if len(cand) != 1: ok = False; break
            perm[a] = cand[0]
        if ok: best = (perm, s0); break
    rows.append(best)
rows = [r for r in rows if r is not None or True]
rows = [r for r in rows if r is not None]
# classify the 16: order by (colour orientation, arm orientation): get the permutation and the shift
tabH = []
for M, r in zip(H16, rows):
    perm, s0 = r
    # cycle notation
    seen = set(); cyc = []
    for a in (-1, 0, 1, 2, 3):
        if a in seen: continue
        c = [a]; seen.add(a); b = perm[a]
        while b != a: c.append(b); seen.add(b); b = perm[b]
        cyc.append(tuple(c))
    tabH.append(dict(perm=perm, cycles=cyc, shift=[str(t) for t in s0], word=None))
RES3["n_H_with_ring_permutation"] = len(tabH)
RES3["cycle_types"] = dict(Counter(tuple(sorted(len(c) for c in t["cycles"])) for t in tabH))
RES3["distinct_ring_cycles"] = sorted({str(t["cycles"]) for t in tabH})
RES3["distinct_shift"] = sorted({tuple(t["shift"]) for t in tabH})
# the projects hub-less H0 = apply 2,3,5,1,6,7,8 : its ring cycle
for M, t in zip(H16, tabH):
    if M.tobytes() == H0.tobytes(): RES3["H0_ring_cycle"] = t["cycles"]; RES3["H0_shift"] = t["shift"]
inv0 = None
# F = s_7 s_8 (s_8 first) on the five
F = Sk8[7] @ Sk8[8]
permF = {}
for a in E:
    im = matF(F, E[a]); cand = [b for b in E if im == E[b]]
    permF[a] = cand[0] if len(cand) == 1 else None
RES3["F_on_five_objects"] = permF
RES3["F_commutes_with_H"] = dict(Counter(bool((F @ M == M @ F).all()) for M in H16))
RES3["F_is_a_power_of_H_6"] = any(((np.linalg.matrix_power(M, 6) if True else None) == F).all() for M in H16)
RES3["F_equals_some_power_of_H"] = any(any((np.linalg.matrix_power(M, k) == F).all() for k in range(1, 30)) for M in H16)
RES3["F_order"] = order_of_mat(F)
# the pairings of the clock: H^15 = s_2, H^10 = colour Coxeter, H^6 = 5-clock; F against H^10
RES3["H10_equals_F"] = any((np.linalg.matrix_power(M, 10) == F).all() for M in H16)
# --- old-label meaning of the five objects: expand E_a on the basis (N1, N2/2 = T3v, N3, Yv, BLv, alpha_7, alpha_8, theta) exactly
basis = {"colour_a1": tuple(Fr(t) for t in al(1)), "T3": tuple(Fr(t) / 2 for t in al(2)), "colour_a3": tuple(Fr(t) for t in al(3)),
         "Y": tuple(Fr(t) for t in lh.Yv), "B-L": tuple(Fr(t) for t in lh.BLv), "a7": al(7), "a8": al(8), "theta": tuple(Fr(int(t)) for t in THETA)}
names = list(basis)
Bm = sp.Matrix([[sp.Rational(basis[n][i].numerator, basis[n][i].denominator) for n in names] for i in range(8)])
assert Bm.rank() == 8
dec = {}
for a in sorted(E):
    v = sp.Matrix([sp.Rational(t.numerator, t.denominator) for t in E[a]])
    sol = Bm.LUsolve(v)
    dec[a] = {n: str(sol[i]) for i, n in enumerate(names)}
RES3["E_in_old_label_basis"] = dec
alpha5 = sp.Matrix([sp.Rational(int(i == 4)) for i in range(8)]); s5 = Bm.LUsolve(alpha5)
RES3["alpha5_in_old_label_basis"] = {n: str(s5[i]) for i, n in enumerate(names)}
# readings of the five objects on the old sixteen (copy 1 and the other copies)
NM = lh.NAME_MAP
read = {}
for v in lh.COPIES[1]:
    pass
for cpy in (1, 2, 3, 4):
    for v in lh.COPIES[cpy]:
        nm = NM[v][0]
        read.setdefault((nm, cpy), []).append(tuple(str(fip(E[a], v)) for a in (-1, 0, 1, 2, 3)))
RES3["readings_E_m1_E0_E1_E2_E3_on_old_names"] = {f"{k[0]}[{k[1]}]": sorted(set(v)) for k, v in sorted(read.items())}
# the day reading on E_a, per H: <omega_4, E_a> all 3/2: the day does not separate the five objects
RES3["alpha5_old_class"] = lh.classify_root(tuple(int(t) for t in I8[4]))
if __name__ == "__main__":
    for k, v in RES3.items(): print(k, "=", v)
