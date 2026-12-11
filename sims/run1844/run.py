"""Run 1844: the democratic tick-walk. Exact (sympy / integers) for the coin and the lattice step; double precision for spectra.
State psi(root alpha, link j); one tick: coin on j, then alpha -> W alpha with the phase exp(i g(alpha) theta_j).
Day operator on a fixed root alpha (product over the ring's 30 ticks, last factor on the left)."""
import sys, json, itertools, collections
sys.path.insert(0, '<local-path>')
from lib_batch9 import *
import numpy as np, sympy as sp
np.set_printoptions(linewidth=200, precision=6, suppress=True)
RES = {}; OUT = []
def say(*a):
    s = " ".join(str(x) for x in a); print(s); OUT.append(s)

# ---------- setup from run 1842 (same conventions)
B = BASIS_MAT12; Bt = B.T.astype(float); Bti = np.linalg.inv(Bt)
def split(M): return np.rint(Bti @ M @ Bt).astype(np.int64)
G = G_SPLIT12
C8o = word12(OUT_ORDER_8)
th12 = np.zeros(12, dtype=np.int64); th12[:8] = THETA8
def beta(j): return -LINKS_INT[j] - th12
Tm = [split(refl12_root(beta(j)) @ C8o) for j in range(4)]
assert (split(T_MAT12) == Tm[0]).all()
gv = Tm[0][8, :8].copy()
GAIN = np.array([int(gv @ np.array(r)) for r in ROOTS])
RI = ROOT_INDEX
Widx = [RI[tuple(int(x) for x in (W_MAT @ np.array(r)))] for r in ROOTS]       # W as a permutation of the root list
Fv = np.array([int(np.array(r) @ C8 @ B_A) for r in ROOTS])                   # f(alpha) = <alpha, B_A>
# check T_j alpha = W alpha + g n_j, same gain for every j
for j in range(4):
    for i, r in enumerate(ROOTS):
        img = Tm[j] @ np.r_[np.array(r), np.zeros(4, dtype=np.int64)]
        exp = np.r_[W_MAT @ np.array(r), np.eye(4, dtype=np.int64)[j] * GAIN[i]]
        assert (img == exp).all()
say("setup: T_j alpha = W alpha + g(alpha) n_j for all 4 x 240 (exact); gain histogram", dict(collections.Counter(GAIN.tolist())), "; f histogram", dict(sorted(collections.Counter(Fv.tolist()).items())))
# 30 gains sum to -f
def orbit(i):
    o = [i]
    while Widx[o[-1]] != i: o.append(Widx[o[-1]])
    return o
seen = set(); rings = []
for i in range(240):
    if i in seen: continue
    o = orbit(i); seen |= set(o); rings.append(o)
say("W-cycles on the 240 roots:", len(rings), "lengths", sorted(collections.Counter(len(o) for o in rings).items()))
assert all(sum(GAIN[Widx_i] for Widx_i in [x for x in [rr for rr in range(0)]]) == 0 for _ in [0])
for o in rings:
    L = len(o); s30 = sum(GAIN[o[t % L]] for t in range(30)); assert s30 == -Fv[o[0]], (s30, Fv[o[0]])
say("sum of 30 gains along each ring = -f (exact, all 23 rings)")

# ================= 1. the coin
say("\n== 1. the coin")
Cs = sp.Matrix(4, 4, lambda i, j: sp.Rational(1, 2) - (1 if i == j else 0))      # J/2 - 1
Gs = sp.Matrix(4, 4, lambda i, j: 0 if i == j else -1)                           # Gram of n_1..n_4
N = sp.Matrix([1, 1, 1, 1])
# vectors are columns of coefficients in the n-basis: C acts on coefficient vectors
ok_iso = sp.simplify(Cs.T * Gs * Cs - Gs) == sp.zeros(4, 4)
NN = (N.T * Gs * N)[0]
def sN(v): return v - 2 * (v.T * Gs * N)[0] / NN * N
ok_ref = all((Cs * sp.eye(4)[:, k] + sN(sp.eye(4)[:, k])) == sp.zeros(4, 1) for k in range(4))
ok_ref_all = sp.simplify(Cs + sp.Matrix(4, 4, lambda i, j: 0) - (-1) * sp.Matrix.hstack(*[sN(sp.eye(4)[:, k]) for k in range(4)])) == sp.zeros(4, 4)
say(f"<N,N> = {NN}; C = J/2 - 1: isometry of Gram 1-J: {ok_iso}; C n_k = N/2 - n_k = -s_N(n_k) for k=1..4: {ok_ref}; C = -s_N as matrices: {ok_ref_all}; det C = {Cs.det()}; C^2 = 1: {Cs*Cs == sp.eye(4)}; eigenvalues {Cs.eigenvals()}; entries integral: False (1/2)")
# symmetric sector of the eight-link Grover coin S8 = J8/4 - 1 on (u,u)
S8 = sp.Matrix(8, 8, lambda i, j: sp.Rational(1, 4) - (1 if i == j else 0))
u = sp.Matrix(sp.symbols('u1:5'))
uu = sp.Matrix.vstack(u, u)
ok_S8 = sp.simplify(S8 * uu - sp.Matrix.vstack(Cs * u, Cs * u)) == sp.zeros(8, 1)
say("S_8 (u,u) = (C u, C u) exact (C is the eight-link Grover coin restricted to the forward=backward amplitudes):", ok_S8)
RES['coin'] = dict(iso=bool(ok_iso), minus_reflection=bool(ok_ref), det=int(Cs.det()), S8_sym_sector=bool(ok_S8))
# S4-invariant unitaries a + bJ
say("S_4-invariant 4x4 unitaries: a + bJ, eigenvalue a on the 3-dim complement of N, a + 4b on N: unitary iff |a| = |a+4b| = 1, i.e. a = e^{i alpha}, b = (e^{i beta} - e^{i alpha})/4: a two-phase family; overall phase e^{i alpha} is a global phase per tick (30 ticks: e^{30 i alpha}), the one free angle chi = beta - alpha:")
say("   C_chi = 1 + (e^{i chi} - 1) J/4. chi = 0: no coin; chi = pi: 1 - J/2 = -C; C itself = -C_pi (global phase -1, equal after an even number of ticks). The 4x4 DFT is not S_4-invariant (not in the family).")

# ================= building blocks
sv = np.array([[1, 1, 1], [1, -1, -1], [-1, 1, -1], [-1, -1, 1]]) / 2.0        # space parts of n_j, cube sides
assert np.allclose(sv @ sv.T - 0.75 * np.ones((4, 4)) + 0 , np.eye(4) * 0 + (sv @ sv.T - 0.75))
Gcheck = sv @ sv.T - 0.75
assert np.allclose(Gcheck, np.ones((4, 4)) * -1 + np.eye(4)), Gcheck   # Gram 1 - J  (J-1... off diag -1, diag 0)
Cn = 0.5 * np.ones((4, 4)) - np.eye(4)
def coin_chi(chi, a=1.0):
    return a * (np.eye(4) + (np.exp(1j * chi) - 1) * np.ones((4, 4)) / 4)
def thetas(q, kappa=0.0): return kappa + sv @ np.asarray(q, float)          # theta_j = kappa + q . s_j
def day(gains, th, coin=Cn, variant="V0"):
    """gains: list of 30 gains from the start root; day operator on the start root's link space."""
    g = np.array(gains, float)
    if variant == "V3": g = -g
    D = np.eye(4, dtype=complex)
    for t in range(30):
        gt = g[(t + 1) % 30] if variant == "V2" else g[t]
        S = np.diag(np.exp(1j * gt * th))
        D = (coin @ S @ D) if variant == "V1" else (S @ coin @ D)
    return D
def phases(D): return np.sort(np.angle(np.linalg.eigvals(D)))
def ring_gains(o, start=0): L = len(o); return [GAIN[o[(start + t) % L]] for t in range(30)]
def AB(gains): return sum(gains[1::2]), sum(gains[0::2])                       # A: odd ticks (coefficient of Theta), B: even ticks (of C Theta C)

# unitarity
rg = np.random.RandomState(0)
th_r = rg.uniform(-3, 3, 4)
for var in ("V0", "V1", "V2", "V3"):
    for cn in (Cn, -Cn, coin_chi(0.7)):
        D = day(ring_gains(rings[0]), th_r, cn, var); assert np.allclose(D.conj().T @ D, np.eye(4))
say("\nunitarity of the day operator for V0..V3 and coins C, -C, C_0.7: ok (1e-15)")

# ================= 2. rings
say("\n== 2. the 23 rings: f, (A,B), kinds in both labellings, first-order dispersion")
kindA = lambda i: RA['labels'][i]['kind']
clsB = lambda i: RB['labels'][i]['cls']
Cn_s = sp.Matrix(4, 4, lambda i, j: sp.Rational(1, 2) - (1 if i == j else 0))
rows = []
rng = np.random.RandomState(7)
dirs = {"x": [1, 0, 0], "y": [0, 1, 0], "z": [0, 0, 1], "d": [1, 1, 1]}
dirs = {k: np.array(v, float) / np.linalg.norm(v) for k, v in dirs.items()}
rand_dirs = [v / np.linalg.norm(v) for v in rng.randn(24, 3)]
def H1(A, Bc, th):
    Th = np.diag(th); return A * Th + Bc * Cn @ Th @ Cn
for ri, o in enumerate(rings):
    gains = ring_gains(o); A, Bc = AB(gains)
    f = int(Fv[o[0]]); L = len(o)
    row = dict(ring=ri, length=L, f=f, A=int(A), B=int(Bc), kindsA=sorted(collections.Counter(kindA(i) for i in o).items()),
               kindsB=sorted(collections.Counter(clsB(i) for i in o).items()), gains=[int(x) for x in gains[:L]] if L < 30 else None)
    # check first order vs exact: D(lam) ~ exp(i H1)
    lam = 1e-4; th = thetas(lam * dirs["x"])
    D = day(gains, th)
    pe = phases(D); p1 = np.sort(np.linalg.eigvalsh(H1(A, Bc, th)))
    row['first_order_err_at_1e-4'] = float(np.max(np.abs(pe - p1)))
    # first-order eigenvalue / lam along axes and diagonal (kappa = 0)
    spec = {}
    for nm, d in dirs.items():
        spec[nm] = [float(x) for x in np.sort(np.linalg.eigvalsh(H1(A, Bc, thetas(d))))]
    row['speeds_per_day'] = spec
    # isotropy: sorted eigenvalue spread over random directions
    ev = np.array([np.sort(np.linalg.eigvalsh(H1(A, Bc, thetas(d)))) for d in rand_dirs])
    row['isotropy_spread'] = float(np.max(ev.max(0) - ev.min(0)))
    # exponent: exact day operator at lam = 1e-2, 2e-2: max |omega|
    om1 = np.max(np.abs(phases(day(gains, thetas(1e-2 * dirs["x"]))))); om2 = np.max(np.abs(phases(day(gains, thetas(2e-2 * dirs["x"])))))
    row['max_omega_exponent_x'] = float(np.log(om2 / om1) / np.log(2)) if om1 > 1e-12 else None
    # D(0) exactly 1?
    row['D0_is_1'] = bool(np.allclose(day(gains, np.zeros(4)), np.eye(4)))
    # variants: spectra identical (V1, V2), V3 = theta -> -theta
    thr = rng.uniform(-2.5, 2.5, 4)
    p0 = phases(day(gains, thr))
    row['V1_same'] = bool(np.allclose(p0, phases(day(gains, thr, variant="V1"))))
    row['V2_same'] = bool(np.allclose(p0, phases(day(gains, thr, variant="V2"))))
    row['V3_equals_minus_theta'] = bool(np.allclose(phases(day(gains, thr, variant="V3")), phases(day(gains, -thr))))
    row['V3_same_as_V0'] = bool(np.allclose(phases(day(gains, thr, variant="V3")), p0))
    row['minusC_same'] = bool(np.allclose(p0, phases(day(gains, thr, -Cn))))
    # parity swap: start one tick later -> same spectrum
    row['start_shift_same'] = bool(np.allclose(p0, phases(day(ring_gains(o, 1), thr))))
    rows.append(row)
RES['rings'] = rows
say(f"{'ring':>4} {'L':>2} {'f':>3} {'A':>4} {'B':>4}  isotropy_spread  exponent  first-order check   kinds in tick's frame (A) | old labels (B)")
for r in rows:
    say(f"{r['ring']:>4} {r['length']:>2} {r['f']:>3} {r['A']:>4} {r['B']:>4}  {r['isotropy_spread']:.2e}  {r['max_omega_exponent_x']}  {r['first_order_err_at_1e-4']:.1e}   {r['kindsA']} | {r['kindsB']}")
say("all D(0) = 1:", all(r['D0_is_1'] for r in rows), "; V1 same spectrum:", all(r['V1_same'] for r in rows), "; V2 same:", all(r['V2_same'] for r in rows),
    "; start one tick later same:", all(r['start_shift_same'] for r in rows), "; -C same:", all(r['minusC_same'] for r in rows),
    "; V3 = theta -> -theta:", all(r['V3_equals_minus_theta'] for r in rows), "; V3 same spectrum as V0:", sum(r['V3_same_as_V0'] for r in rows), "of 23")
say("odd-length rings have A = B = -f/2:", all(r['A'] == r['B'] == -r['f'] // 2 for r in rows if r['length'] % 2 == 1 and r['f'] % 2 == 0),
    "; (A,B) table:", sorted(set((r['length'], r['f'], r['A'], r['B']) for r in rows)))

# symbolic first order
say("\n-- first-order generator H1 = A Theta + B C Theta C, exact characteristic polynomial")
t1, t2, t3, t4, Asym, Bsym, w = sp.symbols('t1 t2 t3 t4 A B w')
Th = sp.diag(t1, t2, t3, t4)
H1s = Asym * Th + Bsym * Cn_s * Th * Cn_s
tau = t1 + t2 + t3 + t4
chk = (Cn_s * Th * Cn_s - Th - sp.Matrix(4, 4, lambda i, j: tau / 4 - ([t1, t2, t3, t4][i] + [t1, t2, t3, t4][j]) / 2)) == sp.zeros(4, 4)
say("C Theta C = Theta + (tau/4) J - (J Theta + Theta J)/2 (tau = sum theta_j):", chk)
cp = sp.factor((H1s - w * sp.eye(4)).det())
say("general charpoly of H1:", cp)
for nm, sub in (("B = 0", {Bsym: 0}), ("A = B", {Bsym: Asym}), ("A = -B", {Bsym: -Asym})):
    say(f"  {nm}:", sp.factor(cp.subs(sub)))
# in cube coordinates: theta_j = kappa + q.s_j
kap, qx, qy, qz = sp.symbols('kappa qx qy qz')
sS = [sp.Matrix(v) / 2 for v in ([1, 1, 1], [1, -1, -1], [-1, 1, -1], [-1, -1, 1])]
sub_c = {t: kap + (sS[j].T * sp.Matrix([qx, qy, qz]))[0] for j, t in enumerate((t1, t2, t3, t4))}
for nm, sub in (("A = B", {Bsym: Asym}), ("A = -B", {Bsym: -Asym}), ("B = 0", {Bsym: 0})):
    e = sp.factor(sp.expand(cp.subs(sub).subs(sub_c)))
    say(f"  cube coordinates, {nm}:", e)
RES['charpoly_general'] = str(cp)

# numeric look at the A = B (odd ring) and the roots with f = 0
say("\n-- first-order eigenvalues (kappa = 0, |q| = 1) in units of A (A = B case) and of c (B = -A case):")
for lab, (a_, b_) in (("A=B=1", (1, 1)), ("A=-B=1", (1, -1)), ("B=0,A=1", (1, 0)), ("A=0,B=1", (0, 1))):
    for nm in ("x", "d"):
        say(f"   {lab} q along {nm}:", np.sort(np.linalg.eigvalsh(H1(a_, b_, thetas(dirs[nm])))))
    say(f"   {lab} kappa=1, q = 0:", np.sort(np.linalg.eigvalsh(H1(a_, b_, thetas([0, 0, 0], 1.0)))))

# f = 0 roots
f0 = [i for i in range(240) if Fv[i] == 0]
say("\nroots with f = 0:", len(f0), "; rings holding them:", sorted(set(ri for ri, o in enumerate(rings) if o[0] in f0 or any(i in f0 for i in o))),
    "; (A,B) of those rings:", sorted(set((r['length'], r['A'], r['B']) for r in rows if r['f'] == 0)))
RES['f0_rings'] = [(r['ring'], r['length'], r['A'], r['B']) for r in rows if r['f'] == 0]

# ================= 3. g = 1 equals the scattering walk (forward four-link version)
say("\n== 3. fictitious ring, all gains 1, against (S C)^30")
th = rng.uniform(-3, 3, 4)
S1 = np.diag(np.exp(1j * th))
D_fict = day([1] * 30, th)
ok = np.allclose(D_fict, np.linalg.matrix_power(S1 @ Cn, 30))
say("day operator with all 30 gains = 1 equals (S C)^30, S = diag(e^{i theta_j}):", ok, "; (A,B) = (15,15): first-order H1 = 15 (Theta + C Theta C)")
# eight-link scattering walk: restricted to forward=backward symmetric amplitudes it is NOT invariant under the hop; show the gap
S8n = np.full((8, 8), 0.25) - np.eye(8)
def step8(th): return np.diag(np.r_[np.exp(1j * th), np.exp(-1j * th)]) @ S8n
# check invariance of the symmetric sector under the 8-link step: hop sends (u,u) to (e^{i th} u, e^{-i th} u), not symmetric
M = step8(th); P = np.kron(np.array([[1], [1]]), np.eye(4)) / np.sqrt(2)
leak = np.linalg.norm(M @ P - P @ (P.T @ M @ P))
say("eight-link scattering step: leakage out of the forward=backward sector (|| M P - P P^T M P ||):", float(leak), "(nonzero: the gain-1 forward-only walk is a one-handed quarter of the scattering walk, not a sector of it)")
# compare with scattering walk spectrum along a cube axis for the g = 1 day: cone speed of the g=1 four-link day: eigenvalues of 15 (Theta + C Theta C)
ev15 = np.sort(np.linalg.eigvalsh(H1(15, 15, thetas(1e-3 * dirs["x"]))) / 1e-3)
say("g = 1 ring, first order per day along x (per unit q, cube sides):", ev15)
RES['g1_equals_SC30'] = bool(ok)

# ================= 3b. representative rings, exact day operator
say("\n== 3b. exact dispersion of representative rings (kappa = 0)")
def pick(pred):
    for r in rows:
        if pred(r): return r
reps = {}
reps['f0_standing(c,-c)'] = pick(lambda r: r['f'] == 0 and r['A'] == -r['B'] and r['A'] != 0)
reps['f0_other'] = pick(lambda r: r['f'] == 0 and not (r['A'] == -r['B'] and r['A'] != 0))
reps['lepton_like_A(e^c or L)'] = pick(lambda r: any(k in ('e^c', 'ebar') for k, _ in r['kindsA']))
reps['quark_like_A(Q or d^c)'] = pick(lambda r: any(k in ('Q', 'Qbar', 'd^c', 'dbar') for k, _ in r['kindsA']) and r['f'] != 0)
reps['lepton_like_B'] = pick(lambda r: any(k in ('e', 'nu', 'electron', 'lepton') or 'e' == k[:1] for k, _ in r['kindsB']) and r['f'] != 0)
for nm, r in reps.items():
    if r is None: say(nm, ": none"); continue
    say(f"{nm}: ring {r['ring']} L={r['length']} f={r['f']} A={r['A']} B={r['B']} A-kinds {r['kindsA']} B-classes {r['kindsB']}")
RES['reps'] = {k: (v['ring'] if v else None) for k, v in reps.items()}
disp = {}
for nm, r in reps.items():
    if r is None: continue
    gains = ring_gains(rings[r['ring']])
    out = {}
    for dn, d in dirs.items():
        tbl = []
        for lam in (0.01, 0.02, 0.05, 0.1, 0.3, 0.6, 1.0):
            tbl.append((lam, [float(x) for x in phases(day(gains, thetas(lam * d)))]))
        out[dn] = tbl
        # exponent fit of the largest branch between 0.01 and 0.02
        a1 = max(abs(x) for x in tbl[0][1]); a2 = max(abs(x) for x in tbl[1][1])
        out[dn + "_exponent"] = float(np.log(a2 / a1) / np.log(2)) if a1 > 1e-12 else None
        out[dn + "_speed"] = a1 / 0.01
    disp[nm] = out
    say(f" {nm}: ring {r['ring']}; largest-branch exponent along x,y,z,diag: {[round(out[d+'_exponent'],3) if out[d+'_exponent'] else None for d in 'xyzd']}; speeds per day {[round(out[d+'_speed'],4) for d in 'xyzd']}")
    for dn in ("x", "d"):
        for lam, ph in out[dn][::2]:
            say(f"     dir {dn} lam {lam}: phases {np.round(ph, 4)}")
RES['disp'] = disp

# chi scan: gap at k = 0
say("\n-- coin phase scan (item 1 V4): D_ring(0) = (C_chi)^30: eigenphase 30 chi on the N-direction, 0 on the three others")
scan = []
r0 = rows[0]
for chi in (0.0, np.pi, np.pi / 2, 2 * np.pi / 30, 1.0, 2 * np.pi / 15):
    D0 = day(ring_gains(rings[0]), np.zeros(4), coin_chi(chi))
    ph = phases(D0)
    scan.append((float(chi), [float(x) for x in ph]))
    say(f"  chi = {chi:.4f}: D(0) eigenphases {np.round(ph, 4)}  (30 chi mod 2pi = {((30*chi+np.pi)%(2*np.pi)-np.pi):.4f})")
RES['chi_scan'] = scan
# gapped case: chi = 1.0, one ring: branch near gap vs q
rr = next(r for r in rows if r['length'] == 30)
gains = ring_gains(rings[rr['ring']])
Delta = ((30 * 1.0 + np.pi) % (2 * np.pi)) - np.pi
say(f"  gapped case chi = 1.0 (Delta = {Delta:.4f}), ring {rr['ring']} (f={rr['f']}): gapped-branch omega^2 - Delta^2 over lam^2 (small lam), x, y, z, diag:")
gap_iso = {}
for dn, d in dirs.items():
    lam = 0.02
    ph = phases(day(gains, thetas(lam * d), coin_chi(1.0)))
    # branch nearest Delta
    om = ph[np.argmin(np.abs(ph - Delta))]
    gap_iso[dn] = float((om ** 2 - Delta ** 2) / lam ** 2)
say("   ", gap_iso)
RES['gapped_branch_coefficient'] = gap_iso

# ================= 4. conservation
say("\n== 4. what is constant on a ring (conserved per tick) in each labelling")
def const_on_rings(vals):
    return sum(1 for o in rings if len(set(vals[i] for i in o)) == 1)
fieldsA = {k: [RA['labels'][i][k] for i in range(240)] for k in ('f', 'Y', 'T3', 'Q', 'col', 'wk', 'kind')}
fieldsB = {k: [RB['labels'][i][k] for i in range(240)] for k in ('f', 'Y', 'T3', 'Q', 'BL', 'col_w', 'h', 'cls')}
cons = {}
for nm, fl in (("A", fieldsA), ("B", fieldsB)):
    for k, v in fl.items():
        cons[f"{nm}.{k}"] = const_on_rings(v)
say("rings (of 23) on which the label is constant:", cons)
RES['constant_on_rings'] = cons
# U^30 is diagonal in the root: U^30 commutes with every function of the root; check block structure on a ring explicitly
o = rings[0]; L = len(o)
th = rng.uniform(-2, 2, 4)
# one-tick operator on C^240 x C^4 restricted to ring 0, power 30
n = L * 4
U = np.zeros((n, n), dtype=complex)
for a in range(L):
    S = np.diag(np.exp(1j * GAIN[o[a]] * th))
    b = (a + 1) % L
    U[4 * b:4 * b + 4, 4 * a:4 * a + 4] = S @ Cn
U30 = np.linalg.matrix_power(U, 30)
offd = max(np.abs(U30[4 * b:4 * b + 4, 4 * a:4 * a + 4]).max() for a in range(L) for b in range(L) if a != b)
dd = max(np.abs(U30[4 * a:4 * a + 4, 4 * a:4 * a + 4] - day(ring_gains(o, a), th)).max() for a in range(L))
say(f"U^30 on ring 0 (length {L}): off-diagonal (between roots) block norm {offd:.1e}; diagonal blocks equal the day operators {dd:.1e}; unitary: {np.allclose(U.conj().T@U, np.eye(n))}")
RES['U30_block'] = dict(offdiag=float(offd), diag_err=float(dd))

# ================= 5. the honest lattice step
say("\n== 5. honest lattice step on |alpha + m n_k, j>: coin on j, then T_{j'} on the lattice vector")
Ln = [np.eye(12, dtype=np.int64)[8 + j] for j in range(4)]
def vecs(e8, l): v = np.zeros(12, dtype=np.int64); v[:8] = e8; v[8:] = l; return v
def n8(x): x = np.asarray(x[:8], dtype=np.int64); return int(x @ C8 @ x)
tab = {}
agg = collections.defaultdict(lambda: [0.0, 0.0, 0.0, 0.0])     # m -> [total weight, weight E8 part root, weight E8 part = W alpha, weight E8 part 0]
for i, r in enumerate(ROOTS):
    for k in range(4):
        for m in (1, -1, 2, -2, 3, -3):
            v = vecs(np.array(r), np.eye(4, dtype=np.int64)[k] * m)
            for jp in range(4):
                w_ = 0.25
                img = Tm[jp] @ v
                e8 = img[:8]
                spect = vecs(W_MAT @ np.array(r), np.eye(4, dtype=np.int64)[jp] * GAIN[i] + np.eye(4, dtype=np.int64)[k] * m)   # the simple rule: label W alpha, place x + g n_j'
                a = agg[m]; a[0] += w_
                if n8(e8) == 2: a[1] += w_
                if (img == spect).all(): a[2] += w_
                if n8(e8) == 0: a[3] += w_
for m in sorted(agg):
    a = agg[m]
    tab[m] = dict(weight=a[0], fraction_E8_part_is_root=a[1] / a[0], fraction_equals_simple_rule=a[2] / a[0], fraction_E8_part_zero=a[3] / a[0])
    say(f"  m = {m:+d}: share of amplitude with an E8 root as label {a[1]/a[0]:.4f}; share exactly as the simple rule predicts {a[2]/a[0]:.4f}; E8 part 0: {a[3]/a[0]:.4f}")
tot = sum(a[0] for a in agg.values())
say("  over all m = +-1,+-2,+-3: root fraction", sum(a[1] for a in agg.values()) / tot, "; simple-rule fraction", sum(a[2] for a in agg.values()) / tot)
RES['honest_step'] = {str(k): v for k, v in tab.items()}
# structure: for k != j': E8 part = W alpha + m theta; link part = g n_j' + m (n_k + n_j'); for k = j': (g+m) n_j
okform = True
for i, r in enumerate(ROOTS[:60]):
    for k in range(4):
        for jp in range(4):
            m = 2
            img = Tm[jp] @ vecs(np.array(r), np.eye(4, dtype=np.int64)[k] * m)
            if k == jp: ex = vecs(W_MAT @ np.array(r), np.eye(4, dtype=np.int64)[jp] * (GAIN[i] + m))
            else: ex = vecs(W_MAT @ np.array(r) + m * THETA8, np.eye(4, dtype=np.int64)[jp] * (GAIN[i] + m) + np.eye(4, dtype=np.int64)[k] * m)
            okform &= bool((img == ex).all())
say("  exact form: T_j' (alpha + m n_k) = W alpha + m theta + (g + m) n_j' + m n_k  (k != j');  = W alpha + (g + m) n_j'  (k = j'):", okform)
# reachable E8 labels after one step from a root + m n_k: size of the label set
# unitary on the full set: permutation x coin
say("  the honest step is U = sum_j'  P_{T_j'} (x) |j'><j'| C : a permutation of lattice vectors times the coin: unitary on every T-closed set; the set 'E8 root + m n_k' is not T-closed.")


# ================= extra checks
say("\n== extras")
for ri in (3, 5, 12, 15, 17, 19, 20, 21, 22):
    o = rings[ri]; print_g = [int(GAIN[i]) for i in o]
    say(f"  ring {ri} (L={len(o)}): gains along the ring {print_g}")
zero_rings = [ri for ri, o in enumerate(rings) if all(GAIN[i] == 0 for i in o)]
say("  rings with every gain 0 (stationary: D = C^30 = 1 exactly):", zero_rings, "holding", sum(len(rings[r]) for r in zero_rings), "roots; the tick-frame kinds there:", sorted(set(kindA(i) for r in zero_rings for i in rings[r])))
# isotropy scan over r = B/A
def spread(a_, b_):
    ev = np.array([np.sort(np.linalg.eigvalsh(H1(a_, b_, thetas(d)))) for d in rand_dirs])
    return float(np.max(ev.max(0) - ev.min(0)))
sc = []
for r_ in np.linspace(-3, 3, 61):
    sc.append((float(r_), spread(1.0, r_) / max(1e-12, np.max(np.abs(np.linalg.eigvalsh(H1(1.0, r_, thetas(dirs['x'])))))) ))
say("  relative anisotropy (spread of the first-order eigenvalues over 24 random directions / largest eigenvalue along x) versus r = B/A:",
    [(round(a, 2), round(b, 4)) for a, b in sc if abs(a - round(a)) < 1e-9 or b < 1e-9])
mins = [a for a, b in sc if b < 1e-9]
say("  isotropic (|spread| < 1e-9) only at r =", mins)
RES['isotropy_scan_r_zero_at'] = mins
# ring 22 exact versus the first-order cone
g22 = ring_gains(rings[22])
dev = {}
for dn, d in dirs.items():
    dev[dn] = []
    for lam in (0.01, 0.05, 0.1, 0.3, 0.6, 1.0):
        ph = phases(day(g22, thetas(lam * d)))
        pred = np.sort(np.angle(np.exp(1j * np.array([-15 * lam, 0, 0, 15 * lam]))))
        dev[dn].append((lam, float(np.max(np.abs(ph - pred)))))
say("  ring 22 (W; A=-15, B=15): max |exact phase - {-15 lam, 0, 0, +15 lam}| by direction and lam:", {k: [(a, f"{b:.1e}") for a, b in v] for k, v in dev.items()})
RES['ring22_deviation'] = dev
# is a gain-1 scattering-like check of speed: 15 cube sides a day = half a cube side a tick
say("  ring 22: omega = +-15 |q| per day, q in radians per cube side: 15 cube sides a day = 1/2 cube side a tick (the axis-step speed of CRY-579); kappa drops out (charpoly in cube coordinates).")
# group velocity isotropy of ring 22 exactly at finite q: check along random q the exact phases against 15|q| (wrapped) at |q| = 0.1
mx = 0
for d in rand_dirs:
    ph = phases(day(g22, thetas(0.1 * d)))
    mx = max(mx, np.max(np.abs(ph - np.array([-1.5, 0, 0, 1.5]))))
say("  ring 22, |q| = 0.1, 24 random directions: max deviation of the exact phases from {-1.5,0,0,1.5}:", f"{mx:.2e}")
RES['ring22_random_dir_dev_0p1'] = float(mx)
# gapped branch: finite lam check of shell-like growth
rr = next(r for r in rows if r['length'] == 30)
g30 = ring_gains(rings[rr['ring']])
tabg = []
for lam in (0.005, 0.01, 0.02, 0.05, 0.1):
    ph = phases(day(g30, thetas(lam * dirs['x']), coin_chi(1.0)))
    om = ph[np.argmin(np.abs(ph - Delta))]
    tabg.append((lam, float((om ** 2 - Delta ** 2) / lam ** 2)))
say("  gapped branch (chi = 1.0, ring", rr['ring'], ") (omega^2 - Delta^2)/lam^2 along x versus lam:", tabg)

json.dump(RES, open('<local-path>', 'w'), default=lambda o: o.tolist() if hasattr(o, 'tolist') else str(o), indent=1)
open('<local-path>', 'w').write("\n".join(OUT))

# ---- late check: rings with (A,B) = (0,0): is D = 1 for all theta?
rr_ = np.random.RandomState(3); devs = {}
for ri in (3, 5, 12, 15, 17, 19, 20, 21):
    if rows[ri]['A'] == 0 and rows[ri]['B'] == 0:
        devs[ri] = max(float(np.abs(day(ring_gains(rings[ri]), rr_.uniform(-3, 3, 4)) - np.eye(4)).max()) for _ in range(50))
say("\nrings with (A,B) = (0,0): max |D(theta) - 1| over 50 random theta (full BZ):", devs)
RES['zero_AB_rings_D_minus_1'] = devs
open('<local-path>', 'w').write("\n".join(OUT))
json.dump(RES, open('<local-path>', 'w'), default=lambda o: o.tolist() if hasattr(o, 'tolist') else str(o), indent=1)
