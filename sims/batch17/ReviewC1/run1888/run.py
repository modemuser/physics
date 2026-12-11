import sys; sys.dont_write_bytecode = True
"""Run 1888: Newton and Coulomb as one statement: sources of rank k in the link space L (Gram 1 - J).
Own folder only. E8/E12 construction and the Fock static solver are copied from sims/run1886/run.py (not executed)."""
import json, os, itertools
import numpy as np
HERE = os.path.dirname(os.path.abspath(__file__))
out = []
def say(*a):
    s = " ".join(str(x) for x in a); print(s); out.append(s)
res = {}

# ---------------------------------------------------------------- 0. MAT-010 (sympy)
import sympy as sp
m_, q_, M_, Q_, r_ = sp.symbols('m q M Q r', positive=True)
up = (M_ + Q_) / (2 * r_); um = (M_ - Q_) / (2 * r_)
Np = (1 - up) / (1 + up); Nm = (1 - um) / (1 + um)            # N_pm = alpha_pm/omega_pm, alpha=(1-u)/2, omega=(1+u)/2
Nn = (Np + Nm) / 2; Phi = (Nm - Np) / 2
E = m_ * Nn + q_ * Phi
x = sp.symbols('x', positive=True)
Ex = sp.series(E.subs(r_, 1 / x), x, 0, 2).removeO()
say("0. MAT-010 energy E = m N + q Phi, N=(N+ + N-)/2, Phi=(N- - N+)/2, N±=(1-u±)/(1+u±), u±=(M±Q)/2r:")
say("   far field to O(1/r): " + str(sp.expand(Ex).subs(x, 1 / r_)) + "   (= m - (mM - qQ)/r)")
alt = sp.simplify(E - ((m_ - q_) / 2 * Np + (m_ + q_) / 2 * Nm))
say(f"   E = (m-q)/2 N+ + (m+q)/2 N-: difference {alt}.  In table +: passive coupling (m-q)/2, active strength (M+Q)/2; in table -: (m+q)/2 and (M-Q)/2:")
say("   the charge enters passively with the sign opposite to its active sign: this is the whole content of 'like charges push' there (the sign sits in the definition of Phi).")

# ---------------------------------------------------------------- E8, E12 (copied)
EDGES = [(1, 3), (3, 4), (4, 5), (5, 6), (6, 7), (7, 8), (2, 4)]
C = 2 * np.eye(8, dtype=np.int64)
for i, j in EDGES: C[i - 1, j - 1] = C[j - 1, i - 1] = -1
def S(i):
    M = np.eye(8, dtype=np.int64); M[i - 1, :] -= C[i - 1, :]; return M
roots = set(tuple(np.eye(8, dtype=np.int64)[i]) for i in range(8)); fr = list(roots)
while fr:
    new = []
    for r in fr:
        for i in range(1, 9):
            t = tuple(S(i) @ np.array(r))
            if t not in roots: roots.add(t); new.append(t)
    fr = new
ROOTS = np.array(sorted(roots), dtype=np.int64); assert len(ROOTS) == 240
theta = max(ROOTS, key=lambda r: r.sum())
c8 = S(8) @ S(7) @ S(6) @ S(1) @ S(5) @ S(3) @ S(2) @ S(4)
Sth = np.eye(8, dtype=np.int64) - np.outer(theta, theta @ C)
W = Sth @ c8
J4 = np.ones((4, 4), dtype=np.int64)
G12 = np.zeros((12, 12), dtype=np.int64); G12[:8, :8] = C; G12[8:, 8:] = np.eye(4, dtype=np.int64) - J4
ip = lambda a, b: a @ G12 @ b
ext = lambda a: np.concatenate([a, np.zeros(4, dtype=np.int64)])
def nlink(j): e = np.zeros(12, dtype=np.int64); e[8 + j] = 1; return e
refl12 = lambda beta: np.eye(12, dtype=np.int64) - np.outer(beta, beta @ G12)
C8blk = np.eye(12, dtype=np.int64); C8blk[:8, :8] = c8
theta12 = ext(theta)
T = [refl12(-nlink(j) - theta12) @ C8blk for j in range(4)]
gT = np.array([int(ip(ext(W @ a), theta12)) for a in ROOTS])
ok = all(np.array_equal(T[j] @ ext(a), ext(W @ a) + g * nlink(j)) for j in range(4) for a, g in zip(ROOTS, gT))
say(f"\nE12 set up (copied). T_j a = W a + g(a) n_j on 240 roots, 4 links: {ok}")

# ---------------------------------------------------------------- frame of L
v_ = np.array([[1, 1, 1], [1, -1, -1], [-1, 1, -1], [-1, -1, 1]]) / np.sqrt(3)
nfr = np.array([np.sqrt(3) / 2 * np.concatenate([[1.0], v_[j]]) for j in range(4)])
eta4 = np.array([-1.0, 1, 1, 1]); GJ = np.diag(eta4)
assert np.allclose(nfr @ GJ @ nfr.T, np.eye(4) - np.ones((4, 4)))
Nfr = nfr.sum(0)                                   # = 2 sqrt3 (1,0,0,0)
dot = lambda a, b: a @ GJ @ b

# ---------------------------------------------------------------- Fock solver on the k-fold tensor power of L
def kron_pow(s, k):
    out_ = np.ones(1)
    for _ in range(k): out_ = np.kron(out_, s)
    return out_
def eta_pow(k):
    out_ = np.ones(1)
    for _ in range(k): out_ = np.kron(out_, eta4)
    return out_
def static_E(N, m, g, etas, ca, cb, r, p=0.0):
    """modes with Krein signs etas; walker a couples with coefficients ca (coordinates of the source), b with cb.
    coupling c = eta<S,e> = coordinate S_idx. H = [[0, W^H],[eta W, omega]]; second order -eta sum|W|^2/omega."""
    qs = 2 * np.pi * np.arange(N) / N
    om = np.sqrt(m ** 2 + 4 * np.sin(qs / 2) ** 2)
    sel = np.where((np.abs(ca) + np.abs(cb)) > 1e-14)[0]
    nm = len(sel)
    H = np.zeros((1 + nm * N, 1 + nm * N), dtype=complex); et = []
    for mu, idx in enumerate(sel):
        Wq = g * (ca[idx] + cb[idx] * np.exp(-1j * qs * r)) * om ** p / np.sqrt(N)
        sl = slice(1 + mu * N, 1 + (mu + 1) * N)
        H[0, sl] = np.conj(Wq); H[sl, 0] = etas[idx] * Wq
        H[np.arange(1 + mu * N, 1 + (mu + 1) * N), np.arange(1 + mu * N, 1 + (mu + 1) * N)] = om
        et += [etas[idx]] * N
    em = np.diag([1.0] + et)
    assert np.max(np.abs(H.conj().T @ em - em @ H)) < 1e-12
    ev = np.linalg.eigvals(H)
    E0 = ev[np.argmin(np.abs(ev))]
    return float(E0.real), float(np.max(np.abs(ev.imag)))
def e_int(N, m, g, etas, Sa, Sb, r=0, p=0.0):
    z = 0 * Sa
    Eab, i1 = static_E(N, m, g, etas, Sa, Sb, r, p)
    Ea, i2 = static_E(N, m, g, etas, Sa, z, r, p)
    Eb, i3 = static_E(N, m, g, etas, z, Sb, r, p)
    return Eab - Ea - Eb, max(i1, i2, i3)
N, m_c, g_c = 16, 0.25, 0.03
qs = 2 * np.pi * np.arange(N) / N; om = np.sqrt(m_c ** 2 + 4 * np.sin(qs / 2) ** 2); K1_0 = float(np.mean(1 / om))

# completeness check and signatures
say("\n1. mode spaces: Sym^k of L with the induced form (signs: each time index gives a minus)")
from math import comb
for k in range(0, 4):
    pos = sum(comb(3 + (k - m - 1), 3 - 1) if k - m >= 0 and True else 0 for m in range(0, k + 1, 2)) if False else None
    npos = nneg = 0
    for mt in range(k + 1):                                   # mt time indices, k-mt space indices: Sym^(k-mt) of 3 dims
        dim = comb(k - mt + 2, 2)
        if mt % 2 == 0: npos += dim
        else: nneg += dim
    say(f"   k={k}: {comb(k+3,3)} components, signature ({npos}+, {nneg}-)")
    res[f"sig{k}"] = [npos, nneg]
rng = np.random.default_rng(1)
sa_, sb_ = rng.normal(size=4), rng.normal(size=4)
for k in (1, 2, 3):
    lhs = float(np.sum(eta_pow(k) * kron_pow(sa_, k) * kron_pow(sb_, k)))
    say(f"   completeness k={k}: sum_e eta_e S^a_e S^b_e = {lhs:.10f}  vs <s_a,s_b>^k = {dot(sa_, sb_) ** k:.10f}")

# ---------------------------------------------------------------- 2. vector source reproduced (k=1)
say("\n2. REPRODUCTION of CRY-1202 (k=1): source g_a N/4 (average of four ticks), full L, flat vertex; like bits g_a=g_b=1")
Sv = kron_pow(Nfr / 4, 1)
Ei, im = e_int(N, m_c, g_c, eta_pow(1), Sv, Sv)
pred = -2 * g_c ** 2 * dot(Nfr / 4, Nfr / 4) * K1_0
say(f"   exact {Ei:+.6f}  second order {pred:+.6f}  <s,s>={dot(Nfr/4,Nfr/4):+.4f}  (CRY-1202: 0.001510 vs 0.001495) max|Im E| {im:.1e}")
res["k1"] = dict(exact=Ei, pred=pred)

# ---------------------------------------------------------------- 3. tensor source
say("\n3. TENSOR SOURCE S = c s(x)s in Sym^2 (all in the 16-component tensor square; only Sym^2 is excited)")
def tens(s, c=1.0): return c * kron_pow(s, 2)
def tab(name, Sa, Sb, k, c=1.0):
    Eex, im = e_int(N, m_c, g_c, eta_pow(k), Sa, Sb)
    fac = float(np.sum(eta_pow(k) * Sa * Sb))
    pr = -2 * g_c ** 2 * fac * K1_0
    say(f"   {name:46s} <S_a,S_b> = {fac:+.5f}  E_exact {Eex:+.6f}  E_2nd {pr:+.6f}  {'attract' if Eex < -1e-9 else ('repel' if Eex > 1e-9 else 'zero')}  |Im E| {im:.0e}")
    return dict(name=name, factor=fac, exact=Eex, second=pr, imE=im)
t3 = []
t3.append(tab("same link n_1 (x) n_1 both", tens(nfr[0]), tens(nfr[0]), 2))
t3.append(tab("links n_1, n_2", tens(nfr[0]), tens(nfr[1]), 2))
t3.append(tab("coherent 4-tick average (N/4)^2", tens(Nfr / 4), tens(Nfr / 4), 2))
Sinc = sum(kron_pow(nfr[j], 2) for j in range(4)) / 4
t3.append(tab("incoherent average (1/4) sum n_j (x) n_j", Sinc, Sinc, 2))
t3.append(tab("c_a = +1, c_b = -1 (coherent)", tens(Nfr / 4), tens(Nfr / 4, -1.0), 2))
res["tensor"] = t3
Smat = Sinc.reshape(4, 4)
say(f"   incoherent average as a 4x4 matrix (frame t,x,y,z): diag {np.round(np.diag(Smat), 6).tolist()}, off-diagonal max {np.max(np.abs(Smat-np.diag(np.diag(Smat)))):.1e}: dust-like (3/4) plus pressure (1/4) per space axis; trace_eta = {-Smat[0,0]+np.trace(Smat[1:,1:]):+.4f} (traceless: radiation-like)")
say(f"   coherent (N/4)^2: diag {np.round(np.diag(tens(Nfr/4).reshape(4,4)),6).tolist()} (dust only)")
# single link decomposition
Sj = tens(nfr[0]).reshape(4, 4)
pos = Sj[0, 0] ** 2 + sum(Sj[i, j] ** 2 for i in range(1, 4) for j in range(1, 4)); neg = sum(Sj[0, i] ** 2 + Sj[i, 0] ** 2 for i in range(1, 4))
say(f"   n_j (x) n_j: weight on positive-norm components (tt, ij) {pos:.5f}, on negative-norm (ti) {neg:.5f}: cancels, induced norm {pos-neg:+.1e}")

say("\n   label independence and candidates for c (E_int(0) exact, g_2 = 0.03 N=16 m=0.25), source coherent (N/4)^2 c_a c_b:")
cands = {"c=1 both (one hop a step; e-e-, e-e+, e-nu, u-u... all the same)": (1.0, 1.0),
         "c=m: m_a=0.10, m_b=0.20 (mass angle)": (0.10, 0.20),
         "c=T: T=+1 both (forward walkers)": (1.0, 1.0), "c=T: T_a=+1, T_b=-1 (a body and its time mirror)": (1.0, -1.0)}
base = e_int(N, m_c, g_c, eta_pow(2), tens(Nfr / 4), tens(Nfr / 4))[0]
Ee15, _ = e_int(N, m_c, g_c / 15, eta_pow(2), tens(Nfr / 4, 15.0), tens(Nfr / 4, 15.0))
say(f"   c=15 both with g_2 = 0.03/15: E = {Ee15:+.6f} = the c=1 value (only g_2 c enters); at g_2 = 0.03 and c = 15 the coupling g c = 0.45 is outside the perturbative range (exact diag gives {e_int(N, m_c, g_c, eta_pow(2), tens(Nfr/4,15.0), tens(Nfr/4,15.0))[0]:+.4f} against 225 x base = {225*base:+.4f}: third order and beyond: a MISS of the naive scaling, a scope note, not a result)")
ct = []
for nm_, (ca, cb) in cands.items():
    Ee, _ = e_int(N, m_c, g_c, eta_pow(2), tens(Nfr / 4, ca), tens(Nfr / 4, cb))
    say(f"   {nm_:62s} E = {Ee:+.6f}   E/E(1,1) = {Ee/base:+.5f}  (c_a c_b = {ca*cb:+.4f})")
    ct.append(dict(name=nm_, E=Ee, ratio=Ee / base))
res["candidates"] = ct
say("   pair table with the VECTOR source g_a N/4 (colour-average bit) next to the TENSOR source (c=1): vector depends on the bit, tensor does not")
bits = {"e-": 1.0, "e+": -1.0, "nu": 0.0, "u": -2 / 3, "d": 1 / 3}
for A_, B_ in [("e-", "e-"), ("e-", "e+"), ("e-", "nu"), ("u", "u"), ("u", "d")]:
    Ev, _ = e_int(N, m_c, g_c, eta_pow(1), bits[A_] * Nfr / 4, bits[B_] * Nfr / 4)
    say(f"   {A_:3s} {B_:3s} vector E = {Ev:+.6f} ({'repel' if Ev>1e-9 else ('attract' if Ev<-1e-9 else 'none')});  tensor E = {base:+.6f} (attract)")
# inertia and equivalence
say("   fall of body a in the field of b: acceleration ~ c_a c_b / m_inertial,a. Equivalence (all bodies fall alike) needs c_a proportional to m_inertial,a:")
for nm_, cf in {"c=1": lambda m: 1.0, "c=m (rest frequency)": lambda m: m, "c=tan m (inertia of the walk)": lambda m: np.tan(m), "c=15": lambda m: 15.0}.items():
    a1 = cf(0.1) / np.tan(0.1); a2 = cf(0.5) / np.tan(0.5)
    say(f"   {nm_:32s} accel(m=0.1)/accel(m=0.5) = {a1/a2:.4f}")
# moving sources
say("\n   moving sources s=(1,v): factor <s_a,s_b>^2 = (1 - v_a.v_b)^2 (k=2) and (…)^1 (k=1)")
mv = []
for nm_, va, vb in [("both at rest", [0, 0, 0], [0, 0, 0]), ("both move 0.6 along x", [0.6, 0, 0], [0.6, 0, 0]), ("a at rest, b moves 0.6", [0, 0, 0], [0.6, 0, 0]), ("parallel null rays", [1, 0, 0], [1, 0, 0]),
                    ("antiparallel null rays", [1, 0, 0], [-1, 0, 0]), ("perpendicular null rays", [1, 0, 0], [0, 1, 0])]:
    sa = np.array([1.0] + va); sb = np.array([1.0] + vb)
    for k in (1, 2):
        Ee, _ = e_int(N, m_c, g_c, eta_pow(k), 0.5 * kron_pow(sa, k), 0.5 * kron_pow(sb, k))
        pr = -2 * g_c ** 2 * 0.25 * dot(sa, sb) ** k * K1_0
        mv.append(dict(case=nm_, k=k, exact=Ee, pred=pr, base=dot(sa, sb)))
        say(f"   {nm_:26s} k={k}  <s_a,s_b> = {dot(sa,sb):+.3f}  E exact {Ee:+.6f}  E 2nd order {pr:+.6f}")
res["moving"] = mv

# ---------------------------------------------------------------- 4. general k
say("\n4. ONE STATEMENT: E_int = -2 g_k^2 c_a c_b <s_a,s_b>^k K(r); sources of rank k = 0..3 (like sources, c_a = c_b = 1)")
srcs = {"time-like (1,0,0,0)": (np.array([1.0, 0, 0, 0]), np.array([1.0, 0, 0, 0])),
        "null, two links n_1, n_2": (nfr[0], nfr[1]),
        "null, same link n_1": (nfr[0], nfr[0]),
        "space-like (0,1,0,0)": (np.array([0, 1.0, 0, 0]), np.array([0, 1.0, 0, 0]))}
gen = []
for sname, (sa, sb) in srcs.items():
    for k in (0, 1, 2, 3):
        if k == 0:
            Ee, im = e_int(N, m_c, g_c, np.array([1.0]), np.array([1.0]), np.array([1.0])); fac = 1.0
        else:
            Sa = 0.5 * kron_pow(sa, k) if sname.startswith("time") or sname.startswith("space") else kron_pow(sa, k) * 0.5
            Sb = 0.5 * kron_pow(sb, k) if sname.startswith("time") or sname.startswith("space") else kron_pow(sb, k) * 0.5
            Ee, im = e_int(N, m_c, g_c, eta_pow(k), Sa, Sb); fac = float(np.sum(eta_pow(k) * Sa * Sb))
        pr = -2 * g_c ** 2 * fac * K1_0
        gen.append(dict(source=sname, k=k, factor=fac, exact=Ee, second=pr, imE=im))
        say(f"   {sname:26s} k={k}  <S,S>={fac:+.5f}  E exact {Ee:+.6f}  2nd {pr:+.6f}  {'repel' if Ee>1e-9 else ('attract' if Ee<-1e-9 else 'zero')}  |Im E| {im:.0e}")
res["general"] = gen
say("   (amplitude 0.5 on every source so that the three-quantum sector stays small; k=0 is one positive-norm mode, no link index)")

# ---------------------------------------------------------------- 5. r dependence
say("\n5. r dependence: 1D, W ~ omega^(-1/2) (link coordinate is the field): E_int(r) = -2 g^2 c c <S,S> K(r)")
Nl, ml = 256, 0.02
ql = 2 * np.pi * np.arange(Nl) / Nl; oml = np.sqrt(ml ** 2 + 4 * np.sin(ql / 2) ** 2)
K1d = lambda r: float(np.mean(oml ** (-2) * np.cos(ql * r)))
vals = [K1d(r) for r in range(0, 9)]
say("   K(r), r=0..8: " + " ".join(f"{x:.4f}" for x in vals) + f"   slope r=1..6 {np.mean(np.diff(vals)[1:6]):+.5f} (linear, the 1D Coulomb/Poisson shape for every k)")
Wat = 1.3932039296856768591842
q3 = 2 * np.pi * (np.arange(64) + 0.5) / 64 - np.pi
qx, qy, qz = np.meshgrid(q3, q3, q3, indexing="ij")
om2 = 2 * (1 - np.cos(qx) * np.cos(qy) * np.cos(qz))
row = []
for rv in [(4, 0, 0), (2, 2, 2), (6, 0, 0), (4, 4, 4), (8, 0, 0)]:
    c = np.cos(qx * rv[0] + qy * rv[1] + qz * rv[2]); K2 = Wat / 2 - float(np.mean((1 - c) / om2)); R = float(np.linalg.norm(rv))
    row.append((R, 4 * np.pi * R * K2))
say("   3D body-centred cubic net, N=64: 4 pi |r| K(r) = " + " ".join(f"|r|={R:.2f}:{x:.3f}" for R, x in row) + "  -> 4, i.e. K = 1/(pi r) in cell units")
res["bcc"] = row
say("   so in 3D: E_int = -(2/pi) g_k^2 c_a c_b <s_a,s_b>^k / r for every k; for the four-tick source: k=1: +(3/(2 pi)) g_1^2 g_a g_b / r; k=2 coherent: -(9/(8 pi)) g_2^2 c_a c_b / r, incoherent: -(3/(2 pi)) g_2^2 c_a c_b / r")

# ---------------------------------------------------------------- 6. ratio
say("\n6. ratio of the k=2 to the k=1 energy between two electrons at rest (|g_a| = 1, c = c_a = c_b):")
for nm_, P in [("coherent 9/16", 9 / 16), ("incoherent 3/4", 3 / 4)]:
    say(f"   {nm_}: |E_2/E_1| = (g_2/g_1)^2 c^2 x {P/(3/4):.4f}")
say("   Planck-ratio guide (from memory): G m_e^2 / (e^2/4 pi eps0) = (m_e/m_P)^2 / alpha ~ 2.4e-43; with c = mass angle per tick m_e t_tick one needs c^2 (g_2/g_1)^2 ~ 1e-43..1e-42.")
for base_, nm_ in [(30, "30"), (240, "240"), (248, "248"), (2, "2")]:
    say(f"   counting guide: 1e-42 = {nm_}^-{42*np.log(10)/np.log(base_):.1f}")
say(f"   exp(-{42*np.log(10):.1f}) = 1e-42")

# ---------------------------------------------------------------- 7. the shear
say("\n7. THE DAY'S SHEAR on the explicit 12 x 12 matrices")
def Esh(n, v):
    X = np.outer(v, n @ G12) - np.outer(n, v @ G12)
    return np.eye(12, dtype=np.int64) + X - (ip(v, v) // 2) * np.outer(n, n @ G12), X
Mj = np.linalg.matrix_power(T[0], 30)
bvec = (Mj @ nlink(1) - nlink(1) - 15 * nlink(0))[:8]
assert np.all((Mj @ nlink(1) - nlink(1) - 15 * nlink(0))[8:] == 0)
v = -ext(bvec)
Ej, X = Esh(nlink(0), v)
I12 = np.eye(12, dtype=np.int64)
say(f"   T_1^30 = E(n_1, -b): {np.array_equal(Mj, Ej)};  <b,b> = {int(bvec @ C @ bvec)}; (E-1)^2 != 0: {np.any(np.linalg.matrix_power(Ej-I12,2)!=0)}; (E-1)^3 = 0: {np.all(np.linalg.matrix_power(Ej-I12,3)==0)}; X^3=0: {np.all(np.linalg.matrix_power(X,3)==0)}")
X2h = (X @ X) // 2 if np.all((X @ X) % 2 == 0) else None
say(f"   E = 1 + X + X^2/2 exactly: {np.array_equal(Ej, I12 + X + X2h)}")
# linear term on labels
Xa = np.array([X @ ext(a) for a in ROOTS]); fb = ROOTS @ C @ bvec
say(f"   linear term on every E8 label: X a = <a,b> n_1 (<a,b> = f(a) in {sorted(set(fb.tolist()))}): {all(np.array_equal(Xa[i], int(fb[i]) * nlink(0)) for i in range(240))}; X^2 a = 0 on all labels: {all(np.all(X@X@ext(a)==0) for a in ROOTS)}")
Q = X2h
cols = {f"n_{k+1}": (Q @ nlink(k)) for k in range(4)}
say("   quadratic term X^2/2 on link vectors: " + "; ".join(f"{k} -> {tuple(int(t) for t in w_[8:])} (E8 part {int(np.abs(w_[:8]).sum())})" for k, w_ in cols.items()))
say(f"   so X^2/2 x = -15 <x,n_1> n_1 for x in L: components excited: n_1 only; <n_1,n_1> = 0. X^2/2 acts as 0 on every E8 label: {all(np.all(Q@ext(a)==0) for a in ROOTS)}")
say(f"   coefficient: -<v,v>/2 = -{int(bvec@C@bvec)//2}; label-free (same b for every label), depends only on the link part <x,n_1>.")
# tick
P = np.eye(12, dtype=np.int64); P[:8, :8] = W
Et, Xt = Esh(nlink(0), -theta12)
say(f"   PER TICK: T_1 = E(n_1, -theta) . diag(W, I): {np.array_equal(T[0], Et @ P)} (all four links: {all(np.array_equal(T[j], Esh(nlink(j), -theta12)[0] @ P) for j in range(4))}); (E_t - 1)^3 = 0: {np.all(np.linalg.matrix_power(Et-I12,3)==0)}, (E_t-1)^2 != 0: {np.any(np.linalg.matrix_power(Et-I12,2)!=0)}; <theta,theta> = {int(theta@C@theta)}, quadratic coefficient <theta,theta>/2 = 1")
say("   so the one tick has the same two-term structure (linear: the bit g(a) = <W a, theta>; quadratic: universal coefficient 1 on n_j), with the non-commuting W between ticks;")
say(f"   the day's quadratic coefficient 15 is NOT 30 x 1: composition of the thirty shears (conjugated by W^t) gives 15, half of the naive sum (computed, not explained).")
res["shear"] = dict(b2=int(bvec @ C @ bvec), quad=int(bvec @ C @ bvec) // 2)
# the quadratic source acting as Sym^2 source
say("   the quadratic term as a Sym^2 source n_j (x) n_j: single link induced norm 0 (see 3.): two walkers on the SAME link give E_int = 0 exactly; walkers on different links give <n_j,n_k>^2 = 1; the average over the four links (incoherent) gives 3/4 > 0, coherent 9/16 > 0:")
for nm_, Sa, Sb in [("15 n_1(x)n_1 both", 15 * kron_pow(nfr[0], 2), 15 * kron_pow(nfr[0], 2)), ("15 n_1(x)n_1, 15 n_2(x)n_2", 15 * kron_pow(nfr[0], 2), 15 * kron_pow(nfr[1], 2)),
                    ("15 incoherent four-link average", 15 * Sinc, 15 * Sinc)]:
    fac = float(np.sum(eta_pow(2) * Sa * Sb))
    say(f"   {nm_:34s} <S_a,S_b> = {fac:+.3f}  (= 225 x {fac/225:+.4f}); second order -2 g^2 <S,S> K = {-2*g_c**2*fac*K1_0:+.4f} (g=0.03; large coefficient, not diagonalised)")
say("   Sources of rank 0, 1, 2 in the expansion of E = 1 + X + X^2/2 = exp(X): the identity (rank 0), X (rank 1, label reading f(a) along n_j), X^2/2 (rank 2, universal); X^3 = 0.")
# ---------------------------------------------------------------- 8. products of day-shears
import sympy as sp, itertools as it
say("\n8. PRODUCTS OF DAY-SHEARS (our doubling: 1, 2, then 4, 8 links)")
def obj(M): return np.array(M, dtype=object)
Ej = [obj(np.linalg.matrix_power(T[j], 30)) for j in range(4)]
I12o = obj(np.eye(12, dtype=np.int64))
def mpow(M, n):
    R = I12o.copy()
    for _ in range(n): R = R.dot(M)
    return R
def nilp(P, nmax=14):
    A = P - I12o; R = A.copy()
    for n in range(1, nmax + 1):
        if not np.any(R != 0): return n
        R = R.dot(A)
    return None
say("(a) exact 12x12 integer matrices, products of the four day-shears E_j = T_j^30 (all orders of the factors):")
ra = {}
for m in (1, 2, 3, 4):
    for sub in it.combinations(range(4), m):
        Ns = set(); 
        for perm in it.permutations(sub):
            P = I12o.copy()
            for j in perm: P = P.dot(Ej[j])
            Ns.add(nilp(P))
        ra[str(sub)] = sorted(Ns, key=lambda x: (x is None, x))
        say(f"   factors {tuple(j+1 for j in sub)}: least N with (P-1)^N = 0 over all {len(list(it.permutations(sub)))} orders: {ra[str(sub)]} (None = not nilpotent up to 14)")
res["nilp_orders"] = ra
P4 = I12o.copy()
for j in range(4): P4 = P4.dot(Ej[j])
for sub in [(0, 1), (0, 1, 2), (0, 1, 2, 3)]:
    P = I12o.copy()
    for j in sub: P = P.dot(Ej[j])
    evs = np.linalg.eigvals(np.array(P, dtype=float)); evs = sorted(evs, key=lambda z: -abs(z))
    say(f"   eigenvalues of E_1..E_{len(sub)} (product in order): " + " ".join(f"{z.real:.4f}{z.imag:+.4f}j" if abs(z.imag) > 1e-6 else f"{z.real:.4f}" for z in evs if abs(abs(z) - 1) > 1e-6 or abs(z.imag) > 1e-6 or True)[:300] + f"; max |lambda| {abs(evs[0]):.4f}")
say(f"   E_1E_2E_3E_4 unipotent: {np.all(np.abs(np.linalg.eigvals(np.array(P4-I12o,dtype=float)))<1e-6)}; det = {sp.Matrix(P4.tolist()).det()}")
Tp = np.eye(12, dtype=np.int64)
for j in range(4): Tp = Tp @ T[j]
ev = np.linalg.eigvals(Tp.astype(float))
say(f"   the plain product T_1T_2T_3T_4 (ticks, not days): spectral radius {np.max(np.abs(ev)):.6f}; |eigenvalue| set {sorted(set(np.round(np.abs(ev),4).tolist()))}; max entry of its 30th power {np.max(np.abs(np.linalg.matrix_power(Tp,30))) }  ((K T_1)^4 not built: K, the cyclic symmetry of the links, not identified here; no comparison with run 1877's growth factors made)")
# (b) polynomials in s on the abstract space {b, a(label, <a,b>=1), n_1..n_nl}: the shear's formulas use only this Gram data
def model(nl, nL=None):
    nL = nL or nl
    n = 2 + nL; G = np.zeros((n, n), dtype=object)
    G[0, 0] = 30; G[0, 1] = G[1, 0] = 1; G[1, 1] = 2
    for i in range(2, n):
        for j in range(2, n):
            G[i, j] = 0 if i == j else -1
    def unit(i): e = np.zeros(n, dtype=object); e[i] = 1; return e
    A, B = [], []
    for j in range(nl):
        nj = unit(2 + j); b = unit(0)
        A.append(-np.outer(b, nj.dot(G)) + np.outer(nj, b.dot(G)))
        B.append(-15 * np.outer(nj, nj.dot(G)))
    return n, G, A, B
def polymul(P, Qp):
    out_ = [None] * (len(P) + len(Qp) - 1)
    for i, p in enumerate(P):
        for j, q in enumerate(Qp):
            t = p.dot(q); out_[i + j] = t if out_[i + j] is None else out_[i + j] + t
    return out_
say("(b) P(s) = prod E_j(s), E_j(s) = E(n_j, -s b) = 1 + s X_j + s^2 X_j^2/2, on the Gram data {<b,b>=30, <a,b>=1 (label, f=1), <n_i,n_j>=-1, <n,b>=<n,a>=0}:")
resb = {}
for nl, nL in ((1, 4), (2, 4), (3, 4), (4, 4), (8, 8)):
    n, G, A, B = model(nl, nL)
    I = np.eye(n, dtype=object) * 1
    I = np.array([[1 if i == j else 0 for j in range(n)] for i in range(n)], dtype=object)
    chk = all(np.array_equal(A[j].dot(A[j]), 2 * B[j]) and not np.any(A[j].dot(A[j]).dot(A[j])) for j in range(nl))
    degs = set(); canon = None; same = {}
    orders = list(it.permutations(range(nl))) if nl <= 4 else [tuple(range(nl)), tuple(reversed(range(nl)))]
    polys = {}
    for perm in orders:
        P = [I]
        for j in perm: P = polymul(P, [I, A[j], B[j]])
        polys[perm] = P
    canon = polys[orders[0]]
    top = max(k for k, Pk in enumerate(canon) if np.any(Pk != 0))
    topall = sorted(set(max(k for k, Pk in enumerate(P) if np.any(Pk != 0)) for P in polys.values()))
    agree = [all(np.array_equal(P[k], canon[k]) if k < len(P) else not np.any(canon[k]) for P in polys.values()) for k in range(len(canon))]
    say(f"   {nl} link(s): X^2/2 = B_j and X^3 = 0 checked: {chk}; highest k with P_k != 0: {topall} (expected at most {2*nl}); P_k the same for every order of the factors, k=0..{len(canon)-1}: {agree}")
    P1m = sum(canon[1:], canon[0]); ev1 = np.linalg.eigvals(np.array(P1m, dtype=float))
    say(f"   model P(1): max |eigenvalue| {np.max(np.abs(ev1)):.4f} (12x12 real product, same factors: see eigenvalues above); P(1) unipotent: {bool(np.all(np.abs(ev1-1)<1e-6))}")
    resb[nl] = dict(top=topall, agree=agree)
    # structure of each P_k: label column, b column, link columns
    iL = list(range(2, n))
    GL = sp.Matrix([[G[i, j] for j in iL] for i in iL])
    for k in range(1, len(canon)):
        Pk = canon[k]
        if not np.any(Pk != 0): continue
        a_col = Pk[:, 1]; b_col = Pk[:, 0]
        lab = f"label a -> b:{a_col[0]}f a:{a_col[1]}f links:{[int(x) for x in a_col[2:]]}f" if np.any(a_col != 0) else "label a -> 0 (universal: does not read the label)"
        M = sp.Matrix([[Pk[i, j] for j in iL] for i in iL])
        if np.any(np.array(M.tolist(), dtype=object) != 0):
            tau = M * GL.inv(); ts = (tau + tau.T) / 2; ta = (tau - tau.T) / 2
            nrm = lambda t: (t * GL * t.T * GL).trace()
            ll = f"links->links: tau(sym) norm {nrm(ts)}, tau(antisym) norm {nrm(ta)}, max |coefficient| {max(abs(x) for x in tau)}"
        else: ll = "links->links: 0"
        lb = np.any(Pk[0, 2:] != 0) if True else None
        say(f"      k={k:2d}: {lab}; links->b: {[int(x) for x in Pk[0,2:]] if np.any(Pk[0,2:]!=0) else 0}; {ll}") if nl <= 2 or k in (2 * nl - 1, 2 * nl, 2 * nl - 2) else None
res["products"] = resb
say("(c) reading of (a), (b) in the closing section of lab_notes.md")
with open(os.path.join(HERE, "out.txt"), "w") as f: f.write("\n".join(out) + "\n")
with open(os.path.join(HERE, "results.json"), "w") as f: json.dump(res, f, indent=1, default=float)
