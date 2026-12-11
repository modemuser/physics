"""Run 1859: is the hand asymmetry (lag) forced? See lab_notes.md."""
import collections, json, math, os, sys, itertools
import numpy as np
import sympy as sp
from fractions import Fraction as Fr

HERE = os.path.dirname(os.path.abspath(__file__))
ROOT = "<local-path>"
for p in ("sims/batch9", "sims/run1660", "sims/run1803"):
    sys.path.insert(0, ROOT + "/" + p)
import lib_batch9 as ln9
import lib1659 as LB
import lib03

lines = []
def say(*a):
    s = " ".join(str(x) for x in a)
    print(s, flush=True); lines.append(s)
RES = {}

# ---------------- set-up (as in MassShellOnAnotBRings) ----------------
C8o = ln9.word12(ln9.OUT_ORDER_8)
th12 = np.zeros(12, dtype=np.int64); th12[:8] = ln9.THETA8
B12 = ln9.BASIS_MAT12; B12_inv = ln9.BASIS_INV12
Tm0 = np.rint(B12_inv.T @ (ln9.refl12_root(-ln9.LINKS_INT[0] - th12) @ C8o) @ B12.T).astype(np.int64)
gv = Tm0[8, :8].copy()
GAIN = np.array([int(gv @ np.array(r)) for r in ln9.ROOTS])
Widx = [ln9.ROOT_INDEX[tuple(int(x) for x in (ln9.W_MAT @ np.array(r)))] for r in ln9.ROOTS]
Fv = np.array([int(np.array(r) @ ln9.C8 @ ln9.B_A) for r in ln9.ROOTS])
RA = ln9.RA; RB = ln9.RB
kindA = lambda i: RA['labels'][i]['kind']
clsB = lambda i: RB['labels'][i]['cls']
seen = set(); rings = []
for i in range(240):
    if i in seen: continue
    o = [i]
    while Widx[o[-1]] != i: o.append(Widx[o[-1]])
    seen |= set(o); rings.append(o)
ring_info = []
for ri, o in enumerate(rings):
    L = len(o); g = [int(GAIN[i]) for i in o]; g30 = [g[t % L] for t in range(30)]
    ring_info.append(dict(ring=ri, L=L, g=g, f=int(Fv[o[0]]), A=sum(g30[1::2]), B=sum(g30[0::2]),
                          kindsA=dict(collections.Counter(kindA(i) for i in o)),
                          kindsB=dict(collections.Counter(clsB(i) for i in o))))
say("rings:", len(rings), "lengths", sorted(r['L'] for r in ring_info), "A!=B:", [r['ring'] for r in ring_info if r['A'] != r['B']])

S8, Rev, T1, X16 = LB.S8, LB.Rev, LB.T1, lib03.X16
Lq, Rq = LB.L, LB.R
def Uh(k, G): k = np.asarray(k, float); return Rev @ LB.blk(LB.A_(k, G), LB.B_(k, G)) @ S8
def Mm(m): return np.cos(m) * np.eye(16) - 1j * np.sin(m) * X16
def blkd(a, b):
    Z = np.zeros((8, 8), dtype=complex); return np.block([[a, Z], [Z, b]])
nm = lambda X: float(np.abs(X).max())

# ---------------- generic intertwiner search ----------------
def nullsp(pairs, conj=False, tol=1e-8):
    """all P with P X = Y P (conj: P conj(X) = Y P) for all pairs (X, Y)."""
    n = pairs[0][0].shape[0]; I = np.eye(n); rows = []
    for X, Y in pairs:
        Xc = np.conj(X) if conj else X
        rows.append(np.kron(Xc.T, I) - np.kron(I, Y))
    Mx = np.vstack(rows)
    if Mx.shape[0] > 4 * Mx.shape[1]:    # compress tall systems (same nullspace)
        Mx = np.linalg.qr(Mx, mode='r')
    u, sv, vh = np.linalg.svd(Mx, full_matrices=False)
    r = int(np.sum(sv > tol))
    ns = vh[r:].conj().T
    return ns, (sv[r - 1] if r else 0.0, sv[r] if r < len(sv) else 0.0)
def unitary_in(ns, n, rng):
    """does the intertwiner space contain an invertible (hence, by polar decomposition, a unitary) element?"""
    if ns.shape[1] == 0: return False, 0.0
    c = rng.normal(size=ns.shape[1]) + 1j * rng.normal(size=ns.shape[1])
    P = (ns @ c).reshape(n, n, order='F'); sv = np.linalg.svd(P, compute_uv=False)
    return bool(sv.min() > 1e-6 * sv.max()), float(sv.min() / sv.max())
def classify(fun, n, ks, rng, held=None):
    """fun(k) -> unitary X(k). Classes (anti, s, inv): P X(k)^(*) = X(s k)^(inv) P. ok only if an invertible solution exists
    AND it also satisfies the relation on held-out momenta (guards against under-sampling)."""
    out = {}
    held = held if held is not None else [rng.normal(size=3) * 0.7 for _ in range(3)]
    for anti, s, inv in itertools.product((0, 1), (1, -1), (0, 1)):
        pairs = []
        for k in ks:
            X = fun(k); Y = fun(s * k)
            if inv: Y = Y.conj().T
            pairs.append((X, Y))
        ns, _ = nullsp(pairs, conj=bool(anti))
        ok, cond = unitary_in(ns, n, rng)
        if ok:
            c = rng.normal(size=ns.shape[1]) + 1j * rng.normal(size=ns.shape[1])
            P = (ns @ c).reshape(n, n, order='F'); res = 0.0
            for k in held:
                X = fun(k); Y = fun(s * k)
                if inv: Y = Y.conj().T
                Xc = np.conj(X) if anti else X
                res = max(res, nm(P @ Xc - Y @ P) / nm(P))
            ok = res < 1e-8
        out[(anti, s, inv)] = (ns.shape[1], ok)
    return out
def lab(c):
    anti, s, inv = c
    return ("A" if anti else "U") + ("-q" if s == -1 else "+q") + ("-inv" if inv else "")

rng = np.random.default_rng(20261204)

# ================= 1. algebra =================
say("\n=== 1. ALGEBRA ===")
S8s = sp.Matrix(8, 8, lambda i, j: sp.Rational(1, 4) - (1 if i == j else 0))
Revs = sp.Matrix(8, 8, lambda i, j: 1 if (j - i) % 8 == 4 else 0)
say("exact: S8 Rev = Rev S8:", S8s * Revs == Revs * S8s, "; S8^2 = 1:", S8s * S8s == sp.eye(8), "; Rev^2 = 1:", Revs * Revs == sp.eye(8))
# rational exact hands at Pythagorean half-angle points
def sp_mat(M): return sp.Matrix(M.shape[0], M.shape[1], lambda i, j: sp.Rational(int(round(float(M[i, j]) * 4)), 4))
Lsp = [sp_mat(M) for M in Lq]; Rsp = [sp_mat(M) for M in Rq]
PYTH = [(sp.Rational(3, 5), sp.Rational(4, 5)), (sp.Rational(5, 13), sp.Rational(12, 13)), (sp.Rational(8, 17), sp.Rational(15, 17)),
        (sp.Rational(-7, 25), sp.Rational(24, 25)), (sp.Rational(20, 29), sp.Rational(21, 29)), (sp.Rational(12, 37), sp.Rational(-35, 37))]
def Fsp(a, cs, G): c, s = cs; return c * sp.eye(4) - s * G[a]
def Ash(cs, G): return Fsp(2, cs[2], G) * Fsp(1, cs[1], G) * Fsp(0, cs[0], G)
def Bsh(cs, G): return Fsp(0, cs[0], G) * Fsp(1, cs[1], G) * Fsp(2, cs[2], G)
def Ush(cs, G): return Revs * sp.diag(Ash(cs, G), Bsh(cs, G)) * S8s
neg = lambda cs: [(c, -s) for c, s in cs]
# Pi: from the numerical nullspace L(k) -> R(-k), rounded to halves, then verified exactly
ks = [rng.normal(size=3) for _ in range(6)]
ns, _ = nullsp([(Uh(k, Lq), Uh(-k, Rq)) for k in ks])
Pi = ns[:, 0].reshape(8, 8, order='F'); i0 = np.argmax(abs(Pi)); Pi = Pi * np.exp(-1j * np.angle(Pi.flat[i0])); Pi = Pi / np.linalg.norm(Pi) * np.sqrt(8)
assert abs(Pi.imag).max() < 1e-9; Pi = Pi.real
Pi_s = sp_mat(Pi * 2) / 2   # entries are multiples of 1/2
Pi_s = sp.Matrix(8, 8, lambda i, j: sp.Rational(int(round(Pi[i, j] * 2)), 2))
say("Pi (block diag(Q,Q), entries +-1/2):  Pi^T Pi = 1:", Pi_s.T * Pi_s == sp.eye(8), "; Pi^2 = -1:", Pi_s * Pi_s == -sp.eye(8), "; Pi S8 = S8 Pi:", Pi_s * S8s == S8s * Pi_s, "; Pi Rev = Rev Pi:", Pi_s * Revs == Revs * Pi_s)
T1s = sp_mat(T1)
say("exact: T1 = -Pi S8:", T1s == -Pi_s * S8s, "; T1 = -S8 Pi:", T1s == -S8s * Pi_s)
ok1 = ok2 = ok3 = ok4 = ok5 = True
for trip in itertools.islice(itertools.product(PYTH, repeat=3), 0, 60, 7):
    cs = list(trip)
    UL, UR = Ush(cs, Lsp), Ush(cs, Rsp); ULm, URm = Ush(neg(cs), Lsp), Ush(neg(cs), Rsp)
    ok1 &= (S8s * UL * S8s == (ULm).inv()) and (S8s * UR * S8s == (URm).inv())      # S8 U(k) S8 = U(-k)^-1
    ok2 &= (Pi_s * UL * Pi_s.inv() == URm)                                           # Pi U_L(k) Pi^-1 = U_R(-k)
    ok3 &= (S8s * UR * S8s == Pi_s * UL.inv() * Pi_s.inv())                         # R' = Pi U_L^-1 Pi^-1
    ok4 &= (S8s * UL * S8s == Revs * S8s * sp.diag(Ash(cs, Lsp), Bsh(cs, Lsp)))     # S8 (Rev blk S8) S8 = Rev S8 blk
    ok5 &= (Revs * sp.diag(Ash(cs, Lsp), Bsh(cs, Lsp)) * Revs == sp.diag(Bsh(cs, Lsp), Ash(cs, Lsp)))
say("exact at 9 rational points k (Pythagorean half-angles), both hands:")
say("  (i)   S8 U_h(k) S8 = U_h(-k)^-1 :", ok1)
say("  (ii)  Pi U_L(k) Pi^-1 = U_R(-k) :", ok2)
say("  (iii) S8 U_R(k) S8 = Pi U_L(k)^-1 Pi^-1 :", ok3)
say("  (iv)  S8 (Rev blk S8) S8 = Rev S8 blk (coin after the hop = coin before, run in the other order):", ok4)
RES['algebra'] = dict(i=bool(ok1), ii=bool(ok2), iii=bool(ok3), iv=bool(ok4))
# A(k)^-1 = B(-k): the reason for (i)
okAB = True
for trip in itertools.islice(itertools.product(PYTH, repeat=3), 0, 60, 7):
    cs = list(trip); okAB &= (Ash(cs, Lsp).inv() == Bsh(neg(cs), Lsp)) and (Ash(cs, Lsp).T == Bsh(neg(cs), Lsp))
say("  A(k)^-1 = A(k)^T = B(-k) (exact):", okAB)

# the mass term's own intertwiner T1 and the parity of the lagged step (exact, rational points, rational m)
T1_pm = [("+S8 Pi", T1s == S8s * Pi_s), ("-S8 Pi", T1s == -S8s * Pi_s), ("+Pi S8^T..", T1s == Pi_s * S8s), ("-Pi S8", T1s == -Pi_s * S8s)]
say("exact: T1 against S8*Pi:", T1_pm)
okT1 = okP = okPb = True
X16s = sp.zeros(16, 16); X16s[:8, 8:] = T1s.T; X16s[8:, :8] = T1s
Ecs = (sp.Rational(3, 5), sp.Rational(4, 5)); Mexact = Ecs[0] * sp.eye(16) - sp.I * Ecs[1] * X16s
EPi = sp.zeros(16, 16); EPi[:8, 8:] = Pi_s.T; EPi[8:, :8] = Pi_s
for trip in itertools.islice(itertools.product(PYTH, repeat=3), 0, 60, 7):
    cs = list(trip)
    UL, UR = Ush(cs, Lsp), Ush(cs, Rsp); ULm, URm = Ush(neg(cs), Lsp), Ush(neg(cs), Rsp)
    okT1 &= (T1s * UL * T1s.T == UR.inv())                                    # T1 U_L(k) T1^T = U_R(k)^-1
    Wl = Mexact * sp.diag(UL, S8s * UR * S8s); Wlm = Mexact * sp.diag(ULm, S8s * URm * S8s)
    Wb = Mexact * sp.diag(UL, UR); Wbm = Mexact * sp.diag(ULm, URm)
    okP &= (X16s * Wl * X16s == Wlm)                                          # lag: parity is X16 itself
    okPb &= (EPi * Wb * EPi.inv() == Wbm)                                     # base: parity is the swap with Pi
say("exact at 9 rational k, rational m (cos m = 3/5):  T1 U_L(k) T1^T = U_R(k)^-1 :", okT1)
say("  lag step:  X16 W_lag(k) X16 = W_lag(-k)  (parity = the mass swap X16 itself):", okP)
say("  base step: [[0,Pi^T],[Pi,0]] W_base(k) [[0,Pi^T],[Pi,0]]^-1 = W_base(-k):", okPb)
okXb = True
for trip in itertools.islice(itertools.product(PYTH, repeat=3), 0, 60, 7):
    cs = list(trip); UL, UR = Ush(cs, Lsp), Ush(cs, Rsp); ULm, URm = Ush(neg(cs), Lsp), Ush(neg(cs), Rsp)
    Wb = Mexact * sp.diag(UL, UR); Wbm = Mexact * sp.diag(ULm, URm)
    okXb &= (X16s * Wb * X16s == Wbm)
say("  base step: X16 W_base(k) X16 = W_base(-k):", okXb, "(false = with hands alike the mass swap is not a parity operator)")
RES['algebra'].update(T1_L_is_R_inverse=bool(okT1), lag_parity_is_X16=bool(okP), base_parity_is_swapPi=bool(okPb), base_parity_is_X16=bool(okXb))

# 1b. relation of the two modified rules on each ring
def vdiag(rule, g_ring, t, q, s=1):
    L = len(g_ring); gt = g_ring[t % L]; gs = g_ring[(t + s) % L]
    if rule == 'base':   return blkd(Uh(gt * q, Lq), Uh(gt * q, Rq))
    if rule == 'conj':   return blkd(Uh(gt * q, Lq), S8 @ Uh(gt * q, Rq) @ S8)
    if rule == 'inv':    return blkd(Uh(gt * q, Lq), Pi @ np.linalg.inv(Uh(gt * q, Lq)) @ Pi.T)
    if rule == 'shift':  return blkd(Uh(gt * q, Lq), Uh(gs * q, Rq))
    if rule == 'connshift': return blkd(Uh(gt * q, Lq), S8 @ Uh(gs * q, Rq) @ S8)
def day(rule, g_ring, q, m, s=1):
    P = np.eye(16, dtype=complex); M = Mm(m)
    for t in range(len(g_ring)):
        P = M @ vdiag(rule, g_ring, t, q, s) @ P
    return P
def setdist(z1, z2):
    used = set(); mx = 0.0
    for x in z1:
        d = [abs(x - y) if i not in used else 9 for i, y in enumerate(z2)]; i = int(np.argmin(d)); used.add(i); mx = max(mx, d[i])
    return mx
spec = lambda P: np.linalg.eigvals(P)

m0 = 0.05
qs = [rng.normal(size=3) * 0.4 for _ in range(4)]
say("\n1b. 'inv' rule (R' = Pi U_L^-1 Pi^T) equals 'conj' rule tick by tick (max entry diff over random k):",
    max(nm(vdiag('inv', [3], 0, q)[8:, 8:] - vdiag('conj', [3], 0, q)[8:, 8:]) for q in qs))
rows1 = []
say("ring  L   spec-dist day(conj) vs day(shift1) | vs shift3 | vs shift5 | vs shift15 | vs connshift1 | intertwiner dim conj->shift1, conj->shift15 (min singular val ratio ok)")
for r in ring_info:
    g = r['g']; dd = {}
    for nm_, args in [('s1', ('shift', 1)), ('s3', ('shift', 3)), ('s5', ('shift', 5)), ('s15', ('shift', 15)), ('cs1', ('connshift', 1)), ('base', ('base', 1))]:
        dd[nm_] = max(setdist(spec(day('conj', g, q, m0)), spec(day(args[0], g, q, m0, args[1]))) for q in qs)
    ints = {}
    for nm_, args in [('s1', ('shift', 1)), ('s15', ('shift', 15))]:
        pr = [(day('conj', g, q, m0), day(args[0], g, q, m0, args[1])) for q in qs]
        nsp, _ = nullsp(pr); ints[nm_] = (nsp.shape[1], unitary_in(nsp, 16, rng)[0])
    r['dist_vs_conj'] = dd; r['intertw'] = {k: [int(v[0]), bool(v[1])] for k, v in ints.items()}
    say(f"{r['ring']:3d} {r['L']:3d}  s1 {dd['s1']:.2e} s3 {dd['s3']:.2e} s5 {dd['s5']:.2e} s15 {dd['s15']:.2e} cs1 {dd['cs1']:.2e} base {dd['base']:.2e} | dims s1 {ints['s1']} s15 {ints['s15']}")

# ================= 2. which symmetry relates U_L and U_R' =================
say("\n=== 2. SYMMETRY BETWEEN THE HANDS (8x8, one tick, all k; nullspace over 8 random k; 'dim, unitary-ok') ===")
ks8 = [rng.normal(size=3) for _ in range(20)]
def cross(f1, f2, n, ks):
    out = {}
    for anti, s, inv in itertools.product((0, 1), (1, -1), (0, 1)):
        pairs = []
        for k in ks:
            X = f1(k); Y = f2(s * k)
            if inv: Y = Y.conj().T
            pairs.append((X, Y))
        ns, _ = nullsp(pairs, conj=bool(anti)); out[(anti, s, inv)] = (ns.shape[1], unitary_in(ns, n, rng)[0])
    return out
UL_ = lambda k: Uh(k, Lq).astype(complex)
UR_ = lambda k: Uh(k, Rq).astype(complex)
URp_ = lambda k: (S8 @ Uh(k, Rq) @ S8).astype(complex)
tab2 = {}
for name, (f1, f2) in {"L->L": (UL_, UL_), "L->R": (UL_, UR_), "L->R'(lag)": (UL_, URp_), "R->R'": (UR_, URp_)}.items():
    c = cross(f1, f2, 8, ks8); tab2[name] = {lab(k): v for k, v in c.items()}
    say(f"  {name:11s}: holds for: " + ", ".join(lab(k) for k, v in c.items() if v[1]) + "   (dims: " + ", ".join(f"{lab(k)}:{v[0]}" for k, v in c.items() if v[0]) + ")")
RES['hands_classes'] = tab2

# ================= 4. parity, C, T on the full step (per tick) =================
say("\n=== 4. SYMMETRIES OF THE FULL ONE-TICK STEP W(k) = M(m) diag(U_L(k), U_hat_R(k)), m = 0.3 (16x16; classes (anti, s, inv): Pi W(k)^(*) = W(s k)^(inv) Pi) ===")
ks16 = [rng.normal(size=3) for _ in range(30)]
steps = {"base (hands alike)": lambda k: Mm(0.3) @ blkd(Uh(k, Lq), Uh(k, Rq)),
         "lag (S8-conj)": lambda k: Mm(0.3) @ blkd(Uh(k, Lq), S8 @ Uh(k, Rq) @ S8),
         "no mass, base": lambda k: blkd(Uh(k, Lq), Uh(k, Rq)),
         "no mass, lag": lambda k: blkd(Uh(k, Lq), S8 @ Uh(k, Rq) @ S8)}
tab4 = {}
for name, f in steps.items():
    c = classify(f, 16, ks16, rng); tab4[name] = {lab(k): list(v) for k, v in c.items()}
    say(f"  {name:20s}: unitary-realised classes: " + (", ".join(lab(k) for k, v in c.items() if v[1]) or "none"))
RES['step_classes'] = tab4
say("  legend: U/A unitary or antiunitary (A = complex conjugation included); +q/-q momentum kept/reversed; -inv step inverted.")
say("  P = U-q ; T = A-q-inv ; C = A-q (C H(k) C^-1 = -H(-k)) ; CP = A+q ; PT = A-q-inv x U-q = A+q-inv ; CPT = U-q-inv.")

# day-level classes per ring (rules with a ring-dependent shift)
say("\nDay operator, per ring, classes (checked on 4 momenta) for rules conj and shift1; 'none' = no unitary intertwiner:")
for r in ring_info:
    g = r['g']; res = {}
    for rule, s in [('conj', 1), ('shift', 1)]:
        qd = [rng.normal(size=3) * 0.5 for _ in range(14)]
        fun = lambda k, rule=rule, s=s: day(rule, g, k, 0.3, s)
        c = classify(fun, 16, qd, rng)
        res[rule + (str(s) if rule == 'shift' else '')] = [lab(k) for k, v in c.items() if v[1]]
    r['day_classes'] = res
    say(f"  ring {r['ring']:2d} L={r['L']:2d}: conj: {res['conj'] or 'none'} | shift1: {res['shift1'] or 'none'}")

# ================= 3. one rule on all 23 rings (S8-conjugate) =================
say("\n=== 3. ONE RULE ON ALL 23 RINGS (R hand S8-conjugated; m = 0.01) ===")
def branches(g_ring, rule, m, s=1, lam1=1e-4):
    L = len(g_ring)
    P0 = day(rule, g_ring, np.zeros(3), m, s); ev0 = np.linalg.eigvals(P0)
    centers = []
    for z in ev0:
        if not any(abs(z - c) < 1e-8 for c in centers): centers.append(z)
    out = {}
    for dn, dvec in [("x", np.array([1.0, 0, 0])), ("xyz", np.ones(3) / np.sqrt(3))]:
        P1 = day(rule, g_ring, lam1 * dvec, m, s); P2 = day(rule, g_ring, 2 * lam1 * dvec, m, s)
        slopes = []; curvs = []
        for c0 in centers:
            n_c = sum(1 for z in ev0 if abs(z - c0) < 1e-8)
            def nph(Pm):
                ev = np.linalg.eigvals(Pm); idxs = np.argsort(np.abs(ev - c0))[:n_c]; return np.sort(np.angle(ev[idxs] / c0))
            ph1, ph2 = nph(P1), nph(P2)
            slopes += ((4 * ph1 - ph2) / (2 * lam1 * L)).tolist(); curvs += ((ph2 - 2 * ph1) / (lam1 ** 2 * L)).tolist()
        out[dn] = dict(max_slope=max(abs(x) for x in slopes),
                       c_light=sorted(set(round(math.sqrt(abs(cv) * m) / 0.5, 3) for cv in curvs)),
                       n_centres=len(centers))
    return out, ev0
for r in ring_info:
    br, ev0 = branches(r['g'], 'conj', 0.01)
    L = r['L']
    # rest frequency per tick: eigenvalues of P0 are u^L exp(-i x m L)
    pred = sorted([complex(u ** L * np.exp(-1j * x * 0.01 * L)) for u in (1, -1) for x in (1, -1) for _ in range(4)], key=lambda z: (round(z.real, 6), round(z.imag, 6)))
    got = sorted(list(ev0), key=lambda z: (round(z.real, 6), round(z.imag, 6)))
    r['rest_ok'] = all(min(abs(z - w) for w in pred) < 1e-9 for z in got)
    r['branches'] = br
    say(f"  ring {r['ring']:2d} L={L:2d} f={r['f']:3d} (A,B)=({r['A']:4d},{r['B']:4d}) rest u^L e^(-ixmL): {r['rest_ok']} | max slope x {br['x']['max_slope']:.2e} xyz {br['xyz']['max_slope']:.2e} | c/c_light x {br['x']['c_light']} xyz {br['xyz']['c_light']}")

# ---- 3b. leading (1/m) speeds by Richardson in m, three directions: isotropy at the leading order ----
def cvals(g, rule, m, dvec, s=1, lam1=1e-4):
    L = len(g)
    ev0 = np.linalg.eigvals(day(rule, g, np.zeros(3), m, s)); centres = []
    for z in ev0:
        if not any(abs(z - c) < 1e-8 for c in centres): centres.append(z)
    P1 = day(rule, g, lam1 * dvec, m, s); P2 = day(rule, g, 2 * lam1 * dvec, m, s); out = []
    for c0 in centres:
        n_c = sum(1 for z in ev0 if abs(z - c0) < 1e-8)
        def nph(Pm):
            ev = np.linalg.eigvals(Pm); idx = np.argsort(np.abs(ev - c0))[:n_c]; return np.sort(np.angle(ev[idx] / c0))
        ph1, ph2 = nph(P1), nph(P2)
        out += [abs((b - 2 * a) / (lam1 ** 2 * L)) * m for a, b in zip(ph1, ph2)]   # c_tick^2 (leading), plus O(m) pieces
    return sorted(out)
DIRS = {"x": np.array([1.0, 0, 0]), "xyz": np.ones(3) / np.sqrt(3), "gen": np.array([1.0, 2, 3]) / np.sqrt(14)}
def lead_speeds(g, rule, s=1):
    res = {}
    for dn, dv in DIRS.items():
        a = np.array(cvals(g, rule, 0.002, dv, s)); b = np.array(cvals(g, rule, 0.004, dv, s))
        lead = 2 * a - b
        res[dn] = dict(c_light_lead=[round(math.sqrt(max(v, 0)) / 0.5, 3) for v in lead],
                       sub_over_m=[round(float((b[i] - a[i]) / 0.002), 3) for i in range(len(a))])
    return res
def compress(lst):
    out = collections.Counter(lst); return dict(sorted(out.items()))
say("\n3b. LEADING (1/m) speeds c/c_light (Richardson m = 0.002, 0.004), conj rule, per direction (multiplicities), vs the note's |A-B|/30 (x2) and |f|/30 (x6) of light:")
for r in ring_info:
    ls = lead_speeds(r['g'], 'conj'); r['lead'] = {k: compress(v['c_light_lead']) for k, v in ls.items()}
    r['sub_over_m_x'] = ls['x']['sub_over_m']
    pred = {round(abs(r['A'] - r['B']) / 30, 3): 2, round(abs(r['f']) / 30, 3): 6}
    iso = r['lead']['x'] == r['lead']['xyz'] == r['lead']['gen']
    r['lead_iso'] = bool(iso)
    say(f"  ring {r['ring']:2d} L={r['L']:2d} |A-B|/30={abs(r['A']-r['B'])/30:.3f} |f|/30={abs(r['f'])/30:.3f} | lead x {r['lead']['x']} | isotropic x=xyz=gen: {iso}" + ("" if iso else f" | xyz {r['lead']['xyz']} gen {r['lead']['gen']}"))

# ---- 3c. exact leading-order charpolys for all 23 rings (code of the night-12 note, generalised) ----
S8_sp = sp.Matrix(8, 8, lambda i, j: sp.Rational(round(float(S8[i, j]) * 4), 4)); Rev_sp = sp_mat(Rev); T1_sp = sp_mat(T1)
X16_sp = sp.zeros(16, 16); X16_sp[:8, 8:] = T1_sp.T; X16_sp[8:, :8] = T1_sp
L_sp = Lsp; R_sp = Rsp
U0_8_sp = Rev_sp * S8_sp; U0_16_sp = sp.diag(U0_8_sp, U0_8_sp)
AnotB_rings = [dict(ring=r['ring']) for r in ring_info]
src = open(ROOT + "/sims/batch12/MassShellOnAnotBRings/run.py").read()
seg = src[src.index("U0_diag_sp = sp.zeros(16, 16)"):src.index('say("\\nSymbolic check R_S8_conj')]
seg = seg.replace("for x_sign in (1, -1):\n                idxs = [i for i, (u, x) in enumerate(sector_labels) if x == x_sign]\n                other = [i for i, (u, x) in enumerate(sector_labels) if x != x_sign]",
 "for (u_sign, x_sign) in ([(None, 1), (None, -1)] if L % 2 == 0 else [(1, 1), (1, -1), (-1, 1), (-1, -1)]):\n                idxs = [i for i, (u, x) in enumerate(sector_labels) if x == x_sign and (u_sign is None or u == u_sign)]\n                other = [i for i, (u, x) in enumerate(sector_labels) if x != x_sign and (u_sign is None or u == u_sign)]")
assert "u_sign" in seg
seg = seg.replace("zmat(8, 8)", "zmat(len(idxs), len(idxs))").replace("for i in range(8) for j in range(8)", "for i in range(len(idxs)) for j in range(len(idxs))").replace("sp.Matrix(8, 8, lambda", "sp.Matrix(len(idxs), len(idxs), lambda")
exec(seg)     # defines sym_analysis(vname, right_S8, right_sign, right_shift) on the globals above
import time; t0 = time.time()
sym_conj = sym_analysis("conj", right_S8=True, right_sign=1, right_shift=0)
say(f"\n3c. EXACT leading-order charpoly of H2/(L|d|^2) per sector (sympy, rational arithmetic), conj rule, all 23 rings ({time.time()-t0:.0f} s):")
def speeds_from_cp(cps):
    w = sp.Symbol('w'); out = collections.Counter()
    for cs in cps:
        expr = sp.sympify(cs, locals={'w': w}); poly = sp.Poly(sp.expand(expr), w)
        for rt, mult in sp.roots(poly).items():
            out[str(sp.sqrt(abs(rt)))] += mult
    return dict(out)
for r in ring_info:
    sr = sym_conj[r['ring']]
    h1 = all(sec['h1_zero'] for dn in sr for sec in sr[dn])
    spx = speeds_from_cp([s_['cp_neg1'] for s_ in sr['x']]); spxyz = speeds_from_cp([s_['cp_neg1'] for s_ in sr['xyz']])
    r['exact'] = dict(h1_zero=bool(h1), speeds_x=spx, speeds_xyz=spxyz, iso=(spx == spxyz))
    say(f"  ring {r['ring']:2d} L={r['L']:2d} f={r['f']:3d} (A,B)=({r['A']},{r['B']}) h1_zero {h1} | c_tick (x, both x-signs together) {spx} | same on xyz: {spx == spxyz}")
    r['exact_pred'] = dict(AmB_over_60=str(sp.Rational(abs(r['A'] - r['B']), 60)), f_over_60=str(sp.Rational(abs(r['f']), 60)))

# ---- 3d. anisotropy beyond the leading term: x against body diagonal at equal |q| ----
say("\n3d. Anisotropy at equal |q| (conj rule): delta = max matched |z_x - z_xyz| / L. Table: delta(m, lam); p_lam from lam 0.05 -> 0.10 at m = 0.0125; p_m from m 0.05 -> 0.0125 at lam = 0.05")
for r in ring_info:
    g = r['g']; L = r['L']
    dl = lambda m, lam: setdist(spec(day('conj', g, lam * DIRS['x'], m)), spec(day('conj', g, lam * DIRS['xyz'], m))) / L
    d_a, d_b, d_c, d_d = dl(0.05, 0.05), dl(0.0125, 0.05), dl(0.0125, 0.10), dl(0.0125, 0.025)
    p_lam = math.log(d_c / d_b) / math.log(2) if d_b > 1e-14 else float('nan')
    p_m = math.log(d_a / d_b) / math.log(4) if d_b > 1e-14 else float('nan')
    r['aniso'] = dict(delta_m05_l05=d_a, delta_m0125_l05=d_b, delta_m0125_l10=d_c, p_lam=p_lam, p_m=p_m)
    say(f"  ring {r['ring']:2d} L={L:2d}: delta(0.05,0.05) {d_a:.2e}  delta(0.0125,0.05) {d_b:.2e}  delta(0.0125,0.10) {d_c:.2e}  p_lam {p_lam:.2f}  p_m {p_m:.2f}")
# leading anisotropy at much smaller m (is the xyz/x difference of the leading speeds real?)
say("\n3e. Leading speeds at smaller m (Richardson m = 0.0005, 0.001): is the x / xyz difference of the 1/m term real? (rings 0, 6, 12, 20)")
def lead_speeds2(g, rule, m1, m2, s=1):
    res = {}
    for dn, dv in DIRS.items():
        a = np.array(cvals(g, rule, m1, dv, s)); b = np.array(cvals(g, rule, m2, dv, s))
        lead = (m2 * a - m1 * b) / (m2 - m1)
        res[dn] = compress([round(math.sqrt(max(v, 0)) / 0.5, 4) for v in lead])
    return res
for ri in (0, 6, 12, 20):
    r = ring_info[ri]; ls = lead_speeds2(r['g'], 'conj', 0.0005, 0.001); r['lead_small_m'] = ls
    say(f"  ring {ri:2d}: x {ls['x']} | xyz {ls['xyz']} | gen {ls['gen']}")
# base (hands alike, no lag): leading speeds on every ring
say("\n3f. WITHOUT the lag (hands alike), leading speeds c/c_light (x), Richardson m = 0.002, 0.004:")
for r in ring_info:
    ls = lead_speeds(r['g'], 'base'); r['base_lead'] = {k: compress(v['c_light_lead']) for k, v in ls.items()}
    same = r['base_lead']['x'] == r['lead']['x']
    say(f"  ring {r['ring']:2d} L={r['L']:2d} (A,B)=({r['A']},{r['B']}): base {r['base_lead']['x']} | conj {r['lead']['x']} | same: {same}")

# ---- 3g. how far apart are the conj and shift1 rules at small q? ----
say("\n3g. Set distance between day spectra of conj and shift1 rules along x, m = 0.05, lam = 0.02, 0.04 (per tick, /L) and exponent in lam:")
for ri in (2, 6, 13, 22, 0, 8):
    r = ring_info[ri]; g = r['g']; L = r['L']; ds = []
    for lam in (0.02, 0.04):
        q = lam * DIRS['x']; ds.append(setdist(spec(day('conj', g, q, 0.05)), spec(day('shift', g, q, 0.05, 1))) / L)
    p_ = math.log(ds[1] / ds[0]) / math.log(2) if ds[0] > 1e-15 else float('nan')
    r['dist_conj_shift_small'] = dict(d=ds, p=p_)
    say(f"  ring {ri:2d} L={L:2d}: {ds[0]:.2e}, {ds[1]:.2e}, exponent {p_:.2f}")
# quartic part of the x / xyz anisotropy: fit delta/lam^2 = a + b lam^2 at m = 0.0125
say("\n3h. delta(lam)/lam^2 = a + b lam^2 + c lam^4 (lam = 0.03, 0.06, 0.09, 0.12; m = 0.0125; conj rule): a = O(m^0) second-order anisotropy, b = quartic anisotropy")
for r in ring_info:
    g = r['g']; L = r['L']; lams = np.array([0.03, 0.06, 0.09, 0.12])
    dl = np.array([setdist(spec(day('conj', g, l * DIRS['x'], 0.0125)), spec(day('conj', g, l * DIRS['xyz'], 0.0125))) / L for l in lams])
    Amat = np.vstack([np.ones(4), lams ** 2, lams ** 4]).T; coef = np.linalg.lstsq(Amat, dl / lams ** 2, rcond=None)[0]
    r['aniso_fit'] = [float(c) for c in coef]
    say(f"  ring {r['ring']:2d} L={L:2d}: a = {coef[0]:.3e}  b = {coef[1]:.3e}  c = {coef[2]:.2e}   (a/(c_lead^2/m) = {coef[0]/(max(1e-12,(max([float(k) for k in r['lead']['x']] + [0]) * 0.5) ** 2) / 0.0125):.3f})")

# ================= 5. the lag from the tower =================
say("\n=== 5. IS THE LAG IN THE TOWER? ===")
zs = sp.symbols('z0:4', positive=True); zfull = list(zs) + [1 / z for z in zs]
Dz = sp.diag(*zfull); Dinv = sp.diag(*[1 / z for z in zfull])
RevZ = Rev_sp
a1 = sp.simplify(RevZ * Dz * RevZ - Dinv) == sp.zeros(8, 8)
a2 = sp.simplify(RevZ * (Dz * S8_sp) * RevZ - Dinv * S8_sp) == sp.zeros(8, 8)
a3 = sp.simplify(RevZ * (Dz * S8_sp).inv() * RevZ - S8_sp * Dz) == sp.zeros(8, 8)
a4 = sp.simplify(S8_sp * (Dz * S8_sp) * S8_sp - S8_sp * Dz) == sp.zeros(8, 8)
a5 = sp.simplify((Dinv * S8_sp).inv() - S8_sp * Dz) == sp.zeros(8, 8)
say("exact (eight wires, hop D = diag(z_j), fold theta_(j+4) = -theta_j i.e. z_(j+4) = 1/z_j, coin S_8):")
say("  Rev D Rev = D^-1:", a1, "| Rev (D S8) Rev = D^-1 S8 (the fold sends coin-before-hop to coin-before-hop at -q):", a2)
say("  Rev (D S8)^-1 Rev = S8 D (the fold sends the INVERSE of coin-before-hop to coin-after-hop):", a3)
say("  S8 (D S8) S8 = S8 D (S8-conjugation sends coin-before to coin-after):", a4, "| (D^-1 S8)^-1 = S8 D:", a5)
RES['eight_wire_algebra'] = dict(RevDRev=bool(a1), fold_keeps_order=bool(a2), fold_of_inverse_is_lag=bool(a3), S8conj_is_lag=bool(a4))
# the lattice meaning of the conjugating maps: S8 = -(reflection in N_8) is rational, not integral; Rev is a permutation of links
say("  S8 has entries 1/4 (rational isometry of the link lattice, run 1848, not an automorphism); Rev is a permutation of the eight links (an automorphism).")

# gains of the inverse turn and the half-day
Winv = np.rint(np.linalg.inv(ln9.W_MAT)).astype(np.int64)
ip = lambda u, v: int(np.array(u) @ ln9.C8 @ np.array(v))
chk = all(int(GAIN[i]) == ip(ln9.W_MAT @ np.array(ln9.ROOTS[i]), ln9.THETA8) or int(GAIN[i]) == -ip(ln9.W_MAT @ np.array(ln9.ROOTS[i]), ln9.THETA8) for i in range(240))
sgn = 1 if all(int(GAIN[i]) == ip(ln9.W_MAT @ np.array(ln9.ROOTS[i]), ln9.THETA8) for i in range(240)) else -1
say(f"gain g(alpha) = {'+' if sgn == 1 else '-'}<W alpha, theta> on all 240 roots: {chk}")
W15 = np.linalg.matrix_power(ln9.W_MAT.astype(np.int64), 15)
sg = ln9.refl8_root(ln9.GAMMA0)
W30 = np.linalg.matrix_power(ln9.W_MAT.astype(np.int64), 30)
say("W^30 = 1:", bool((W30 == np.eye(8, dtype=np.int64)).all()), "| W^15 trace:", int(np.trace(W15)), "(a reflection in 8 dims has trace 6) | W^15 squared = 1:", bool(((W15 @ W15) == np.eye(8, dtype=np.int64)).all()))
# W^15 = reflection in which root? the -1 eigenvector, found among the 240 roots
gam = [i for i, rt in enumerate(ln9.ROOTS) if all(((W15 @ np.array(rt)) == -np.array(rt)))]
say("W^15 = s_gamma with gamma the root(s) it negates:", [ln9.ROOTS[i] for i in gam], "(gamma = Omega4 - Omega5 guess was wrong)" if not (W15 == ln9.refl8_root(ln9.GAMMA0)).all() else "(= Omega4 - Omega5)")
if gam:
    sgam = ln9.refl8_root(ln9.ROOTS[gam[0]]); say("  W^15 == refl8_root(gamma):", bool((W15 == sgam).all()))
    nfix = sum(1 for o in rings if len(o) % 2 == 1)
    say(f"  W^15 acts on a ring of length L as the shift by 15 mod L: odd shift (exchanges A and B) exactly on the rings of even L; the {nfix} odd-L rings are fixed pointwise.")
inv_rel = []
for r in ring_info:
    o = rings[r['ring']]; L = r['L']; g = r['g']
    # inverse turn: traverse the ring backwards, gain sgn <W^-1 beta, theta>
    ginv = [sgn * ip(Winv @ np.array(ln9.ROOTS[o[(-t) % L]]), ln9.THETA8) for t in range(L)]
    sol = [(tau, sg_) for tau in range(L) for sg_ in (1, -1) if ginv == [sg_ * g[(-t + tau) % L] for t in range(L)]]
    sol_fw = [(tau, sg_) for tau in range(L) for sg_ in (1, -1) if ginv == [sg_ * g[(t + tau) % L] for t in range(L)]]
    r['inv_turn'] = dict(reversal=sol, forward=sol_fw)
    inv_rel.append((r['ring'], L, sol, sol_fw))
say("inverse-turn gains g^inv_t = <W^-1 beta_t, theta> along the ring traversed backwards, against g_(tau - t) (reversal, offset tau, sign) and g_(t + tau):")
allm2 = all(any(tau == (-2) % L and s_ == 1 for tau, s_ in sol) for (_, L, sol, _) in inv_rel)
say("  g^inv_t = g_(-t-2) on all 23 rings:", allm2)
bad = [(a, b, c, d) for (a, b, c, d) in inv_rel if not any(tau == (-2) % b and s_ == 1 for tau, s_ in c)]
if bad: say("  exceptions:", bad)
RES['inverse_turn_is_reversal_minus2'] = bool(allm2)

# operator-level (q-independent unitary Pi) relation between the day operator of the ring and that of its inverse turn / pure time reversal
say("\nOperator level: classes (anti, s, inv) with a q-independent unitary Pi: Pi P[g_alt](k)^(*) = P[g](s k)^(inv) Pi (m = 0.3). g_alt = inverse-turn gains g_(-t-2), or the pure time-reversed sequence g_(-t-1):")
def cross16(f1, f2, ks_, rng_):
    out = []
    for anti, s_, inv in itertools.product((0, 1), (1, -1), (0, 1)):
        pairs = []
        for k in ks_:
            X = f1(k); Y = f2(s_ * k)
            if inv: Y = Y.conj().T
            pairs.append((X, Y))
        ns, _ = nullsp(pairs, conj=bool(anti))
        if ns.shape[1] and unitary_in(ns, 16, rng_)[0]: out.append(lab((anti, s_, inv)))
    return out
for ri in (0, 2, 6, 13, 22):
    r = ring_info[ri]; g = r['g']; L = r['L']; res = {}
    gi = [g[(-t - 2) % L] for t in range(L)]; gr = [g[(-t - 1) % L] for t in range(L)]
    qd = [rng.normal(size=3) * 0.5 for _ in range(10)]
    for rule, sh in [('conj', 1), ('shift', 1)]:
        for nmg, ga in [('inverse-turn', gi), ('pure reversal', gr)]:
            res[f"{rule}{sh if rule=='shift' else ''}/{nmg}"] = cross16(lambda k, ga=ga, rule=rule, sh=sh: day(rule, ga, k, 0.3, sh), lambda k, rule=rule, sh=sh, g=g: day(rule, g, k, 0.3, sh), qd, rng)
    r['inv_ops'] = res
    say(f"  ring {ri} L={L}: " + " | ".join(f"{k}: {v if v else 'none'}" for k, v in res.items()))

# lag rules on W^-1: does reversing the turn map the lag rule to itself (day spectra)?
say("\nDoes inversion of the turn (reversed gains, offset -2) map the day operator of the rule to the day operator (or its inverse / conjugate), at +-q? min set-distance over {+q,-q} x {z, z*}; m = 0.3:")
for r in ring_info:
    g = r['g']; L = r['L']; gi = [g[(-t - 2) % L] for t in range(L)]; res = {}
    for rule, s in [('base', 1), ('conj', 1), ('shift', 1), ('shift', 15)]:
        best = 9
        for q in qs[:2]:
            sa = spec(day(rule, gi, q, 0.3, s))
            for qq in (q, -q):
                sb = spec(day(rule, g, qq, 0.3, s))
                for tr in (lambda z: z, np.conj):
                    best = min(best, setdist(sa, tr(sb)))
        res[rule + (str(s) if rule == 'shift' else '')] = best
    r['inv_turn_map'] = res
    say(f"  ring {r['ring']:2d} L={L:2d}: " + "  ".join(f"{k} {v:.1e}" for k, v in res.items()))

# the shift rules: do they shell, with which leading speeds (A != B rings and the rest)?
say("\nLeading speeds c/c_light (x) for the shift rules (R uses g_(t+s)), s = 1, 15, against the conj rule:")
for r in ring_info:
    out = {}
    for s in (1, 15):
        ls = lead_speeds(r['g'], 'shift', s); out[f's{s}'] = dict(x=compress(ls['x']['c_light_lead']), xyz=compress(ls['xyz']['c_light_lead']))
    r['shift_lead'] = out
    say(f"  ring {r['ring']:2d} L={r['L']:2d} (A,B)=({r['A']},{r['B']}): conj {r['lead']['x']} | s1 {out['s1']['x']} (xyz {out['s1']['xyz']}) | s15 {out['s15']['x']} (xyz {out['s15']['xyz']})")

RES['rings'] = ring_info
with open(os.path.join(HERE, "results.json"), "w") as f:
    json.dump(RES, f, indent=1, default=lambda o: o.item() if hasattr(o, 'item') else str(o))
with open(os.path.join(HERE, "out.txt"), "w") as f:
    f.write("\n".join(lines) + "\n")
say("DONE run 1859.")
