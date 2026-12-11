#!/usr/bin/env python3
"""Run 1874: square of a linear reading (Koide's form), eigenspace parts of a root, the unbroken charge. Exact.
Writes only inside sims/run1874. Imports libraries read-only (no bytecode). No Lean, no git, no registry.
usage: run.py [A] [B] [C] [pdg] [scan]   (default: A B C)"""
import sys, json, itertools, collections, time, random, math
sys.dont_write_bytecode = True
sys.path.insert(0, '<local-path>'); sys.path.insert(0, '<local-path>')
import numpy as np, sympy as sp
from fractions import Fraction as Fr
from pathlib import Path
import lib_batch9 as ln9
D = Path(__file__).resolve().parent
OUT = []; RES = {}
def say(*a):
    s = " ".join(str(x) for x in a); print(s, flush=True); OUT.append(s)
T0 = time.time()
C8 = np.array(ln9.C8, dtype=np.int64); I8 = np.eye(8, dtype=np.int64)
ROOTS = [tuple(int(x) for x in r) for r in ln9.ROOTS]; N = 240
R = np.array(ROOTS, dtype=np.int64)
IDX = {r: i for i, r in enumerate(ROOTS)}
def add(u, v): return tuple(a + b for a, b in zip(u, v))
def neg(u): return tuple(-a for a in u)
def sub(u, v): return tuple(a - b for a, b in zip(u, v))
def ip(u, v): return sum(Fr(u[i]) * int(C8[i, j]) * Fr(v[j]) for i in range(8) for j in range(8) if C8[i, j])
def refl(r): r = np.asarray(r, dtype=np.int64); return I8 - np.outer(r, C8 @ r)
def mpow(M, k):
    o = I8.copy()
    for _ in range(k): o = M @ o
    return o
def rootvec(M, a): return tuple(int(x) for x in (M @ np.array(a, dtype=np.int64)))

# ------------------------------------------------ the turns (as runs 1865/1866)
S = {k: refl(I8[k - 1]) for k in range(1, 9)}
TH = {8: np.array([2, 3, 4, 6, 5, 4, 3, 2]), 7: np.array([2, 2, 3, 4, 3, 2, 1, 0]), 6: np.array([1, 2, 2, 3, 2, 1, 0, 0])}
STH = {n: refl(TH[n]) for n in TH}
def word(ws, sth):
    M = I8.copy()
    for k in ws: M = (sth if k == 0 else S[k]) @ M
    return M
OUTW = {n: [4, 2, 3, 5, 1] + list(range(6, n + 1)) + [0] for n in (6, 7, 8)}
HUBL = {n: [2, 3, 5, 1] + list(range(6, n + 1)) for n in (6, 7, 8)}
TURN = {}
for n in (6, 7, 8):
    TURN["W%d" % n] = word(OUTW[n], STH[n]); TURN["H%d" % n] = word(HUBL[n], STH[n])
W = ln9.W_MAT.astype(np.int64); H = ln9.H0_MAT.astype(np.int64)
assert (TURN["W8"] == W).all() and (TURN["H8"] == H).all()
W7, W6 = TURN["W7"], TURN["W6"]
W74 = mpow(W7, 4)
Fm = S[7] @ S[8]          # s_7 s_8 (s_8 first); s_8 s_7 is its inverse
def order(M):
    P = M.copy(); k = 1
    while not (P == I8).all(): P = M @ P; k += 1
    return k

# ------------------------------------------------ exact linear algebra helpers (from run 1873)
def rref(rows):
    M = [list(map(Fr, r)) for r in rows]; out = []; piv = []
    for r in M:
        for (p, o) in zip(piv, out):
            if r[p] != 0:
                c = r[p]; r = [a - c * b for a, b in zip(r, o)]
        nz = next((i for i, x in enumerate(r) if x != 0), None)
        if nz is None: continue
        c = r[nz]; r = [x / c for x in r]
        for k, o in enumerate(out):
            if o[nz] != 0:
                c2 = o[nz]; out[k] = [a - c2 * b for a, b in zip(o, r)]
        out.append(r); piv.append(nz)
    order_ = sorted(range(len(out)), key=lambda k: piv[k])
    return tuple(tuple(out[k]) for k in order_)
def inspan(rows, v):
    v = [Fr(x) for x in v]
    for r in rows:
        p = next(i for i, x in enumerate(r) if x != 0)
        if v[p] != 0:
            c = v[p]; v = [a - c * b for a, b in zip(v, r)]
    return all(x == 0 for x in v)
def spm(rows): return sp.Matrix([[sp.Rational(x.numerator, x.denominator) for x in r] for r in rows])
def nullspace(rows, n=8):
    if not rows: return [tuple(Fr(int(i == j)) for j in range(n)) for i in range(n)]
    M = spm(rows)
    return [tuple(Fr(int(x.p), int(x.q)) for x in v) for v in M.nullspace()]
def maximal_families(cons, base=()):
    """cons: list of (h, d): family = {f : f.h = 0 or f.d = 0}. Returns maximal constraint-row sets (rank < 8)."""
    states = {rref(base)}
    for (h, d) in cons:
        new = set()
        for St in states:
            h0 = inspan(St, h); d0 = inspan(St, d)
            if h0 or d0: new.add(St); continue
            for v in (h, d):
                T = rref(list(St) + [v])
                if len(T) < 8: new.add(T)
        states = new
        if not states: break
    L = sorted(states, key=len); keep = []
    for St in L:
        if not any(all(inspan(St, r) for r in T) for T in keep): keep.append(St)
    return keep

# ------------------------------------------------ reading A / B data
RA = ln9.RA; LA = RA['labels']; KA = [l['kind'] for l in LA]; QA = [l['Q'] for l in LA]
Y5 = [[int(5 * v) for v in l['yp']] for l in LA]
def involved(v5):
    a = set(abs(x) for x in v5)
    if all(x == 0 for x in v5): return ()
    for m in (5, 4, 3):
        if m in a: return tuple(i for i in range(5) if abs(v5[i]) == m)
PLA = [involved(y) for y in Y5]
MATA = [i for i in range(N) if KA[i] in ('Q', 'u^c', 'd^c', 'L', 'e^c')]
def ipf(u, v): return ip(u, v)
COLA = [(ipf(ROOTS[i], RA['col_wires'][0]), ipf(ROOTS[i], RA['col_wires'][1])) for i in range(N)]
def triples_A():
    T = []
    for x, a in enumerate(MATA):
        for b in MATA[x:]:
            h = IDX.get(neg(add(ROOTS[a], ROOTS[b])))
            if h is not None and KA[h] in ('L', 'Lbar'): T.append((a, b, h))
    return T
TA = triples_A(); NEUA = [t for t in TA if QA[t[2]] == 0]
linkA = lambda t: tuple(PLA[t[2]])
RB = ln9.RB; LB = RB['labels']; CLS = [l['cls'] for l in LB]
MATB = [i for i in range(N) if LB[i]['name'] is not None and not LB[i]['name'].startswith('-')]
def triples_B():
    T = []
    for x, a in enumerate(MATB):
        for b in MATB[x:]:
            h = IDX.get(neg(add(ROOTS[a], ROOTS[b])))
            if h is not None and CLS[h] == 'Higgs_10_6': T.append((a, b, h))
    return T
TB = triples_B(); NEUB = [t for t in TB if LB[t[2]]['Q'] == 0]
cpB = lambda t: tuple(sorted((LB[t[0]]['copy'], LB[t[1]]['copy'])))
gluA = [ROOTS[i] for i in range(N) if KA[i] == 'gluon']; gluB = [ROOTS[i] for i in range(N) if CLS[i] == 'gluon']
def cons_of(trs):
    s = {}
    for a, b, h in trs:
        d = sub(ROOTS[a], ROOTS[b])
        if next(x for x in d if x) < 0: d = neg(d)
        hh = ROOTS[h]
        if next(x for x in hh if x) < 0: hh = neg(hh)
        s[(hh, d)] = 1
    return list(s)
def dotf(a, f): return sum(Fr(a[k]) * f[k] for k in range(8))

# =====================================================================  PART A  =====================================================================
OM = None
def gen_roots_A():
    """for each type (Qu, Qd, uc, dc, Lnu, Le, ec): list over colours of (a0, a1, a2) root-vectors (a_q = W74^q a_0)"""
    types = {}
    for i in range(N):
        k, q, pl = KA[i], QA[i], PLA[i]
        if k in ('Q', 'u^c', 'e^c') and pl == (0,): pass
        elif k in ('d^c', 'L') and pl == (1, 2): pass
        else: continue
        nm = {'Q': 'Q_u' if q == Fr(2, 3) else 'Q_d', 'u^c': 'u^c', 'e^c': 'e^c', 'd^c': 'd^c', 'L': 'L_nu' if q == 0 else 'L_e'}[k]
        a0 = ROOTS[i]; a1 = rootvec(W74, a0); a2 = rootvec(W74, a1)
        types.setdefault(nm, []).append((COLA[i], a0, a1, a2))
    return {k: sorted(v) for k, v in types.items()}
GA = gen_roots_A()
TYPES_A = ['Q_u', 'Q_d', 'u^c', 'd^c', 'L_nu', 'L_e', 'e^c']
def fixed_turn(M):
    """projectors in coordinates: P_fix = (1 + M + M^2)/3 for order 3"""
    P = (I8 + M + M @ M)
    return P
def vec3(a0, a1, a2):
    """c0, u, vt as coefficient vectors over f (exact Fractions): c0 = mean a_q, x = (2 a0 - a1 - a2)/3, y*sqrt3 = -(a1 - a2)"""
    c0 = [Fr(a0[k] + a1[k] + a2[k], 3) for k in range(8)]
    x = [Fr(2 * a0[k] - a1[k] - a2[k], 3) for k in range(8)]
    yt = [Fr(-(a1[k] - a2[k])) for k in range(8)]
    return c0, x, yt
def rotscale(u, v, u2, v2):
    """is z2 = lam z with z = u + i v/sqrt3 (lam complex)? returns (lam_real_part p, q~ ) or None; z2 = lam z: u2 = p u - q~ v, v2 = 3 q~ u + p v"""
    rows = []; rhs = []
    for k in range(8):
        rows.append([u[k], -v[k]]); rhs.append(u2[k])
        rows.append([3 * u[k] if False else 3 * u[k] * 1, v[k]]); rhs.append(v2[k])
    # unknowns (q~, p): row1: p*u - q~ v ; row2: q~*3u + p*v
    A = []; b = []
    for k in range(8):
        A.append([-v[k], u[k]]); b.append(u2[k])
        A.append([3 * u[k], v[k]]); b.append(v2[k])
    M = sp.Matrix([[sp.Rational(x.numerator, x.denominator) for x in r] for r in A]); B = sp.Matrix([sp.Rational(x.numerator, x.denominator) for x in b])
    try:
        sol, par = M.gauss_jordan_solve(B)
        sol = sol.subs({p: 0 for p in par})
        return (sol[1], sol[0])   # (p, q~)
    except ValueError:
        return None
def propvec(a, b):
    """real lam with b = lam a (a,b Fraction vectors) or None (also None when a = 0)"""
    nz = next((k for k in range(8) if a[k] != 0), None)
    if nz is None: return None
    lam = b[nz] / a[nz]
    return lam if all(b[k] == lam * a[k] for k in range(8)) else None

def part_A1():
    say("\n== A-1. R^8 under W_7^4 (reading A) and F = s_7 s_8 (reading B)")
    for nm, M in (("W_7^4", W74), ("F", Fm)):
        Pf = fixed_turn(M); Pf = sp.Matrix(Pf.tolist()) / 3
        rk = Pf.rank()
        say("  %s: order %d, fixed space dimension %d, turned part dimension %d (eigenvalue multiplicity of omega: 1, so ONE turned plane)" % (nm, order(M), rk, 8 - rk))
        RES["A1_" + nm] = dict(fixed=rk, turned=8 - rk)
    # which plane for F
    say("  F's turned plane is spanned by alpha_7, alpha_8 (F = s_7 s_8 acts on them as an A_2 Coxeter element, fixes alpha_1..alpha_5 up to <alpha_i,alpha_6>): check P_fix(alpha_7) =", [str(x) for x in (sp.Matrix(fixed_turn(Fm).tolist()) / 3 * sp.Matrix(list(I8[6])))])
    say("  W_7^4: P_turn = 1 - P_fix; rank of P_turn applied to the 8 simple roots:", (sp.eye(8) - sp.Matrix(fixed_turn(W74).tolist()) / 3).rank())

def part_A2():
    say("\n== A-2. reading A, the nine matter types of generation (a_q = W_7^(4q) a_0): c0, x = A cos(delta), y sqrt3 = - (s_1 - s_2) as linear functionals of f (coefficient vector over f_1..f_8, f_i = <alpha_i, c>)")
    tab = {}
    for nm in TYPES_A:
        for (col, a0, a1, a2) in GA[nm][:1]:
            c0, x, yt = vec3(a0, a1, a2)
            tab[nm] = (c0, x, yt)
            say("  %-5s a_0 = %s, a_1 = %s, a_2 = %s" % (nm, a0, a1, a2))
            say("        c0 =", [str(t) for t in c0]); say("        x  =", [str(t) for t in x]); say("        ysqrt3 =", [str(t) for t in yt])
    RES["A2"] = {nm: [[str(t) for t in v] for v in tab[nm]] for nm in tab}
    # relevant parameters
    allroots = [a for nm in TYPES_A for g in GA[nm] for a in g[1:]]
    rk_all = len(rref([list(map(Fr, a)) for a in allroots]))
    glu = [list(map(Fr, g)) for g in gluA]
    rk_g = len(rref(glu)); rk_both = len(rref(glu + [list(map(Fr, a)) for a in allroots]))
    Pf = sp.Matrix(fixed_turn(W74).tolist()) / 3
    fixparts = [list(Pf * sp.Matrix(list(a))) for a in allroots]
    rk_fix = sp.Matrix(fixparts).rank()
    turnparts = [list(sp.Matrix(list(a)) - Pf * sp.Matrix(list(a))) for a in allroots]
    rk_turn = sp.Matrix(turnparts).rank()
    say("  rank of all generation roots (all kinds, all colours, three generations): %d; rank of their fixed parts %d (of 6), of their turned parts %d (of 2)" % (rk_all, rk_fix, rk_turn))
    say("  modulo the colour directions (gluon roots span %d): the generation roots add %d dimensions: c matters in %d numbers when it is colour-blind (c orthogonal to the six gluon roots)" % (rk_g, rk_both - rk_g, rk_both - rk_g))
    RES["A2_ranks"] = dict(all=rk_all, fixed=rk_fix, turned=rk_turn, mod_colour=rk_both - rk_g)
    # pairwise delta / ratio sharing
    say("  pairwise: is z_K proportional to z_K' (complex: same ratio A and a constant phase offset; real factor: same delta exactly) and c0_K proportional to c0_K'?")
    shared = []
    for k1, k2 in itertools.combinations(TYPES_A, 2):
        c1, x1, y1 = tab[k1]; c2, x2, y2 = tab[k2]
        rs = rotscale(x1, y1, x2, y2)
        pc = propvec(c1, c2)
        shared.append((k1, k2, None if rs is None else (str(rs[0]), str(rs[1])), None if pc is None else str(pc)))
    say("   pairs with z proportional (complex):", [(a, b, r) for a, b, r, p in shared if r is not None] or "none of 21")
    say("   pairs with c0 proportional:", [(a, b, p) for a, b, r, p in shared if p is not None] or "none of 21")
    RES["A2_pairs"] = [list(map(str, s)) for s in shared]
    return tab

def fam_dim_info(fams):
    return [(8 - len(Sx), nullspace(Sx)) for Sx in fams]

def koide_tests(basis, trip, tag, nsamp=6000, rng=random.Random(1874)):
    """basis: list of f-vectors (k); trip: three root vectors a_q; quadric 3 sum s^2 - 2 (sum eps s)^2 = 0"""
    k = len(basis)
    beta = [[sum(Fr(a[m]) * b[m] for m in range(8)) for b in basis] for a in trip]
    out = []
    for e1, e2 in itertools.product((1, -1), repeat=2):
        eps = (1, e1, e2)
        Mq = np.zeros((k, k))
        bs = [[float(x) for x in b] for b in beta]
        v = [sum(eps[q] * bs[q][j] for q in range(3)) for j in range(k)]
        for q in range(3):
            Mq += 3 * np.outer(bs[q], bs[q])
        Mq -= 2 * np.outer(v, v)
        ev = np.linalg.eigvalsh(Mq); tol = 1e-9 * max(1, abs(ev).max())
        npos = int((ev > tol).sum()); nneg = int((ev < -tol).sum()); nz = k - npos - nneg
        # exact rank
        Mex = sp.zeros(k, k)
        vex = [sum(eps[q] * beta[q][j] for q in range(3)) for j in range(k)]
        for i in range(k):
            for j in range(k):
                Mex[i, j] = sp.Rational(sum(3 * beta[q][i] * beta[q][j] for q in range(3)) - 2 * vex[i] * vex[j])
        rkex = Mex.rank()
        # solutions of the quadric: both signs -> a cone of dimension k-1; one sign only -> the kernel of the form
        found = 0; ratios = []; kern_massive = None
        def okpoint(t):
            t = np.array(t, dtype=float); nt = np.linalg.norm(t)
            if nt == 0: return None
            s_ = [eps[q] * sum(bs[q][j] * t[j] for j in range(k)) for q in range(3)]
            sc = max(abs(x) for x in s_)
            if sc < 1e-5 * nt: return None            # massless point
            if all(x > 1e-4 * sc for x in s_) or all(x < -1e-4 * sc for x in s_): return [abs(x) for x in s_]
            return False
        if npos > 0 and nneg > 0:
            for _ in range(nsamp):
                t1 = np.array([rng.gauss(0, 1) for _ in range(k)]); t2 = np.array([rng.gauss(0, 1) for _ in range(k)])
                a_ = t2 @ Mq @ t2; b_ = t1 @ Mq @ t2; c_ = t1 @ Mq @ t1
                if abs(a_) < 1e-12: continue
                disc = b_ * b_ - a_ * c_
                if disc < 0: continue
                for lam in ((-b_ + math.sqrt(disc)) / a_, (-b_ - math.sqrt(disc)) / a_):
                    r_ = okpoint(t1 + lam * t2)
                    if r_:
                        found += 1
                        if len(ratios) < 3: ratios.append(r_)
            tot = 2 * nsamp; cone = k - 1
        else:
            ker = Mex.nullspace(); cone = len(ker)
            kern_massive = any(any(sum(beta[q][j] * kv[j] for j in range(k)) != 0 for q in range(3)) for kv in ker)
            tot = 1
        out.append(dict(eps=eps, npos=npos, nneg=nneg, nzero=nz, rank=rkex, solution_dim=cone, kernel_has_massive_points=kern_massive, positive_point_fraction=found / tot, ex_ratios=ratios))
    return out

def cons_set_A(links, colour):
    trs = [t for t in NEUA if linkA(t) in links]
    base = [r for r in gluA] if colour == 'strong' else []
    cons = cons_of(trs)
    if colour == 'weak':
        groups = collections.defaultdict(list)
        for t in trs:
            for i in t[:2]: groups[(KA[i], str(QA[i]), PLA[i])].append(i)
        for g, ids in groups.items():
            ids = sorted(set(ids))
            for x in range(len(ids)):
                for y in range(x + 1, len(ids)):
                    cons.append((tuple(a - b for a, b in zip(ROOTS[ids[x]], ROOTS[ids[y]])), tuple(a + b for a, b in zip(ROOTS[ids[x]], ROOTS[ids[y]]))))
    return trs, cons, base
LINKSETS_A = {'L34': [(3, 4)], 'TRI': [(0, 1), (0, 2), (1, 2)], 'TRI+L34': [(0, 1), (0, 2), (1, 2), (3, 4)], 'ALL10': list(itertools.combinations(range(5), 2))}
ECT = {nm: GA[nm][0][1:] for nm in TYPES_A}      # a_0, a_1, a_2 of the first colour

def part_A3(tab):
    say("\n== A-3/4/5. reading A families (m = <a,c>^2: same equation s(a)^2 = s(b)^2 as run 1873's |.|), Koide balance for the charged-lepton triple")
    res = {}
    for name, links in LINKSETS_A.items():
        for colour in ('strong', 'weak'):
            trs, cons, base = cons_set_A(links, colour)
            t0 = time.time()
            fams = maximal_families(cons, base)
            info = fam_dim_info(fams)
            say("  [%s | colour %s] mass terms %d, constraints %d: %d maximal families, dims %s (%.0f s)" % (name, colour, len(trs), len(cons), len(fams), sorted(collections.Counter(d for d, _ in info).items()), time.time() - t0))
            rec = []
            for d, basis in sorted(info, key=lambda x: -x[0]):
                if d == 0: continue
                row = dict(dim=d, basis=[[str(t) for t in b] for b in basis], koide={})
                # which of the nine s-forms are nonzero, rank of the 9 forms
                forms = {}
                for nm in ('e^c', 'L_e', 'Q_d', 'd^c', 'Q_u', 'u^c'):
                    forms[nm] = [[sum(Fr(a[m]) * b[m] for m in range(8)) for b in basis] for a in ECT[nm]]
                row['forms'] = {nm: [[str(x) for x in v] for v in vs] for nm, vs in forms.items()}
                for nm in ('e^c', 'L_e'):
                    kt = koide_tests(basis, ECT[nm], nm)
                    row['koide'][nm] = kt
                rec.append(row)
            res[name + '|' + colour] = rec
            for row in rec:
                if colour == 'strong' or row['dim'] <= 5:
                    for nm in ('e^c', 'L_e'):
                        for kt in row['koide'][nm]:
                            say("      fam dim %d, lepton triple from %s, signs %s: form signature (+%d, -%d, 0:%d), rank %d, solution dim %s (kernel massive: %s), share of random cone points with all three roots one sign: %.3f" % (row['dim'], nm, kt['eps'], kt['npos'], kt['nneg'], kt['nzero'], kt['rank'], kt['solution_dim'], kt['kernel_has_massive_points'], kt['positive_point_fraction']))
                    # equality of the three places?
                    fe = row['forms']['e^c']
                    say("      s(e^c_q) over the family basis:", fe, "| s(L_e,q):", row['forms']['L_e'])
    RES["A3"] = res
    return res

def fam_L34():
    trs, cons, base = cons_set_A(LINKSETS_A['L34'], 'strong')
    fams = maximal_families(cons, base)
    info = fam_dim_info(fams)
    return max(info, key=lambda x: x[0])[1]
def lin_rel_simple(rows, names):
    """all coefficient vectors in {-1,0,1}^n (up to overall sign, at most 4 non-zero) with sum rho_i row_i = 0"""
    out = []
    n = len(rows)
    for rho in itertools.product((-1, 0, 1), repeat=n):
        nz = [x for x in rho if x]
        if not nz or len(nz) > 4: continue
        if next(x for x in rho if x) < 0: continue
        if all(sum(rho[i] * rows[i][j] for i in range(n)) == 0 for j in range(len(rows[0]))):
            out.append(rho)
    return out
def part_A5(tab):
    say("\n== A-5. the L34 colour-invariant family (dimension 5): the nine forms and the kinds' c0, x, y as functions of the family's parameters t")
    basis = fam_L34(); k = len(basis)
    say("  basis (f-vectors) :", [[str(x) for x in b] for b in basis])
    def form(a): return [sum(Fr(a[m]) * b[m] for m in range(8)) for b in basis]
    names = []; rows = []
    for nm in ('e^c', 'Q_d', 'Q_u'):
        for q in range(3):
            names.append("%s_%d" % (nm, q)); rows.append(form(ECT[nm][q]))
    for nm, r_ in zip(names, rows): say("   s(%s) = %s . t" % (nm, [str(x) for x in r_]))
    rk9 = spm(rows).rank(); rk6 = spm(rows[:6]).rank(); rk3 = spm(rows[:3]).rank()
    say("  ranks over t: e^c (3 forms) %d; e^c and Q_d (6 forms) %d; all nine %d (of %d parameters)" % (rk3, rk6, rk9, k))
    rel6 = lin_rel_simple(rows[:6], names[:6]); rel9 = lin_rel_simple(rows, names)
    fmt = lambda rho: " ".join("%+d*%s" % (c, n) for c, n in zip(rho, names) if c)
    say("  relations among the six e^c, Q_d forms with coefficients in {-1,0,1} (<= 4 terms):", [fmt(r_) for r_ in rel6])
    say("  relations among all nine (<= 4 terms):", [fmt(r_) for r_ in rel9 if r_ not in rel6][:12], "... count", len(rel9))
    say("  all relations among the six (a basis of the left null space):", [[str(x) for x in v] for v in spm(rows[:6]).T.nullspace()])
    # kinds' c0, x, y in t
    kt = {}
    for nm in TYPES_A:
        a0, a1, a2 = ECT[nm]
        c0, x, yt = vec3(a0, a1, a2)
        f = lambda v: [sum(v[m] * b[m] for m in range(8)) for b in basis]
        kt[nm] = (f(c0), f(x), f(yt))
        say("   %-5s c0 = %s . t, x = %s . t, y*sqrt3 = %s . t" % (nm, [str(z) for z in kt[nm][0]], [str(z) for z in kt[nm][1]], [str(z) for z in kt[nm][2]]))
    # sharing of A (x, yt) up to sign; relations among c0's
    c0rows = [kt[nm][0] for nm in TYPES_A]
    say("  rank of the seven c0 forms over t:", spm(c0rows).rank(), "; linear relations among them:", [[str(x) for x in v] for v in spm(c0rows).T.nullspace()])
    xs = {nm: tuple(kt[nm][1]) for nm in TYPES_A}
    say("  x forms over t (equal up to sign for all kinds?):", {nm: [str(z) for z in v] for nm, v in xs.items()})
    RES["A5"] = dict(basis=[[str(x) for x in b] for b in basis], rank3=rk3, rank6=rk6, rank9=rk9, rel6=[fmt(r_) for r_ in rel6], rel9=[fmt(r_) for r_ in rel9],
                     nullspace6=[[str(x) for x in v] for v in spm(rows[:6]).T.nullspace()])
    return rows, names, rel6

# ---------------------------------------------------------------- reading B: copies 1,2,3 cycled by F
NAMES_B = ['u', 'd', 'e', 'nu', 'u^c', 'd^c', 'e^c', 'nu^c']
def gen_roots_B():
    types = {}
    for i in MATB:
        l = LB[i]
        if l['copy'] != 1: continue
        a1 = ROOTS[i]; a2 = rootvec(Fm, a1); a3 = rootvec(Fm, a2)
        j2, j3 = IDX[a2], IDX[a3]
        types.setdefault(l['name'], []).append((l['col_w'], a1, a2, a3, (LB[j2]['name'], LB[j2]['copy']), (LB[j3]['name'], LB[j3]['copy'])))
    return {k: sorted(v) for k, v in types.items()}
GB = gen_roots_B()
def part_B_decomp():
    say("\n== A-4 (reading B). copies 1,2,3 cycled by F = s_7 s_8; a_q = F^(q-1) a_1")
    bad = [(nm, g[4], g[5]) for nm in GB for g in GB[nm] if g[4] != (nm, 2) or g[5] != (nm, 3)]
    say("  F maps (name, copy 1) to (name, copy 2) to (name, copy 3) for all %d roots of copy 1: %s" % (sum(len(v) for v in GB.values()), "yes" if not bad else "NO " + str(bad[:3])))
    tab = {}
    for nm in NAMES_B:
        g = GB[nm][0]; c0, x, yt = vec3(g[1], g[2], g[3]); tab[nm] = (c0, x, yt)
        say("  %-5s a_1 = %s: c0 = %s, x = %s, y*sqrt3 = %s" % (nm, g[1], [str(t) for t in c0], [str(t) for t in x], [str(t) for t in yt]))
    allr = [a for nm in NAMES_B for g in GB[nm] for a in g[1:4]]
    Pf = sp.Matrix(fixed_turn(Fm).tolist()) / 3
    rk_fix = sp.Matrix([list(Pf * sp.Matrix(list(a))) for a in allr]).rank(); rk_t = sp.Matrix([list(sp.Matrix(list(a)) - Pf * sp.Matrix(list(a))) for a in allr]).rank()
    glu = [list(map(Fr, g)) for g in gluB]; rk_g = len(rref(glu)); rk_both = len(rref(glu + [list(map(Fr, a)) for a in allr]))
    say("  rank of the matter roots of the three copies: fixed parts %d (of 6), turned parts %d (of 2); modulo colour: %d numbers of a colour-blind c matter" % (rk_fix, rk_t, rk_both - rk_g))
    prs = []
    for k1, k2 in itertools.combinations(NAMES_B, 2):
        c1, x1, y1 = tab[k1]; c2, x2, y2 = tab[k2]
        prs.append((k1, k2, rotscale(x1, y1, x2, y2), propvec(c1, c2)))
    say("   pairs with z proportional (complex):", [(a, b, (str(r_[0]), str(r_[1]))) for a, b, r_, p in prs if r_ is not None], "of", len(prs))
    say("   pairs with c0 proportional:", [(a, b, str(p)) for a, b, r_, p in prs if p is not None] or "none")
    RES["B_decomp"] = dict(rank_fixed=rk_fix, rank_turned=rk_t, mod_colour=rk_both - rk_g, z_prop=[(a, b, str(r_[0])) for a, b, r_, p in prs if r_ is not None])
    return tab

def cons_set_B(copy_links, colour='strong'):
    trs = [t for t in NEUB if cpB(t) in copy_links]
    base = [r for r in gluB] if colour == 'strong' else []
    cons = cons_of(trs)
    if colour == 'weak':
        groups = collections.defaultdict(list)
        for t in trs:
            for i in t[:2]: groups[(LB[i]['name'], LB[i]['copy'])].append(i)
        for g, ids in groups.items():
            ids = sorted(set(ids))
            for x in range(len(ids)):
                for y in range(x + 1, len(ids)):
                    cons.append((tuple(a - b for a, b in zip(ROOTS[ids[x]], ROOTS[ids[y]])), tuple(a + b for a, b in zip(ROOTS[ids[x]], ROOTS[ids[y]]))))
    return trs, cons, base
ECB = {nm: GB[nm][0][1:4] for nm in NAMES_B}
COPYLINKS = [(1, 2), (1, 3), (1, 4), (2, 3), (2, 4), (3, 4)]
def part_B_fams(full=True):
    say("\n== A-3/4 (reading B). hand-consistent colour-invariant families over sets of copy-links; Koide balance of the charged-lepton triple (copies 1,2,3), hands e and e^c")
    say("  mass-term pairs by (name a, copy a, name b, copy b) among the 96 neutral-h triples:", dict(collections.Counter((LB[t[0]]['name'], LB[t[0]]['copy'], LB[t[1]]['name'], LB[t[1]]['copy']) for t in NEUB).most_common(12)), "...")
    sets = []
    for r_ in range(1, 7):
        sets += list(itertools.combinations(COPYLINKS, r_))
    summary = []
    nfam = 0; nA0 = 0; nsol = 0; npos = 0; seen_ex = []
    for S_ in sets:
        trs, cons, base = cons_set_B(list(S_), 'strong')
        fams = maximal_families(cons, base)
        for d, basis in fam_dim_info(fams):
            if d == 0: continue
            nfam += 1
            rec = dict(links=[list(x) for x in S_], dim=d)
            for nm in ('e', 'e^c'):
                forms = [[sum(Fr(a[m]) * b[m] for m in range(8)) for b in basis] for a in ECB[nm]]
                equal = all(forms[0] == forms[q] for q in range(3))
                if equal: nA0 += 1
                kt = koide_tests(basis, ECB[nm], nm, nsamp=1500)
                sol = [x for x in kt if x['solution_dim'] > 0 and (x['kernel_has_massive_points'] in (None, True))]
                pos = [x for x in kt if x['positive_point_fraction'] > 0]
                rec[nm] = dict(equal_three_copies=equal, sign_classes_with_solution=len(sol), sign_classes_with_positive_point=len(pos), forms=[[str(x) for x in f] for f in forms])
                nsol += len(sol); npos += len(pos)
                if pos and len(seen_ex) < 6: seen_ex.append((S_, d, nm, [x['eps'] for x in pos]))
                rec[nm]['pos_classes'] = [x['eps'] for x in pos]
            summary.append(rec)
    say("  link sets: %d; (set, family) pairs with dimension >= 1: %d; lepton triples (e or e^c) with the three copies equal in the family: %d of %d; sign classes with a solution of the balance: %d; with an all-one-sign point: %d" % (len(sets), nfam, nA0, 2 * nfam, nsol, npos))
    say("  examples with an all-one-sign balanced point:", seen_ex)
    # the sets that tie copies 1,2,3 as a triangle:
    tri = [r_ for r_ in summary if {tuple(x) for x in r_['links']} >= {(1, 2), (1, 3), (2, 3)}]
    say("  sets containing the triangle (1,2),(1,3),(2,3): %d (set, family) pairs; lepton triples with the three copies equal: %d; with a balanced solution: %d" % (len(tri), sum(1 for r_ in tri for nm in ('e', 'e^c') if r_[nm]['equal_three_copies']), sum(1 for r_ in tri for nm in ('e', 'e^c') if r_[nm]['sign_classes_with_solution'])))
    in3 = lambda r_: len({tuple(x) for x in r_['links'] if set(x) <= {1, 2, 3}})
    conn = [r_ for r_ in summary if in3(r_) == 2]
    say("  sets with exactly two of the links (1,2),(1,3),(2,3) (copies 1,2,3 tied in a path, no triangle): %d (set, family) pairs; lepton triples with a balanced all-one-sign point: %d; the families: %s" % (len(conn), sum(1 for r_ in conn for nm in ('e', 'e^c') if r_[nm]['sign_classes_with_positive_point']), [(r_['links'], r_['dim'], [nm for nm in ('e', 'e^c') if r_[nm]['sign_classes_with_positive_point']]) for r_ in conn if any(r_[nm]['sign_classes_with_positive_point'] for nm in ('e', 'e^c'))][:8]))
    RES.setdefault("B_fams_extra", {})["path_sets_balanced"] = sum(1 for r_ in conn for nm in ('e', 'e^c') if r_[nm]['sign_classes_with_positive_point'])
    # sets whose families have e triple not equal AND hand-tie across all three copies (links (1,2) and (2,3) and (1,3))
    ne = [r_ for r_ in summary if any(not r_[nm]['equal_three_copies'] for nm in ('e', 'e^c'))]
    say("  (set, family) pairs where some lepton triple differs between copies:", len(ne), "; the largest link sets among them:", [(r_['links'], r_['dim']) for r_ in sorted(ne, key=lambda r_: -len(r_['links']))[:5]])
    RES["B_fams"] = dict(n_sets=len(sets), n_family=nfam, equal=nA0, n_sol=nsol, n_pos=npos, examples=[str(e) for e in seen_ex], tri=[(r_['links'], r_['dim'], r_['e']['equal_three_copies'], r_['e^c']['equal_three_copies']) for r_ in tri])
    return summary

# =====================================================================  PART B  =====================================================================
def qs(v):
    p, q, d = v
    if q == 0: return str(p)
    return "%s%s%s*sqrt%d" % (p, "+" if q > 0 else "-", abs(q), d) if p != 0 else "%s*sqrt%d" % (q, d)
def qmul(a, b):
    d = a[2] if a[1] != 0 else b[2]
    return (a[0] * b[0] + (a[1] * b[1] * d if a[1] != 0 and b[1] != 0 else 0), a[0] * b[1] + a[1] * b[0], d)
def qinv(a):
    p, q, d = a; n = p * p - q * q * d
    return (p / n, -q / n, d)
def pq(expr):
    e = sp.expand(sp.radsimp(sp.nsimplify(expr)))
    if e.is_Rational: return (Fr(int(e.p), int(e.q)), Fr(0), 1)
    for d in (5, 3, 2):
        q = e.coeff(sp.sqrt(d), 1); p = sp.expand(e - q * sp.sqrt(d))
        if p.is_Rational and q.is_Rational: return (Fr(int(p.p), int(p.q)), Fr(int(q.p), int(q.q)), d)
    raise ValueError(str(e))
PHI = (Fr(1, 2), Fr(1, 2), 5)
def golden_power(r):
    """r = rational * phi^n for some |n| <= 8 ?  returns (n, rational) or None  (r in Q(sqrt5))"""
    if r[1] == 0: return (0, r[0])
    if r[2] != 5: return None
    for n in range(-8, 9):
        pw = (Fr(1), Fr(0), 5)
        base = PHI if n >= 0 else qinv(PHI)
        for _ in range(abs(n)): pw = qmul(pw, base)
        t = qmul(r, qinv(pw))
        if t[1] == 0: return (n, t[0])
    return None
def eigen_groups(M):
    n = order(M)
    ev = np.linalg.eigvals(M.astype(float))
    freqs = collections.Counter(int(round(np.angle(e) / (2 * np.pi) * n)) % n for e in ev)
    groups = []; used = set()
    for j in sorted(freqs):
        if j in used: continue
        if j == 0 or (n % 2 == 0 and j == n // 2):
            groups.append(((j,), freqs[j])); used.add(j)
        else:
            groups.append(((j, n - j), freqs[j] + freqs[n - j])); used.add(j); used.add(n - j)
    return n, groups
def proj_table(M):
    n, groups = eigen_groups(M)
    Mk = [I8.copy()]
    for k in range(1, n): Mk.append(M @ Mk[-1])
    X = np.array([np.einsum('ij,jl,il->i', R @ Mk[k].T, C8, R) for k in range(n)])   # X[k][root] = <M^k a, a>
    vals = {}; names = []
    for (J, dim) in groups:
        ck = []
        for k in range(n):
            e = sum(sp.cos(2 * sp.pi * j * k / n) for j in J) * (2 if len(J) == 2 else 1) / (2 if len(J) == 2 else 1)
            # a pair {j, n-j}: 2 cos(2 pi j k / n); a single j (0 or n/2): cos(2 pi j k / n) (= 1 or (-1)^k)
            e = 2 * sp.cos(2 * sp.pi * J[0] * k / n) if len(J) == 2 else sp.cos(2 * sp.pi * J[0] * k / n)
            ck.append(pq(e))
        out = []
        d_ = next((c[2] for c in ck if c[1] != 0), 1)
        for i in range(N):
            p = sum(c[0] * int(X[k][i]) for k, c in enumerate(ck)) / n
            q = sum(c[1] * int(X[k][i]) for k, c in enumerate(ck)) / n
            out.append((p, q, d_))
        nm = "freq%s(dim %d)" % ("/".join(map(str, J)), dim)
        names.append(nm); vals[nm] = out
    for i in range(N):
        sp_ = sum(vals[nm][i][0] for nm in names); sq_ = sum(vals[nm][i][1] for nm in names)
        assert sp_ == 2 and sq_ == 0, (i, sp_, sq_)
    return n, names, vals
def keyA(i): return (KA[i], str(QA[i]), PLA[i])
def keyB(i):
    l = LB[i]
    return (l['name'], l['copy'], str(l['Q'])) if l['name'] is not None else (l['cls'], None, str(l['Q']))
def genA(i):
    """generation index of a matter root w.r.t. T = {0,1,2} (None if not one)"""
    k, pl = KA[i], PLA[i]
    if k in ('Q', 'u^c', 'e^c'): return pl[0] if pl[0] in (0, 1, 2) else None
    if k in ('d^c', 'L') and len(pl) == 2 and set(pl) <= {0, 1, 2}: return ({0, 1, 2} - set(pl)).pop()
    return None
def typeA(i):
    k, q = KA[i], QA[i]
    return {'Q': 'Q_u' if q == Fr(2, 3) else 'Q_d', 'u^c': 'u^c', 'e^c': 'e^c', 'd^c': 'd^c', 'L': 'L_nu' if q == 0 else 'L_e'}.get(k)
def genB(i):
    l = LB[i]
    return l['copy'] if (l['name'] is not None and not l['name'].startswith('-') and l['copy'] in (1, 2, 3)) else None
def typeB(i): return LB[i]['name'] if (LB[i]['name'] is not None and not LB[i]['name'].startswith('-')) else None
LAB = {'A': dict(key=keyA, gen=genA, typ=typeA, col=lambda i: COLA[i]), 'B': dict(key=keyB, gen=genB, typ=typeB, col=lambda i: LB[i]['col_w'])}
TURNS = {'W': W, 'H': H, 'W7': W7, 'W6': W6}
def part_B():
    say("\n== B. squared lengths of the parts of a root in the eigenspaces of a turn (they add to 2); tabulated against the other reading's labels")
    res = {}
    for tn, M in TURNS.items():
        n, names, vals = proj_table(M)
        say("\n-- turn %s (order %d): eigenspaces %s" % (tn, n, names))
        # orbits and generation action
        res[tn] = dict(order=n, groups=names)
        for rd in ('A', 'B'):
            L = LAB[rd]
            # candidate rows: per type, per generation: values over the colours
            tab = collections.defaultdict(lambda: collections.defaultdict(set))
            for i in range(N):
                t, g = L['typ'](i), L['gen'](i)
                if t is None or g is None: continue
                for nm in names: tab[(t, nm)][g].add(vals[nm][i])
            cand = []; rows = {}
            for (t, nm), bygen in sorted(tab.items()):
                cb = all(len(v) == 1 for v in bygen.values())
                gv = [sorted(bygen[g])[0] if len(bygen[g]) == 1 else None for g in (0, 1, 2) if g in bygen] if rd == 'A' else [sorted(bygen[g])[0] if len(bygen[g]) == 1 else None for g in (1, 2, 3) if g in bygen]
                differs = cb and len(set(gv)) > 1
                rows[(t, nm)] = (cb, differs, [None if v is None else qs(v) for v in gv])
                if cb and differs: cand.append((t, nm, [qs(v) for v in gv]))
            ncb = sum(1 for v in rows.values() if v[0]); ndiff = sum(1 for v in rows.values() if v[1])
            say("  table by reading %s (type, generation): %d (type, eigenspace) rows; colour-blind: %d; colour-blind and different between the three generations: %d" % (rd, len(rows), ncb, ndiff))
            for (t, nm), (cb, differs, gv) in sorted(rows.items()):
                if differs or not cb:
                    pass
            by_nm = collections.defaultdict(list)
            for (t, nm), (cb, differs, gv) in rows.items(): by_nm[nm].append((t, cb, differs, gv))
            for nm in names:
                lst = by_nm[nm]
                say("    %-18s colour-blind types %d/%d; generation-dependent among those: %d; %s" % (nm, sum(1 for x in lst if x[1]), len(lst), sum(1 for x in lst if x[2]),
                    "; ".join("%s: %s" % (t, gv) for t, cb, df, gv in lst if df)[:700] if any(x[2] for x in lst) else ("all generation-equal values: " + "; ".join("%s: %s" % (t, gv[0] if gv and gv[0] else '-') for t, cb, df, gv in lst)[:300])))
            res[tn]['table_' + rd] = {"%s|%s" % k: dict(colour_blind=v[0], differs=v[1], values=v[2]) for k, v in rows.items()}
            res[tn]['cand_' + rd] = cand
            # generation-dependent with golden ratios
            gold = []
            for (t, nm, gv) in cand:
                vs = [vals_ for vals_ in tab[(t, nm)].values()]
                bg = {g: sorted(tab[(t, nm)][g])[0] for g in tab[(t, nm)]}
                gl = sorted(bg)
                for g1, g2 in itertools.combinations(gl, 2):
                    a, b = bg[g1], bg[g2]
                    if a[0] == 0 and a[1] == 0 or b[0] == 0 and b[1] == 0:
                        gold.append((t, nm, g1, g2, "zero")); continue
                    r_ = qmul(b, qinv(a)) if a[1] != 0 or True else None
                    gp = golden_power(r_) if r_[2] == 5 or r_[1] == 0 else None
                    gold.append((t, nm, g1, g2, qs(r_), gp))
            res[tn]['ratios_' + rd] = [str(x) for x in gold]
            if gold: say("    generation ratios of the candidates (type, eigenspace, gens, ratio, golden power (n, rational) or None):", [x for x in gold][:14], "... total", len(gold))
        res[tn]['vals_sample'] = {nm: [qs(v) for v in vals[nm]] for nm in names}
        # five-plane parts product / sum for order 30
        if n == 30:
            g6 = [nm for nm in names if nm.startswith('freq6/')][0]; g12 = [nm for nm in names if nm.startswith('freq12/')][0]
            prods = collections.Counter()
            for i in range(N):
                a, b = vals[g6][i], vals[g12][i]
                prods[(qs(a), qs(b), qs(qmul(a, b)), qs((a[0] + b[0], a[1] + b[1], 5)))] += 1
            say("  the two five-plane parts (x6, x12, product, sum) over all 240 roots, with the number of roots:", dict(prods))
            res[tn]['five_planes'] = {str(k): v for k, v in prods.items()}
    RES["B"] = res
    return res

# =====================================================================  PART C  =====================================================================
CF = lambda v: tuple(Fr(x) for x in v)
def solve_in_span(target, vecs, names):
    M = sp.Matrix([[sp.Rational(x.numerator, x.denominator) for x in v] for v in vecs]).T
    b = sp.Matrix([sp.Rational(Fr(x).numerator, Fr(x).denominator) for x in target])
    try:
        sol, par = M.gauss_jordan_solve(b)
        sol = sol.subs({p: 0 for p in par})
        return {n: str(x) for n, x in zip(names, sol) if x != 0}, len(par)
    except ValueError:
        return None, None
def part_C():
    say("\n== C. the electric charge as the direction orthogonal to the neutral Higgs-type roots")
    CINV = sp.Matrix(C8.tolist()).inv()
    rho_c = tuple(Fr(int(x.p), int(x.q)) for x in (CINV * sp.Matrix([1] * 8)))
    theta = (2, 3, 4, 6, 5, 4, 3, 2)
    vtick = tuple(-x for x in (2, 3, 4, 5, 4, 3, 2, 1))
    named = {
        'A': {'Q': RA['Qv'], 'Y': RA['Yv'], 'T3': RA['T3v'], 'colour1': RA['col_wires'][0], 'colour2': RA['col_wires'][1], 'b': tuple(int(x) for x in ln9.B_A), 'omega_4': tuple(int(x) for x in ln9.OMEGA4),
              'gamma_0': tuple(int(x) for x in ln9.GAMMA0), 'v=W^-1 theta': vtick, 'alpha_4': tuple(int(i == 3) for i in range(8)), 'theta': theta, 'rho': rho_c},
        'B': {'Q': RB['Qv'], 'Y': RB['Yv'], 'T3': RB['T3v'], 'B-L': RB['BLv'], 'colour1=alpha_1': RB['col_wires'][0], 'colour2=alpha_3': RB['col_wires'][1], 'b': tuple(int(x) for x in ln9.B_1815),
              'omega_4': tuple(int(x) for x in ln9.OMEGA4), 'gamma_0': tuple(int(x) for x in ln9.GAMMA0), 'alpha_4': tuple(int(i == 3) for i in range(8)), 'theta': theta, 'rho': rho_c}}
    out = {}
    for rd, RD, glu in (('A', RA, gluA), ('B', RB, gluB)):
        hs = [ROOTS[i] for i in RD['higgs_plus'] + RD['higgs_minus']]
        rkH = len(rref([list(map(Fr, h)) for h in hs]))
        # complement in c-space: <h, c> = 0  <=>  (C h) . c = 0
        rowsH = [[Fr(int(x)) for x in (C8 @ np.array(h))] for h in hs]
        rowsG = [[Fr(int(x)) for x in (C8 @ np.array(g))] for g in glu]
        compH = nullspace(rowsH); compHG = nullspace(rowsH + rowsG)
        say("  reading %s: %d neutral Higgs-type roots, span of dimension %d; c orthogonal to all of them: dimension %d; also orthogonal to the six gluon roots: dimension %d" % (rd, len(hs), rkH, len(compH), len(compHG)))
        Qv = RD['Qv']
        c1, c2 = RD['col_wires']
        sol, free = solve_in_span(Qv, [CF(x) for x in compHG], ['b%d' % i for i in range(len(compHG))])
        inc = {}
        for nm, v in named[rd].items():
            vv = CF(v)
            okH = all(ip(h, vv) == 0 for h in hs); okG = all(ip(g, vv) == 0 for g in glu)
            inc[nm] = (okH, okG)
        say("    named vectors c with <h,c> = 0 for every neutral Higgs-type root h, and with <g,c> = 0 for every gluon root (H, G):", {nm: ('yes' if a else 'no') + '/' + ('yes' if b else 'no') for nm, (a, b) in inc.items()})
        # complement = span(Q, colour wires)?
        span3 = [CF(Qv), CF(c1), CF(c2)] if rd == 'B' else [CF(Qv), CF(c1), CF(c2)]
        rk_span = len(rref([list(x) for x in span3])); rk_union = len(rref([list(x) for x in span3] + [list(x) for x in compH]))
        say("    complement of the neutral Higgs span (dimension %d) equals span(Q, colour wires) (dimension %d)? %s" % (len(compH), rk_span, "yes" if rk_span == len(compH) == rk_union else "NO (union rank %d)" % rk_union))
        out[rd] = dict(n_higgs=len(hs), rank=rkH, dim_perp=len(compH), dim_perp_colour_blind=len(compHG), named={k: v for k, v in inc.items()}, perp_is_Q_colour=(rk_span == len(compH) == rk_union))
        norm = lambda v: ip(v, v)
        say("    photon's Cartan direction: the vector Q with <a, Q> = Q_em(a): coordinates %s, <Q,Q> = %s; Y: <Y,Y> = %s; T3: <T3,T3> = %s" % ([str(x) for x in Qv], norm(Qv), norm(RD['Yv']), norm(RD['T3v'])))
    # (2) exact identities
    say("  (2) vector identities (exact)")
    e = lambda i: tuple(Fr(int(k == i)) for k in range(8))
    Qb = RB['Qv']
    lhs = tuple(Fr(int(k == 3)) for k in range(8))
    rhs = tuple(-Qb[k] - Fr(1, 3) * e(0)[k] - Fr(2, 3) * e(2)[k] for k in range(8))
    say("   old labels: alpha_4 = -Q_em - (1/3) alpha_1 - (2/3) alpha_3 (alpha_1, alpha_3 the colour simple roots): %s" % (lhs == rhs))
    w3 = tuple(Fr(1, 3) * e(0)[k] + Fr(2, 3) * e(2)[k] for k in range(8))
    say("   so alpha_4 = -(Q_em - w_3) with w_3 = (alpha_1 + 2 alpha_3)/3 the weight vector of the third colour: <w3,w3> = %s, <alpha_4,alpha_4> = 2, <Q,Q> = %s, <Q,w3> = %s, <alpha_4, Q> = %s" % (ip(w3, w3), ip(Qb, Qb), ip(Qb, w3), ip(lhs, Qb)))
    gB = [ip(ROOTS[i], lhs) for i in range(N)]
    qB = [LB[i]['Q'] for i in range(N)]
    say("   check on 240 roots: g = <a, alpha_4> = -Q_em(a) - <a, w3> (= -(Q_em - w_3), w_3(a) = -<a, w3> the third colour's weight):", all(gB[i] == -qB[i] - ip(ROOTS[i], w3) for i in range(N)))
    # tick's frame
    Qa, Ya = RA['Qv'], RA['Yv']
    vt = CF(vtick)
    sol, free = solve_in_span(vt, [CF(Qa), CF(RA['col_wires'][0]), CF(RA['col_wires'][1])], ['Q', 'col1', 'col2'])
    say("   tick's frame: v = W^-1 theta = %s lies in span(Q_em, colour wires)? %s" % (list(map(int, vtick)), sol if sol is not None else "NO"))
    sol2, free2 = solve_in_span(vt, [CF(Qa), CF(RA['col_wires'][0]), CF(RA['col_wires'][1]), CF(Ya), CF(RA['c_turn'][2])], ['Q', 'col1', 'col2', 'Y', "c'_2"])
    say("   v in span(Q, colour1, colour2, Y, c'_2) (the place term of run 1872 is (4/5) Y + yp[2]): %s (free parameters %s)" % (sol2, free2))
    out['v_in_Q_colour'] = sol; out['v_in_5'] = sol2
    # (3) colour Weyl orbit of the closing root
    s1 = refl(I8[0]); s3 = refl(I8[2])
    a4 = np.array(lhs, dtype=np.int64)
    orb = {tuple(int(x) for x in a4)}
    fr_ = [a4]
    while fr_:
        nx = []
        for x in fr_:
            for s_ in (s1, s3):
                y = tuple(int(t) for t in (s_ @ x))
                if y not in orb: orb.add(y); nx.append(np.array(y))
        fr_ = nx
    orb = sorted(orb)
    say("   (3) old labels: orbit of alpha_4 under the colour Weyl group <s_1, s_3> (order 6): %d roots: %s" % (len(orb), orb))
    gi = [[ip(ROOTS[i], o) for o in orb] for i in range(N)]
    avg = [sum(g) / 3 for g in gi]
    prod = [g[0] * g[1] * g[2] for g in gi]
    say("      average of the three bits = -Q_em on all 240 roots:", all(avg[i] == -qB[i] for i in range(N)), "; number of roots where it fails:", sum(1 for i in range(N) if avg[i] != -qB[i]))
    avgvec = tuple(sum(Fr(o[k]) for o in orb) / 3 for k in range(8))
    say("      average of the three closing roots =", [str(x) for x in avgvec], "; -Q_em vector =", [str(-x) for x in Qb], "; equal:", avgvec == tuple(-x for x in Qb))
    # colour-blindness of the product: invariance under the colour Weyl group (root action)
    perm1 = [IDX[rootvec(s1, ROOTS[i])] for i in range(N)]; perm3 = [IDX[rootvec(s3, ROOTS[i])] for i in range(N)]
    inv_prod = all(prod[i] == prod[perm1[i]] == prod[perm3[i]] for i in range(N))
    inv_multi = all(sorted(gi[i]) == sorted(gi[perm1[i]]) == sorted(gi[perm3[i]]) for i in range(N))
    inv_single = sum(1 for i in range(N) if gi[i][0] == gi[perm1[i]][0] == gi[perm3[i]][0])
    say("      product of the three bits and the multiset of the three bits invariant under the colour Weyl group on all 240 roots: %s, %s; single bit g_3 invariant on %d of 240 roots" % (inv_prod, inv_multi, inv_single))
    # integer charges for the triplet: the multiset of bits for a u quark
    ex = collections.defaultdict(set)
    for i in range(N):
        if LB[i]['name'] in ('u', 'd', 'u^c', 'd^c'): ex[(LB[i]['name'], LB[i]['copy'])].add((tuple(sorted(gi[i])), prod[i]))
    say("      bits of the three ticks on a quark (multiset, product), per name:", {k[0]: sorted(v) for k, v in ex.items() if k[1] == 1})
    # tick's frame: orbit of v under the clock of three W^10
    W10 = mpow(W, 10)
    orbA = [tuple(int(x) for x in vtick)]
    orbA.append(tuple(int(x) for x in (W10 @ np.array(orbA[0])))); orbA.append(tuple(int(x) for x in (W10 @ np.array(orbA[1]))))
    gA = [[ip(ROOTS[i], o) for o in orbA] for i in range(N)]
    avgA = [sum(g) / 3 for g in gA]
    avgvecA = tuple(sum(Fr(o[k]) for o in orbA) / 3 for k in range(8))
    nQ = sum(1 for i in range(N) if avgA[i] == -QA[i])
    say("   tick's frame: orbit of v under the clock of three W^10: %s; average of the three bits = -Q_em(A) on %d of 240 roots; the average vector %s, -Q_A vector %s" % (orbA, nQ, [str(x) for x in avgvecA], [str(-x) for x in Qa]))
    sol3, free3 = solve_in_span(avgvecA, [CF(Qa), CF(Ya), CF(RA['c_turn'][2]), CF(RA['col_wires'][0]), CF(RA['col_wires'][1])], ['Q', 'Y', "c'_2", 'col1', 'col2'])
    say("      the average vector in span(Q, Y, c'_2, col1, col2):", sol3, free3)
    out['orbitB_avg_ok'] = all(avg[i] == -qB[i] for i in range(N)); out['orbitA_avg_n'] = nQ; out['avgA_in_span'] = sol3
    RES["C"] = out

# =====================================================================  A-6 and main  =====================================================================
def pdg_masses():
    import urllib.request
    nodes = {'e': 'S003', 'mu': 'S004', 'tau': 'S035', 'd': 'Q001', 'u': 'Q002', 's': 'Q003', 'c': 'Q004', 'b': 'Q005'}
    out = {}
    for k, n in nodes.items():
        try:
            req = urllib.request.Request('https://pdgapi.lbl.gov/summaries/' + n + 'M' if False else 'https://pdgapi.lbl.gov/summaries/' + n, headers={'User-Agent': 'generic-client'})
            j = json.loads(urllib.request.urlopen(req, timeout=30).read())
            for p in j['summaries']['properties']:
                if p['pdgid'] == n + 'M' or (p['pdgid'].endswith('M') and p['description'].strip().endswith('MASS')):
                    v = p['pdg_values'][0]; out[k] = (v['value'], v.get('unit'), p['description'], v.get('type')); break
        except Exception as e:
            out[k] = ('error', str(e))
    try:
        req = urllib.request.Request('https://pdgapi.lbl.gov/summaries/Q007', headers={'User-Agent': 'generic-client'})
        j = json.loads(urllib.request.urlopen(req, timeout=30).read())
        for p in j['summaries']['properties']:
            if p['pdgid'] == 'Q007TP': out['t'] = (p['pdg_values'][0]['value'], 'GeV', p['description'], 'direct')
    except Exception as e:
        out['t'] = ('error', str(e))
    return out
def to_gev(v):
    val, unit = v[0], v[1]
    return float(val) * {'GeV': 1.0, 'MeV': 1e-3, 'keV': 1e-6}.get(unit, float('nan'))
def combos(nforms, nsign):
    perms = list(itertools.permutations(range(3)))
    signs = list(itertools.product((1, -1), repeat=nsign))
    return perms, np.array(signs, dtype=float)
def build_V(m, perms, signs):
    """m: list of arrays (e, d[, u]) of 3 masses; V[(perm, sign), form] = sign * sqrt(m_type[perm[q]]) ; forms ordered type-major, q = place"""
    rows = []
    for pm in perms:
        base = np.array([math.sqrt(mt[pm[q]]) for mt in m for q in range(3)])
        rows.append(signs[:, :len(base)] * base[None, :])
    return np.vstack(rows)
def residuals(V, Rm):
    num = np.abs(V @ Rm.T); den = np.abs(V) @ np.abs(Rm).T
    return num / np.where(den == 0, 1, den)
def part_A6(rel9):
    say("\n== A-6. GUIDE ONLY (written after the exact parts): the forced linear relations against signed square roots of measured masses")
    P = pdg_masses()
    say("  PDG values (service pdgapi.lbl.gov, summaries/<node>, plain GET):", {k: (v[0], v[1], v[3] if len(v) > 3 else '') for k, v in P.items()})
    RES["A6_pdg"] = {k: [str(x) for x in v] for k, v in P.items()}
    if any(v[0] == 'error' for v in P.values()):
        say("  fetch failed for some node; A-6 not done"); return
    g = {k: to_gev(v) for k, v in P.items()}
    me = [g['e'], g['mu'], g['tau']]; md = [g['d'], g['s'], g['b']]; mu_ = [g['u'], g['c'], g['t']]
    say("  masses in GeV: e, mu, tau =", me, "; d, s, b =", md, "; u, c, t =", mu_, "(light quark masses are MS-bar at 2 GeV, m_c, m_b at their own scales, m_t direct: scheme-dependent, a guide)")
    rng = np.random.default_rng(1874)
    # forms ordered e_0,e_1,e_2,d_0,d_1,d_2 ; R1 = e0 - e1 - d0 + d1 ; R2 = e1 - e2 - d1 + d2 (e_q - d_q independent of q)
    perms, signs6 = combos(6, 6)
    R6 = np.array([[1, -1, 0, -1, 1, 0], [0, 1, -1, 0, -1, 1]], dtype=float)
    V = build_V([me, md], perms, signs6); res = residuals(V, R6).max(axis=1)
    hits = int((res <= 0.10).sum())
    say("  (i) e_q - d_q the same for q = 0,1,2 (two relations): %d tests (6 assignments x 64 signs); best residual %.3f; hits at <= 0.10: %d" % (len(res), res.min(), hits))
    best = np.argsort(res)[:3]; say("      three best residuals:", [round(float(res[i]), 3) for i in best])
    nul = []
    lo = [min(m) for m in (me, md)]; hi = [max(m) for m in (me, md)]
    for _ in range(2000):
        rm = [np.exp(rng.uniform(math.log(lo[t]), math.log(hi[t]), 3)) for t in range(2)]
        nul.append(float((residuals(build_V(rm, perms, signs6), R6).max(axis=1) <= 0.10).any()))
    say("      null ensemble (2000 random log-uniform mass sets in the same decades): share with at least one of the 384 tests inside 0.10: %.3f" % np.mean(nul))
    RES["A6_i"] = dict(tests=len(res), best=float(res.min()), hits=hits, null_share=float(np.mean(nul)))
    # nine forms with the relations found in A-5
    if rel9:
        Rm = np.array(rel9, dtype=float)
        perms, signs9 = combos(9, 9)
        V9 = build_V([me, md, mu_], perms, signs9)
        res9 = residuals(V9, Rm).max(axis=1); h9 = int((res9 <= 0.10).sum())
        say("  (ii) all %d relations found among the nine forms (<= 4 terms each) at once: %d tests (6 x 512); best max-residual %.3f; hits at <= 0.10: %d" % (len(rel9), len(res9), res9.min(), h9))
        lo = [min(m) for m in (me, md, mu_)]; hi = [max(m) for m in (me, md, mu_)]
        nul = []
        for _ in range(300):
            rm = [np.exp(rng.uniform(math.log(lo[t]), math.log(hi[t]), 3)) for t in range(3)]
            nul.append(float((residuals(build_V(rm, perms, signs9), Rm).max(axis=1) <= 0.10).any()))
        say("      null ensemble (300 draws): share with at least one hit: %.3f" % np.mean(nul))
        RES["A6_ii"] = dict(tests=len(res9), best=float(res9.min()), hits=h9, null_share=float(np.mean(nul)), n_rel=len(rel9))
    # also Koide's own number for the leptons (signs all +): Q = sum m / (sum sqrt m)^2
    Q = sum(me) / sum(math.sqrt(x) for x in me) ** 2
    say("  Koide's Q for the measured charged leptons: %.6f (2/3 = 0.666667); A^2/c0^2 = 6Q - 2 = %.4f" % (Q, 6 * Q - 2))
    # what balance + the shared amplitude means for the measured s: A^2 = 2 c0^2 gives c0 and A
    s = [math.sqrt(x) for x in me]; c0 = sum(s) / 3; A2 = (2 / 3) * sum((x - c0) ** 2 for x in s)
    say("      measured: c0 = %.5f, A^2 = %.5f, A^2/c0^2 = %.4f" % (c0, A2, A2 / c0 ** 2))
    RES["koide_Q"] = Q

def main(parts):
    rel9 = None
    if 'A' in parts:
        part_A1(); tab = part_A2(); part_A3(tab)
        rows, names, rel6 = part_A5(tab)
        rel9 = [list(r_) for r_ in lin_rel_simple(rows, names)]
        part_B_decomp(); part_B_fams()
    if 'B' in parts: part_B()
    if 'C' in parts: part_C()
    if 'pdg' in parts:
        if rel9 is None:
            tab = part_A2.__call__() if False else None
            rows, names, rel6 = part_A5(None); rel9 = [list(r_) for r_ in lin_rel_simple(rows, names)]
        part_A6(rel9)
    say("\ntotal time %.0f s" % (time.time() - T0))
    (D / 'out.txt').write_text("\n".join(OUT) + "\n")
    (D / 'results.json').write_text(json.dumps(RES, indent=1, default=str))
if __name__ == '__main__':
    parts = [a for a in sys.argv[1:]] or ['A', 'B', 'C']
    main(parts)
