import sys; sys.dont_write_bytecode = True
#!/usr/bin/env python3
"""Run 1890: where the full turn's stretch points (E10..E13), as a boost, as a rate, Lehmer's charpoly, and the links' average.
Exact integers / sympy; mpmath 60 digits for eigenvectors.  Writes only inside sims/run1890.  No Lean.
Code for E_n, links n_j, the full turn is copied from sims/run1877/run.py (read, not executed); tau_j from sims/run1821/run.py."""
import sys, json, itertools, random, math, collections
sys.dont_write_bytecode = True
import numpy as np, sympy as sp, mpmath as mp
from fractions import Fraction as Fr
from pathlib import Path
from sympy.polys.matrices import DomainMatrix
D = Path(__file__).resolve().parent
mp.mp.dps = 60
OUT = []; RES = {}
def say(*a):
    s = " ".join(str(x) for x in a); print(s, flush=True); OUT.append(s)
X = sp.Symbol('x')
N10 = mp.mpf(10)

# ------------------------------------------------------------ lattice E_n (copied)
def cart(n):
    G = 2 * np.eye(n, dtype=np.int64)
    for a, b in [(1, 3), (3, 4), (2, 4)] + [(k, k + 1) for k in range(4, n)]: G[a - 1, b - 1] = G[b - 1, a - 1] = -1
    return G
def Sm(G, i):
    M = np.eye(len(G), dtype=np.int64); M[i - 1, :] -= G[i - 1]; return M
def wordM(G, ws):      # ws applied first to last
    M = np.eye(len(G), dtype=np.int64)
    for k in ws: M = Sm(G, k) @ M
    return M
def outward(n): return [4, 2, 3, 5, 1] + list(range(6, n + 1))
def bip_classes(n):
    G = cart(n); dist = {4: 0}; fr = [4]
    while fr:
        nx = []
        for u in fr:
            for v in range(1, n + 1):
                if v != u and G[u - 1, v - 1] == -1 and v not in dist: dist[v] = dist[u] + 1; nx.append(v)
        fr = nx
    return [k for k in range(1, n + 1) if dist[k] % 2 == 0], [k for k in range(1, n + 1) if dist[k] % 2 == 1]
def charpoly_int(M):
    dm = DomainMatrix.from_Matrix(sp.Matrix(M.tolist())).convert_to(sp.ZZ)
    return sp.Poly([int(c) for c in dm.charpoly()], X)
THETA = [2, 3, 4, 6, 5, 4, 3, 2]
def link(n, j):
    v = [0] * n
    for i in range(8): v[i] = -THETA[i]
    for k in range(9, 9 + j): v[k - 1] = -1
    return v
TAU = [[Fr(1, 2), 1, 1, Fr(3, 2), 1, 1, 0, 0], [Fr(1, 2), 1, 1, Fr(3, 2), 1, 1, 1, 0], [Fr(1, 2), 1, 1, Fr(3, 2), 1, 1, 1, 1],
       [Fr(-3, 2), -2, -3, Fr(-9, 2), -4, -3, -2, -1]]
BVEC = [3, 6, 8, 15, 10, 6, 3, 1]; OM4 = [10, 15, 20, 30, 24, 18, 12, 6]; WEYL = [46, 68, 91, 135, 110, 84, 57, 29]

def tomp(x):
    x = Fr(x); return mp.mpf(x.numerator) / mp.mpf(x.denominator)
class Lat:
    def __init__(s, n):
        s.n = n; s.L = n - 8; s.G = cart(n); s.C8 = s.G[:8, :8]
        cols = [[1 if i == k else 0 for i in range(n)] for k in range(8)] + [link(n, j) for j in range(1, n - 7)]
        s.P = sp.Matrix(cols).T; Pi = s.P.inv(); assert all(t == int(t) for t in Pi)
        s.Pi_int = np.array(Pi.tolist(), dtype=object); s.Pi = mp.matrix(Pi.tolist())
        Gs = (np.array(s.P.tolist(), dtype=np.int64).T @ s.G @ np.array(s.P.tolist(), dtype=np.int64))
        assert (Gs[:8, :8] == s.C8).all() and (Gs[:8, 8:] == 0).all() and (Gs[8:, 8:] == np.eye(s.L, dtype=np.int64) - np.ones((s.L, s.L), dtype=np.int64)).all()
        s.Gmp = mp.matrix(s.G.tolist()); s.C8mp = mp.matrix(s.C8.tolist())
    def ip(s, u, v): return (u.T * s.Gmp * v)[0]
    def split(s, v):
        z = s.Pi * v; return [z[i] for i in range(8)], [z[8 + j] for j in range(s.L)]
    def e8ip(s, e, f): return sum(s.C8[i, j] * e[i] * f[j] for i in range(8) for j in range(8) if s.C8[i, j] != 0)

def mpvec(l): return mp.matrix([tomp(x) for x in l])

# ---------------------------------------------------------------- tick W on E8, pieces by cyclotomic factor
def e8_pieces():
    G = cart(8); C = G
    c8 = wordM(G, outward(8))
    th = np.array(THETA, dtype=np.int64)
    Sth = np.eye(8, dtype=np.int64) - np.outer(th, C @ th)
    W = Sth @ c8
    I = np.eye(8, dtype=np.int64); P = W.copy(); k = 1
    while not (P == I).all(): P = P @ W; k += 1
    cp = charpoly_int(W); fl = sp.factor_list(cp.as_expr())[1]
    dims = {}; bases = {}
    for m in (1, 2, 3, 5, 6, 10, 15, 30):
        Phi = sp.Poly(sp.cyclotomic_poly(m, X), X); Ms = sp.Matrix(W.tolist()); A = sp.zeros(8, 8)
        for c in Phi.all_coeffs(): A = A * Ms + c * sp.eye(8)
        ns = A.nullspace()
        if ns: dims[m] = len(ns); bases[m] = ns
    return W, k, str(cp.as_expr()), [(str(f), e) for f, e in fl], dims, bases
def share_in(lat, e, B):
    Bm = mp.matrix([[tomp(Fr(int(sp.Rational(x).p), int(sp.Rational(x).q))) for x in col] for col in B]).T   # 8 x k
    A = Bm.T * lat.C8mp; ev = mp.matrix(e)
    r = A * ev; Gk = A * Bm
    return (r.T * mp.inverse(Gk) * r)[0]

# ---------------------------------------------------------------- eigen
def eig_pair(M, lat):
    A = mp.matrix(M.tolist())
    E, ER = mp.eig(A)
    idx = max(range(len(E)), key=lambda i: abs(E[i]))
    idn = min(range(len(E)), key=lambda i: abs(E[i]))
    def vec(i):
        v = ER[:, i]; k = max(range(len(v)), key=lambda t: abs(v[t])); v = v / v[k]
        assert max(abs(mp.im(t)) for t in v) < mp.mpf(10) ** -40, "eigenvector not real"
        return mp.matrix([mp.re(t) for t in v])
    return E, vec(idx), vec(idn), mp.re(E[idx]), mp.re(E[idn]), A

def analyse(lat, M, name, verbose=True, pieces=None, geom=False):
    n = lat.n; L = lat.L
    E, vp, vm, rho, rinv, A = eig_pair(M, lat)
    z0 = mp.matrix([[0]] * 1)  # unused
    res_p = max(abs(t) for t in (A * vp - rho * vp)); res_m = max(abs(t) for t in (A * vm - rinv * vm))
    # orient: link-time positive (S > 0)
    def orient(v):
        e, a = lat.split(v); S = sum(a)
        return v if S > 0 else -v
    vp = orient(vp); vm = orient(vm)
    npp = lat.ip(vp, vp); nmm = lat.ip(vm, vm); npm = lat.ip(vp, vm)
    vm = vm / (-npm) if npm < 0 else vm / (npm) * (1)   # normalise <v+,v-> = -1 if negative else +1 (sign reported)
    sgn = -1 if npm < 0 else +1
    vm = vm * 1; pm = lat.ip(vp, vm)
    # scale v+ so that the positive norm is 1 (invariant fractions only)
    e, a = lat.split(vp); S = sum(a)
    E2 = lat.e8ip(e, e); A2 = sum(t * t for t in a)
    time2 = -S * S * (L - 1) / L; space2 = A2 - S * S / L
    tot = E2 + time2 + space2
    d = dict(n=n, name=name, rho=rho, rho_inv=rinv, rho_inv_check=abs(rho * rinv - 1), resid_plus=res_p, resid_minus=res_m,
             null_plus=lat.ip(vp, vp), null_minus=lat.ip(vm, vm), pair=pm, sign_pair_raw=sgn,
             E8_sq=E2, link_space_sq=space2, link_time_sq=time2, sum_check=tot)
    # fractions of the positive norm P = E8 + space (= |time|)
    P = E2 + space2
    d['E8_share_of_positive'] = E2 / P; d['space_share_of_positive'] = space2 / P
    d['E8_over_link_form'] = E2 / (-(time2 + space2))       # E8 part vs |link part in the form|: should be 1
    # tau span
    tg = mp.matrix([[lat.e8ip([tomp(x) for x in TAU[i]], [tomp(x) for x in TAU[j]]) for j in range(4)] for i in range(4)])
    d['tau_gram'] = [[str(tg[i, j]) for j in range(4)] for i in range(4)]
    taus = [[tomp(x) for x in t] for t in TAU]
    c = mp.matrix([lat.e8ip(taus[i], e) for i in range(4)])
    tau_sh = (c.T * mp.inverse(tg) * c)[0]
    d['tau_share_of_E8'] = tau_sh / E2; d['tau_share_of_positive'] = tau_sh / P
    d['rest_share_of_positive'] = (E2 - tau_sh) / P
    d['link_coords_a'] = [a_ / sum(a) for a_ in a]
    d['a_ratios'] = [a[j + 1] / a[j] for j in range(L - 1)]
    # pairings with named E8 vectors (cos in the E8 metric with the E8 part e)
    pr = {}
    for nm, vec in [('b', BVEC), ('theta', THETA), ('omega4', OM4), ('weyl', WEYL)] + [(f'tau_{i+1}', TAU[i]) for i in range(4)]:
        w = [tomp(x) for x in vec]; ww = lat.e8ip(w, w); ew = lat.e8ip(e, w)
        pr[nm] = dict(norm2=ww, pairing_scaled=ew / mp.sqrt(E2 * ww) if ww > 0 else None, share_of_E8=(ew * ew / (E2 * ww)) if ww > 0 else None)
    d['pairings'] = pr
    if pieces is not None:
        W, k, cp, fl, dims, bases = pieces
        sh = {}
        for m in bases: sh[m] = share_in(lat, e, bases[m]) / E2
        d['tick_pieces_share_of_E8'] = {m: sh[m] for m in sh}
    if geom and L == 4:
        ap = [a[j] - S / L for j in range(L)]; nrm = mp.sqrt(sum(t * t for t in ap))
        diag = [abs(ap[j]) / (nrm * mp.sqrt(mp.mpf(3) / 4)) for j in range(4)]
        axes = [abs(ap[0] + ap[1] - ap[2] - ap[3]) / (2 * nrm), abs(ap[0] - ap[1] + ap[2] - ap[3]) / (2 * nrm), abs(ap[0] - ap[1] - ap[2] + ap[3]) / (2 * nrm)]
        d['cos_diagonals'] = diag; d['cos_axes'] = axes
        d['space_unit_vector_in_tetra_coords'] = [t / nrm for t in ap]
    return d, E, vp, vm, rho

def fmt(x, k=12): return mp.nstr(x, k)

def run_part1():
    say("=" * 74); say("PART 1. v_+ and v_- of the full turn C_n (outward order), n = 10..13; parts in E8 and in the links")
    pieces = e8_pieces()
    W, k, cp, fl, dims, bases = pieces
    say(f"tick W = s_theta c8 on E8: order {k}; charpoly {cp} = {fl}; dims of the pieces ker Phi_m(W): {dims}")
    RES['tick'] = dict(order=k, charpoly=cp, dims=dims)
    out = {}
    for n in (10, 11, 12, 13):
        lat = Lat(n); M = wordM(lat.G, outward(n))
        assert (M.T @ lat.G @ M == lat.G).all()
        d, E, vp, vm, rho = analyse(lat, M, 'outward', pieces=pieces, geom=True)
        say(f"-- E{n}: rho = {fmt(rho, 25)}; 1/rho check {fmt(d['rho_inv_check'], 3)}; residuals |Mv - lam v|: v+ {fmt(d['resid_plus'], 3)}, v- {fmt(d['resid_minus'], 3)}")
        say(f"   <v+,v+> = {fmt(d['null_plus'], 3)}, <v-,v-> = {fmt(d['null_minus'], 3)}, <v+,v-> (v- normalised) = {fmt(d['pair'], 6)}; raw sign of <v+,v-> with both link-time positive: {d['sign_pair_raw']}")
        say(f"   exactness of the link run: max |a_(j+1) - rho a_j| over j = 1..{lat.L-1} for v+ with a_1 = 1: {fmt(max(abs(d['link_coords_a'][j+1] - rho * d['link_coords_a'][j]) for j in range(lat.L - 1)), 3)}")
        say(f"   v+ in basis (E8 | links): E8 part^2 = {fmt(d['E8_sq'])}, link SPACE part^2 = {fmt(d['link_space_sq'])}, link TIME part^2 = {fmt(d['link_time_sq'])}; sum {fmt(d['sum_check'], 3)}")
        say(f"   E8 part^2 / |link part^2 in the form| = {fmt(d['E8_over_link_form'], 20)}   (1 = equal and opposite)")
        say(f"   shares of the POSITIVE norm (E8 + link space = |link time|): E8 {fmt(d['E8_share_of_positive'], 6)}, link space {fmt(d['space_share_of_positive'], 6)}; of which on tau_1..4: {fmt(d['tau_share_of_positive'], 6)}, rest of E8: {fmt(d['rest_share_of_positive'], 6)}; tau share of the E8 part alone: {fmt(d['tau_share_of_E8'], 6)}")
        say(f"   link coordinates of v+ (normalised to sum 1): {[fmt(t, 8) for t in d['link_coords_a']]}; successive ratios {[fmt(t, 8) for t in d['a_ratios']]}")
        if 'cos_axes' in d:
            say(f"   E12 space part: |cos| with the 4 body diagonals {[fmt(t, 6) for t in d['cos_diagonals']]}; with the 3 cube axes {[fmt(t, 6) for t in d['cos_axes']]}")
        say(f"   pairings of the E8 part e (cos; share of |e|^2 on that direction): " + "; ".join(f"{k_} {fmt(v['pairing_scaled'], 5)} ({fmt(v['share_of_E8'], 4)})" for k_, v in d['pairings'].items()))
        say(f"   shares of |e|^2 on the tick's pieces ker Phi_m(W): " + ", ".join(f"Phi{m}: {fmt(v, 5)}" for m, v in d['tick_pieces_share_of_E8'].items()) + f" (sum {fmt(sum(d['tick_pieces_share_of_E8'].values()), 12)})")
        # v- too
        e_m, a_m = lat.split(vm); Em = lat.e8ip(e_m, e_m); Sm_ = sum(a_m); sm = sum(t * t for t in a_m) - Sm_ ** 2 / lat.L; tm = -Sm_ ** 2 * (lat.L - 1) / lat.L
        say(f"   v-: E8^2 {fmt(Em)}, space^2 {fmt(sm)}, time^2 {fmt(tm)}; E8 share of positive {fmt(Em / (Em + sm), 6)}, space share {fmt(sm / (Em + sm), 6)}")
        out[n] = dict(rho=str(rho), E8_share_pos=str(d['E8_share_of_positive']), space_share_pos=str(d['space_share_of_positive']), tau_share_pos=str(d['tau_share_of_positive']),
                      equal_opposite=str(d['E8_over_link_form']), pair=str(d['pair']), null_plus=str(d['null_plus']),
                      cos_axes=[str(t) for t in d.get('cos_axes', [])], cos_diag=[str(t) for t in d.get('cos_diagonals', [])], pieces={str(m): str(v) for m, v in d['tick_pieces_share_of_E8'].items()},
                      resid=str(max(d['resid_plus'], d['resid_minus'])))
    RES['part1'] = out

    say("-- order dependence at E12 and E10 (every order of the 12 / 10 reflections is conjugate in the tree): the invariant shares and the changing ones")
    rnd = random.Random(1890)
    for n in (10, 12):
        lat = Lat(n); rows = []
        orders = [('outward', outward(n)), ('inward', list(reversed(outward(n))))]
        Aset, Bset = bip_classes(n); orders.append(('bipartite', Aset + Bset))
        for t in range(9):
            o = list(range(1, n + 1)); rnd.shuffle(o); orders.append((f'random{t}', o))
        for nm, o in orders:
            M = wordM(lat.G, o); d, *_ = analyse(lat, M, nm, pieces=pieces, geom=(n == 12))
            rows.append((nm, d))
            say(f"   E{n} {nm:10s} rho {fmt(d['rho'], 12)} | E8/link equal-opposite {fmt(d['E8_over_link_form'], 12)} | E8 share of pos {fmt(d['E8_share_of_positive'], 6)} | tau share of pos {fmt(d['tau_share_of_positive'], 6)} | tau share of E8 {fmt(d['tau_share_of_E8'], 6)}" + (f" | |cos| axes {[fmt(t, 4) for t in d['cos_axes']]} diag {[fmt(t, 4) for t in d['cos_diagonals']]}" if n == 12 else ""))
        RES[f'orders_E{n}'] = [dict(order=nm, tau_share_pos=str(d['tau_share_of_positive']), E8_share_pos=str(d['E8_share_of_positive']), rho=str(d['rho']),
                                    cos_axes=[str(t) for t in d.get('cos_axes', [])], cos_diag=[str(t) for t in d.get('cos_diagonals', [])]) for nm, d in rows]

def run_part2():
    say("=" * 74); say("PART 2. The stretch as a boost; the five rotations; the link coordinate of a root")
    out = {}
    for n in (10, 11, 12, 13):
        lat = Lat(n); M = wordM(lat.G, outward(n))
        cp = charpoly_int(M); fl = sp.factor_list(cp.as_expr())
        E, vp, vm, rhoE, rinv, A = eig_pair(M, lat)
        rho = rhoE; eta = mp.log(rho); beta = mp.tanh(eta)
        say(f"-- E{n}: charpoly factors: {[(str(f), e) for f, e in fl[1]]}")
        say(f"   rapidity ln rho = {fmt(eta, 20)}; velocity tanh(ln rho) = (rho^2-1)/(rho^2+1) = {fmt(beta, 20)} (check {fmt(abs(beta - (rho**2 - 1) / (rho**2 + 1)), 3)}); Lorentz factor cosh = {fmt(mp.cosh(eta), 12)}; doubling of v+ in {fmt(mp.log(2) / eta, 8)} turns")
        ang = []
        for ev in E:
            if abs(abs(ev) - 1) < mp.mpf(10) ** -30 and mp.im(ev) > mp.mpf(10) ** -30:
                t = mp.arg(ev) / (2 * mp.pi); ident = None
                for m in range(1, 61):
                    if abs(t * m - mp.nint(t * m)) < mp.mpf(10) ** -30: ident = f"{int(mp.nint(t * m))}/{m}"; break
                ang.append((t, ident))
        ang.sort(key=lambda x: x[0])
        say(f"   rotation pairs on the unit circle (angle as a fraction of a turn; exact if cyclotomic): " + ", ".join(f"{fmt(t, 15)} [{i if i else 'irrational: Salem factor'}]" for t, i in ang))
        real_on = [fmt(mp.re(ev), 6) for ev in E if abs(mp.im(ev)) < mp.mpf(10) ** -30 and abs(abs(ev) - 1) < mp.mpf(10) ** -30]
        say(f"   unit-circle eigenvalues that are real: {real_on}; P_n(1) = {int(cp.eval(1))} (an eigenvalue 1 exists iff 0); fixed vectors: none unless that is 0")
        out[n] = dict(rapidity=str(eta), velocity=str(beta), angles=[(str(t), i) for t, i in ang], cyclotomic=[(str(f), e) for f, e in fl[1]])
        if n in (10, 12):
            # roots of E8 and orbits (exact ints)
            R = e8_roots()
            Mo = np.array(M.tolist(), dtype=object); Pi = lat.Pi_int
            vpn = vp; e_p, a_p = lat.split(vp); e_m, a_m = lat.split(vm)
            # first-turn link part and the tick's bit g
            G = lat.G
            c8 = wordM(G, outward(8)); th = np.array(THETA, dtype=np.int64)
            T1 = wordM(G, outward(9)) if n >= 9 else None
            bits = collections.Counter(); lk1 = collections.Counter()
            for r in R:
                x = np.array(list(r) + [0] * (n - 8), dtype=object)
                y = Mo.dot(x); z = Pi.dot(y); lk = tuple(int(t) for t in z[8:])
                lk1[lk] += 1
                y9 = np.array(T1.tolist(), dtype=object).dot(x); z9 = Pi.dot(y9); bits[tuple(int(t) for t in z9[8:])] += 1
            say(f"   E{n}: link part after ONE turn over the 240 roots of E8: {dict(sorted(lk1.items()))}")
            say(f"   E{n}: link part after the nine-reflection tick T_1 alone (the bit g on n_1): {dict(sorted(bits.items()))}")
            # growth
            pred_err = []; cplus = []; slope_rows = []
            vplink = [a_ for a_ in a_p]
            T = 60
            for r in R:
                x = np.array(list(r) + [0] * (n - 8), dtype=object); xs = [x]
                for t in range(T): xs.append(Mo.dot(xs[-1]))
                z = Pi.dot(xs[T]); lt = [int(t) for t in z[8:]]
                rr = mpvec(list(r) + [0] * (n - 8))
                cp_ = lat.ip(rr, vm) / lat.ip(vp, vm)
                cplus.append(abs(cp_))
                pred = [cp_ * rho ** T * a_ for a_ in a_p]
                err = max(abs(mp.mpf(lt[j]) - pred[j]) for j in range(lat.L)) / max(abs(mp.mpf(t)) for t in lt)
                pred_err.append(err)
                # fit slope of ln of link-coordinate magnitude
                y1 = mp.log(max(abs(int(t)) for t in Pi.dot(xs[50])[8:])); y2 = mp.log(max(abs(int(t)) for t in Pi.dot(xs[60])[8:]))
                slope_rows.append((y2 - y1) / 10)
            say(f"   E{n}: |c_+| = |<r,v_->/<v_+,v_->| over the 240 roots: min {fmt(min(cplus), 8)}, max {fmt(max(cplus), 8)}; roots with c_+ = 0 (< 1e-30): {sum(1 for c in cplus if c < mp.mpf(10) ** -30)}")
            say(f"   E{n}: link part at t = 60 vs c_+ rho^60 (link part of v_+): max relative error {fmt(max(pred_err), 4)}; growth rate of the max link coordinate t = 50..60: min {fmt(min(slope_rows), 10)}, max {fmt(max(slope_rows), 10)}; ln rho = {fmt(eta, 10)}")
            out[n].update(cplus_min=str(min(cplus)), cplus_max=str(max(cplus)), zero_roots=int(sum(1 for c in cplus if c < mp.mpf(10) ** -30)),
                          link_pred_err=str(max(pred_err)), link_rate_min=str(min(slope_rows)), link_rate_max=str(max(slope_rows)),
                          first_turn_links={str(k): v for k, v in lk1.items()}, tick_bits={str(k): v for k, v in bits.items()})
    RES['part2'] = out

def e8_roots():
    G = cart(8); roots = {tuple(1 if i == k else 0 for i in range(8)) for k in range(8)}; fr = list(roots)
    while fr:
        nx = []
        for r in fr:
            rv = np.array(r)
            for i in range(8):
                s = list(rv - (G[i] @ rv) * np.eye(8, dtype=np.int64)[i]); s = tuple(int(t) for t in s)
                if s not in roots: roots.add(s); nx.append(s)
        fr = nx
    assert len(roots) == 240
    return sorted(roots)

def run_part3():
    say("=" * 74); say("PART 3. Growth of the orbit (max |coordinate|) under C_n and C_n^-1; the Lehmer comparison; the billiard's number")
    out = {}
    R = e8_roots()
    for n in (10, 11, 12, 13):
        lat = Lat(n); o = outward(n)
        M = wordM(lat.G, o); Mi = wordM(lat.G, list(reversed(o)))
        assert (M @ Mi == np.eye(n, dtype=np.int64)).all()
        rho = mp.findroot(lambda x: sp.lambdify(X, charpoly_int(M).as_expr(), 'mpmath')(x), mp.mpf(1.2) if n > 10 else mp.mpf(1.17))
        # take the real root > 1 of the Salem factor via numeric eigenvalue
        E = np.linalg.eigvals(M.astype(float)); rho = mp.mpf(float(max(abs(E))))
        res = {}
        for nm, MM in (('C', M), ('C^-1', Mi)):
            Mo = np.array(MM.tolist(), dtype=object); sl = []; distinct_ok = True
            for r in R:
                x = np.array(list(r) + [0] * (n - 8), dtype=object); seen = {tuple(x)}; vals = []
                for t in range(61):
                    vals.append(max(abs(int(c)) for c in x)); x = Mo.dot(x)
                    if t < 60:
                        if tuple(x) in seen: distinct_ok = False
                        seen.add(tuple(x))
                sl.append((mp.log(vals[60]) - mp.log(vals[30])) / 30)
            res[nm] = (float(min(sl)), float(max(sl)), distinct_ok)
        say(f"-- E{n}: ln rho = {fmt(mp.log(rho), 10)}; fitted growth of max|coord| t = 30..60 over the 240 roots: C: min {res['C'][0]:.8f} max {res['C'][1]:.8f}; C^-1: min {res['C^-1'][0]:.8f} max {res['C^-1'][1]:.8f}; all 61 orbit points distinct: {res['C'][2]}, {res['C^-1'][2]}")
        out[n] = dict(ln_rho=str(mp.log(rho)), C=res['C'], Cinv=res['C^-1'])
    RES['part3'] = out
    lr10 = mp.log(mp.mpf(RES['part3'][10]['ln_rho']).__class__(1)) if False else None
    ln10 = mp.mpf(RES['part3'][10]['ln_rho'])
    say(f"E10: ln rho_10 = {fmt(ln10, 10)} per turn of ten reflections = {fmt(ln10 / 10, 8)} per reflection; CRY-341: lambda_billiard 0.016082 per bounce (8 transverse Klein-chart exponents, longitudinal 2x), exact W^-1000 Jacobian [2 ln mu/10, ln mu/10 x8], ratio 0.016082/{fmt(ln10 / 10, 6)} = {fmt(mp.mpf('0.016082') / (ln10 / 10), 6)}")
    say("   reading (by hand, from CRY-341 and CRY-361): what was measured there is a per-bounce Lyapunov exponent (growth of the transverse separation of nearby rays in the Klein chart), 8 of them; the Pesin/entropy rate per bounce is their sum 8 x 0.01598 = 0.1277; so ln rho_10/10 is the rapidity of ONE of those exponents, and the entropy per bounce is eight times it (against ln gamma_E10 = 0.12934). Like with like only for one exponent, not for an entropy.")
    # height counts of positive real roots of E10 (power law?)
    G = cart(10); lat = Lat(10)
    simple = [tuple(1 if i == k else 0 for i in range(10)) for k in range(10)]
    seen = set(simple); layer = list(simple); counts = {1: 10}; Hmax = 11
    byh = collections.defaultdict(list)
    for s in simple: byh[1].append(s)
    for h in range(1, Hmax):
        for r in byh[h]:
            rv = np.array(r, dtype=np.int64); pair = G @ rv
            for i in range(10):
                if pair[i] < 0:
                    s = rv.copy(); s[i] -= pair[i]; s = tuple(int(t) for t in s)
                    if s not in seen: seen.add(s); byh[sum(s)].append(s)
    cum = {}; tot = 0
    for h in range(1, Hmax + 1): tot += len(byh[h]); cum[h] = tot
    say(f"E10 positive real roots by height (all roots with height <= h, h = 1..{Hmax}): {cum}; successive ratios {[round(cum[h + 1] / cum[h], 3) for h in range(1, Hmax)]}")
    RES['E10_root_counts_by_height'] = cum

def run_part4():
    say("=" * 74); say("PART 4. Lehmer's polynomial against the exact characteristic polynomial of E10's full turn (computation by sympy; not a Lean proof)")
    lehmer = sp.Poly(X**10 + X**9 - X**7 - X**6 - X**5 - X**4 - X**3 + X + 1, X)
    say("Lehmer's polynomial (from memory): x^10 + x^9 - x^7 - x^6 - x^5 - x^4 - x^3 + x + 1; coefficients", lehmer.all_coeffs())
    G = cart(10); rnd = random.Random(7); out = {}
    orders = [('outward', outward(10)), ('inward', list(reversed(outward(10))))]
    Aset, Bset = bip_classes(10); orders += [('bipartite A then B', Aset + Bset), ('bipartite B then A', Bset + Aset)]
    for t in range(4):
        o = list(range(1, 11)); rnd.shuffle(o); orders.append((f'random {o}', o))
    for nm, o in orders:
        M = wordM(G, o); cp = charpoly_int(M)
        eq = (cp == lehmer)
        diff = [int(a - b) for a, b in zip(cp.all_coeffs(), lehmer.all_coeffs())]
        say(f"   {nm}: charpoly coefficients {cp.all_coeffs()}; equals Lehmer's coefficient by coefficient: {eq}; difference {diff}")
        out[nm] = dict(coeffs=[int(c) for c in cp.all_coeffs()], equal=bool(eq))
    cp = charpoly_int(wordM(G, outward(10)))
    f = sp.factor_list(cp.as_expr()); say(f"   factorisation over Z: {f}")
    say(f"   irreducible over Q: {len(f[1]) == 1 and f[1][0][1] == 1}; real roots: {sp.Poly(cp, X).count_roots()} in all; roots outside the unit circle: ", [str(r) for r in sp.Poly(cp, X).nroots(n=20) if abs(r) > 1 + 1e-12], "; cyclotomic factor check (any Phi_m, m <= 400 dividing):", any(sp.Poly(sp.cyclotomic_poly(m, X), X).rem(cp) == 0 for m in range(1, 400) if sp.totient(m) <= 10))
    # closed form for n = 10..13
    cf = {}
    for n in (10, 11, 12, 13):
        G_ = cart(n); P = charpoly_int(wordM(G_, outward(n)))
        num = sp.Poly(X**(n - 2) * (X**3 - X - 1) + (X**3 + X**2 - 1), X); q, r = sp.div(num, sp.Poly(X - 1, X))
        cf[n] = bool(r.is_zero and q == P)
    say("   closed form (x-1)P_n = x^(n-2)(x^3 - x - 1) + (x^3 + x^2 - 1) holds for n = 10..13:", cf)
    RES['part4'] = dict(orders=out, closed_form=cf, lehmer=[int(c) for c in lehmer.all_coeffs()])

def refl_root_matrix(G, beta):
    b = np.array(beta, dtype=np.int64); return np.eye(len(G), dtype=np.int64) - np.outer(b, b @ G)

def run_part5():
    say("=" * 74); say("PART 5. The four ticks T_j, the link cycle K, and averages over the links' symmetry (E12)")
    n = 12; lat = Lat(n); G = lat.G
    c8 = wordM(G, outward(8)); th = np.array(THETA + [0] * 4, dtype=np.int64)
    Tj = []
    for j in range(1, 5):
        beta = -np.array(link(n, j), dtype=np.int64) - th
        assert (beta @ G @ beta) == 2
        Tj.append(refl_root_matrix(G, beta) @ c8)
    T1_ref = wordM(G, outward(9))
    K = Sm(G, 12) @ Sm(G, 11) @ Sm(G, 10)
    C = wordM(G, outward(12))
    say("T_1 equals the nine-reflection tick (outward 4,2,3,5,1,6,7,8,9):", bool((Tj[0] == T1_ref).all()), "; K T_1 equals the outward twelve-turn:", bool((K @ Tj[0] == C).all()))
    mp_ = np.linalg.matrix_power
    say("(K T_1)^4 = T_1 T_2 T_3 T_4:", bool((mp_(K @ Tj[0], 4) == Tj[0] @ Tj[1] @ Tj[2] @ Tj[3]).all()), "; T_4 T_3 T_2 T_1 equal too:", bool((mp_(K @ Tj[0], 4) == Tj[3] @ Tj[2] @ Tj[1] @ Tj[0]).all()))
    def spec(M):
        E = np.linalg.eigvals(M.astype(float)); a = np.abs(E)
        return float(a.max()), int((a > 1 + 1e-8).sum()), int((a < 1 - 1e-8).sum())
    out = {}
    say(f"spectral radius, #eigenvalues off the circle outside / inside: C = K T_1: {spec(C)}; C^4: {spec(mp_(C, 4))}; rho^4 = {max(abs(np.linalg.eigvals(C.astype(float))))**4:.8f}")
    Aj = [K @ T for T in Tj]
    for j in range(4): say(f"   A_{j+1} = K T_{j+1}: {spec(Aj[j])}; same charpoly as C: {charpoly_int(Aj[j]) == charpoly_int(C)}")
    for nm, M in [('A_4 A_3 A_2 A_1', Aj[3] @ Aj[2] @ Aj[1] @ Aj[0]), ('A_1 A_2 A_3 A_4', Aj[0] @ Aj[1] @ Aj[2] @ Aj[3]), ('T_1 T_2 T_3 T_4', Tj[0] @ Tj[1] @ Tj[2] @ Tj[3]),
                  ('T_1 T_3 T_2 T_4', Tj[0] @ Tj[2] @ Tj[1] @ Tj[3])]:
        assert (M.T @ G @ M == G).all()
        say(f"   {nm}: spectral radius {spec(M)[0]:.6f}, #outside {spec(M)[1]}, #inside {spec(M)[2]}")
        out[nm] = spec(M)
    say("   (by hand: every isometry of a form of signature (11,1) has at most one eigenvalue outside the unit circle, so ONE expanding direction for any product of the ticks' turns; the count above confirms)")
    # the 24 link permutations: matrices that fix E8 and permute n_j
    Pm = np.array(lat.P.tolist(), dtype=object); Pi = lat.Pi_int
    perms = list(itertools.permutations(range(4)))
    conj = []
    for p in perms:
        Q = np.eye(12, dtype=object)
        for j in range(4):
            Q[8:, 8 + j] = 0
        for j in range(4): Q[8 + p[j], 8 + j] = 1
        Pmat = Pm.dot(Q).dot(Pi)      # in root coordinates
        Pint = np.array([[int(t) for t in row] for row in Pmat], dtype=np.int64)
        assert (Pint.T @ G @ Pint == G).all()
        conj.append(Pint)
    Cs = [Pq @ C @ np.rint(np.linalg.inv(Pq.astype(float))).astype(np.int64) for Pq in conj]
    # exact mean
    Q_ = sp.Matrix(sum(np.array(c, dtype=object) for c in Cs).tolist()) / 24
    ev = np.linalg.eigvals(np.array(Q_.tolist(), dtype=float)); ab = np.abs(ev)
    say(f"   mean of the 24 link-permuted copies of C (a linear average, not an isometry): spectral radius {ab.max():.6f} (rho = {float(max(abs(np.linalg.eigvals(C.astype(float))))):.6f}); eigenvalues outside the unit circle: {int((ab > 1 + 1e-8).sum())}; the three largest |eig|: {sorted(ab)[::-1][:3]}")
    out['mean24'] = dict(radius=float(ab.max()), outside=int((ab > 1 + 1e-8).sum()))
    # mean of the four A_j and of the four cyclic conjugates by K
    Qa = sum(a_.astype(float) for a_ in Aj) / 4; eva = np.abs(np.linalg.eigvals(Qa))
    say(f"   mean of A_1..A_4 (A_j = K T_j): spectral radius {eva.max():.6f}; outside the circle: {int((eva > 1 + 1e-8).sum())}")
    out['meanA'] = dict(radius=float(eva.max()), outside=int((eva > 1 + 1e-8).sum()))
    # eigenvectors v+ of the 24 conjugates, their space and time parts
    E, vp, vm, rho, rinv, A = eig_pair(C, lat)
    e0, a0 = lat.split(vp); S0 = sum(a0)
    sumspace = [mp.mpf(0)] * 4; sumtime = mp.mpf(0); sume = [mp.mpf(0)] * 8
    for Pq in conj:
        v = mp.matrix(Pq.tolist()) * vp; e_, a_ = lat.split(v)
        S = sum(a_)
        for j in range(4): sumspace[j] += a_[j] - S / 4
        sumtime += S
        for i in range(8): sume[i] += e_[i]
    say(f"   sum over the 24 copies sigma v_+ : space part (coordinates a_j - S/4) {[fmt(t, 3) for t in sumspace]}; time part S = {fmt(sumtime, 8)} (24 S_0 = {fmt(24 * S0, 8)}); E8 part unchanged by construction: {[fmt(t / 24 - e0[i], 3) for i, t in enumerate(sume)][:3]} ...")
    out['space_avg_zero'] = max(abs(t) for t in sumspace) < mp.mpf(10) ** -40
    # product of the four K-conjugates of C
    Kp = [mp_(K, m) for m in range(4)]
    Ccj = [Km @ C @ np.rint(np.linalg.inv(Km.astype(float))).astype(np.int64) for Km in Kp]
    Pr = Ccj[3] @ Ccj[2] @ Ccj[1] @ Ccj[0]
    def growth(M, ks=(1, 100, 1000)):
        Mo = np.array(M.tolist(), dtype=object); x = np.eye(12, dtype=object); outg = {}
        Pk = np.eye(12, dtype=object); k = 0
        for kk in ks:
            while k < kk: Pk = Mo.dot(Pk); k += 1
            outg[kk] = max(abs(int(t)) for t in Pk.flatten())
        return outg
    Pr2 = Aj[0] @ Aj[1] @ Aj[2] @ Aj[3]
    say(f"   charpoly of A_1 A_2 A_3 A_4: {sp.factor_list(charpoly_int(Pr2).as_expr())}; max |entry| of its k-th power at k = 1, 100, 1000: {growth(Pr2)} (bounded: elliptic; ~k or k^2: parabolic; exponential: hyperbolic)")
    say(f"   product of the four K-conjugates K^m C K^-m (m = 0..3, in order): spectral radius {spec(Pr)[0]:.6f}, #outside {spec(Pr)[1]}; C^4 radius {spec(mp_(C,4))[0]:.6f}")
    say(f"   charpoly of the K-conjugates' product: {sp.factor_list(charpoly_int(Ccj[3] @ Ccj[2] @ Ccj[1] @ Ccj[0]).as_expr())}; max |entry| of its k-th power at k = 1, 100, 1000: {growth(Ccj[3] @ Ccj[2] @ Ccj[1] @ Ccj[0])}")
    RES['part5'] = {k: v for k, v in out.items()}

if __name__ == '__main__':
    stage = sys.argv[1:] or ['1', '2', '3', '4', '5']
    if '1' in stage: run_part1()
    if '4' in stage: run_part4()
    if '2' in stage: run_part2()
    if '3' in stage: run_part3()
    if '5' in stage: run_part5()
    (D / 'out.txt').write_text("\n".join(OUT) + "\n")
    (D / 'results.json').write_text(json.dumps(RES, indent=1, default=str))
