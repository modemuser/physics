"""Run 1780 part B: the family table from side amounts.  sympy for the exact first-order algebra,
mpmath (30 digits) for the full diagonalisations and the inverse solves.

Measured mixing values typed FROM MEMORY: a GUIDE only.  Output familyB_output.txt, familyB.json.
Sides (12), (23), (13) are the edges (0,1), (1,2), (2,0) of CRY-664's fixed cyclic order.
"""
import sys, json, random
import mpmath as mp
import sympy as sp
mp.mp.dps = 20
import os
PART = os.environ.get('PART', 'all')
out = []; OUT = {}
def say(*a):
    s = " ".join(str(x) for x in a); print(s); sys.stdout.flush(); out.append(s)

G = dict(Vus=0.225, Vcb=0.041, Vub=0.0037, J=3.0e-5)       # guide, from memory
EDGE_OF_SIDE = {(1, 2): 0, (2, 3): 1, (1, 3): 2}            # side -> edge b = (b, b+1 mod 3)

# ======================= exact first-order algebra (sympy)
s_, d_ = sp.symbols('s delta', positive=True)
u = sp.exp(sp.I*d_); ub = sp.exp(-sp.I*d_)
w = sp.exp(2*sp.pi*sp.I/3)
eta = sp.symbols('eta0:3'); etab = sp.symbols('etab0:3')   # eta_b and its conjugate as independent symbols
def E(i, j):
    m = sp.zeros(3, 3); m[i, j] = 1; return m
X = sp.zeros(3, 3)
for b in range(3):
    X += s_*(ub*eta[b]*E(b, (b+1) % 3) + u*etab[b]*E((b+1) % 3, b))
v = [sp.Matrix([w**(n*a) for a in range(3)])/sp.sqrt(3) for n in range(3)]
def vdag(n): return sp.Matrix([[sp.conjugate(w**(n*a)) for a in range(3)]])/sp.sqrt(3)
ok = True
for m in range(3):
    for n in range(3):
        if m == n: continue
        XF = sp.simplify((vdag(m)*X*v[n])[0, 0])
        k = (n - m) % 3
        hat = sum(eta[b]*w**(k*b) for b in range(3))/3
        til = sum(etab[b]*w**(k*b) for b in range(3))/3
        guess = s_*(ub*w**n*hat + u*w**(-m)*til)
        diff = sp.simplify(sp.expand(XF - guess).rewrite(sp.exp))
        ok = ok and diff == 0
say("PB2 exact (sympy): X_F(m,n) = s [ conj(u) w^n etahat(n-m) + u w^-m etatilde(n-m) ],"
    " etahat(k) = (1/3) sum_b eta_b w^{kb}, etatilde(k) = (1/3) sum_b conj(eta_b) w^{kb}:", ok)
# for real eta: etatilde = etahat, X_F(m,n) = s (conj(u) w^n + u w^-m) etahat(n-m);  |.| = 2 s |cos(delta - pi(m+n)/3)| |etahat|
# mass order for 0 < delta < pi/3: lightest = mode 1, middle = mode 2, heaviest = mode 0 (run 1778)
A_ = sp.symbols('A', positive=True)
# slip fixed: with P e_a = e_{a+1} and v_n = (w^{na}), P v_n = w^{-n} v_n, so sigma_n = 1 + A cos(delta - 2 pi n/3);
# for 0 < delta < pi/3: heaviest = mode 0, middle = mode 1, lightest = mode 2
sig = lambda n: 1 + A_*sp.cos(d_ - 2*sp.pi*n/3)
def ratio_real(m, n):
    return sp.Abs(sp.cos(d_ - sp.pi*(m + n)/3))/sp.Abs(sig(n) - sig(m))
r_us = ratio_real(2, 1); r_cb = ratio_real(1, 0); r_ub = ratio_real(2, 0)
for dv, lab in [(sp.Rational(2, 9), 'delta = 2/9'), (sp.Rational(1, 10), 'delta = 1/10'), (sp.Rational(11, 100), 'delta = 0.11')]:
    a = float((r_cb/r_us).subs({d_: dv, A_: sp.sqrt(2)})); b = float((r_ub/r_us).subs({d_: dv, A_: sp.sqrt(2)}))
    say(f"  real side amounts, one common circulant, {lab}: first-order |V_cb|/|V_us| = {a:.5f}, |V_ub|/|V_us| = {b:.5f}"
        "  (independent of the amounts; guide 0.182, 0.0164)")
cl_cb = sp.simplify(sp.trigsimp((r_cb/r_us)))
say("  closed form: |V_cb|/|V_us| = tan(delta) cot(pi/3 - delta), |V_ub|/|V_us| = tan(delta) cot(pi/3 + delta)")
for dv in (sp.Rational(2, 9),):
    c1 = sp.tan(dv)*sp.cot(sp.pi/3 - dv)
    c2 = sp.tan(dv)*sp.cot(sp.pi/3 + dv)
    say("   check closed forms at 2/9:", float(c1), float(c2), "; exact first-order ratios from the formula:", float((r_cb/r_us).subs({d_: dv, A_: sp.sqrt(2)})), float((r_ub/r_us).subs({d_: dv, A_: sp.sqrt(2)})))
OUT['PB2_ok'] = ok

# ======================= numerics
I3 = mp.eye(3)
def Emp(i, j):
    m = mp.matrix(3, 3); m[i, j] = 1; return m
def table(Aa, dd, zeta, whole=False):
    """zeta[b] = side amount (complex allowed) on edge b; hop part weighted; whole=True weights the whole event."""
    uu = mp.expjpi(dd/mp.pi); s = Aa/2; c = mp.sqrt(1 - s**2)
    M = mp.matrix(3, 3)
    for b in range(3):
        i, j = b, (b + 1) % 3; k = (b + 2) % 3
        hop = s*(mp.conj(uu)*zeta[b]*Emp(i, j) + uu*mp.conj(zeta[b])*Emp(j, i))
        if whole:
            h = mp.re(zeta[b])          # whole-event weighting: the amount multiplies the event (real amounts only)
            M += h*(c*(Emp(i, i) - Emp(j, j)) + Emp(k, k)) + hop
        else:
            M += c*(Emp(i, i) - Emp(j, j)) + Emp(k, k) + hop
    return M
def dag(M): return M.transpose_conj()
def left_basis(M):
    H = M*dag(M); Ev, U = mp.eighe(H)
    idx = sorted(range(3), key=lambda k: mp.re(Ev[k]))
    Us = mp.matrix(3, 3); sv = []
    for c, k in enumerate(idx):
        sv.append(mp.sqrt(abs(mp.re(Ev[k]))))
        for r in range(3): Us[r, c] = U[r, k]
    return Us, sv
def mixing(Mu, Md):
    Uu, su = left_basis(Mu); Ud, sd = left_basis(Md)
    V = dag(Uu)*Ud
    J = mp.im(V[0, 1]*V[1, 2]*mp.conj(V[0, 2])*mp.conj(V[1, 1]))
    return dict(Vus=abs(V[0, 1]), Vcb=abs(V[1, 2]), Vub=abs(V[0, 2]), J=J, su=su, sd=sd), V
def koideQ(sv):
    m = [x**2 for x in sv]; return sum(m)/sum(sv)**2

KOIDE = (mp.sqrt(2), mp.mpf(2)/9)
QU = (mp.sqrt(mp.mpf('3.09')), mp.mpf('0.0745')); QD = (mp.sqrt(mp.mpf('2.39')), mp.mpf('0.110'))   # dossier fits (guide)

# checks: equal amounts give back the circulant (both weightings)
P = mp.matrix(3, 3)
for i in range(3): P[(i + 1) % 3, i] = 1
uu = mp.expjpi(KOIDE[1]/mp.pi)
Mc = I3 + (KOIDE[0]/2)*(uu*P + mp.conj(uu)*P.T)
for whole in (False, True):
    d1 = mp.mnorm(table(*KOIDE, [1, 1, 1], whole) - Mc, 1)
    say(f"check: equal amounts (h = 1) give 1 + (uP + conj(u)P^-1)/sqrt2, whole={whole}: |diff| = {mp.nstr(d1, 3)}")
    h = mp.mpf(3)/2
    Mw = table(*KOIDE, [h, h, h], whole)
    say(f"   equal h = 3/2, whole={whole}: commutes with P: {mp.nstr(mp.mnorm(Mw*P - P*Mw, 1), 3)};"
        f" (whole weighting scales M by h: {mp.nstr(mp.mnorm(Mw - h*Mc, 1), 3)})")
# B(i): commutation only for equal amounts (exact by hand: off-diagonal entries (b,b+1) = s conj(u) h_b must be equal)
for whole in (False, True):
    Mw = table(*KOIDE, [1, 1, mp.mpf('1.01')], whole)
    say(f"   unequal (1, 1, 1.01), whole={whole}: |[M, P]| = {mp.nstr(mp.mnorm(Mw*P - P*Mw, 1), 5)}")

# first-order ratio check against full diagonalisation (real amounts, one common circulant)
for whole in (False, True):
    for pat in ([0.01, 0, 0], [0.01, -0.004, 0.002], [0, 0.003, -0.01]):
        r, _ = mixing(table(*KOIDE, [1, 1, 1], whole), table(*KOIDE, [1 + x for x in pat], whole))
        say(f"full diag, Koide both, d-sides 1+eta, eta={pat}, whole={whole}: V_cb/V_us = {mp.nstr(r['Vcb']/r['Vus'], 6)},"
            f" V_ub/V_us = {mp.nstr(r['Vub']/r['Vus'], 6)}, J = {mp.nstr(r['J'], 3)}")

# ======================= inverse problems
def mean_free(x, y):      # side amounts with mean nought: eta_b = x cos(2 pi b/3) + y sin(2 pi b/3)
    return [x*mp.cos(2*mp.pi*b/3) + y*mp.sin(2*mp.pi*b/3) for b in range(3)]
def solve(fun, nvar, starts, label):
    sols = []
    for st in starts:
        try:
            x = mp.findroot(fun, st, tol=mp.mpf(10)**-16, maxsteps=200)
        except Exception:
            continue
        x = [x[k] for k in range(nvar)] if nvar > 1 else [x]
        res = fun(*x)
        if max(abs(r) for r in res) < 1e-12 and not any(max(abs(a - b) for a, b in zip(x, s)) < 1e-8 for s in sols):
            sols.append(x)
    say(f"[{label}] distinct solutions found from {len(starts)} starts: {len(sols)}")
    return sols
random.seed(1780)
def rstarts(n, scale, k=4): return [[mp.mpf(random.uniform(-scale, scale)) for _ in range(k)] for _ in range(n)]

results = {}
# (1) quark fits, real amounts on both sectors (4 unknowns), hop weighting and whole weighting
for whole in ((False, True) if PART in ('all', '1') else ()):
    def fun(xu, yu, xd, yd, whole=whole):
        Mu = table(*QU, [1 + e for e in mean_free(xu, yu)], whole)
        Md = table(*QD, [1 + e for e in mean_free(xd, yd)], whole)
        r, _ = mixing(Mu, Md)
        return [r['Vus'] - G['Vus'], r['Vcb'] - G['Vcb'], r['Vub'] - G['Vub'], (r['J'] - G['J'])*1000]
    lab = f"quark fits, real side amounts, {'whole event' if whole else 'hop'} weighting"
    sols = solve(fun, 4, rstarts(20, 0.4), lab)
    rows = []
    for x in sols:
        eu = mean_free(x[0], x[1]); ed = mean_free(x[2], x[3])
        r, _ = mixing(table(*QU, [1 + e for e in eu], whole), table(*QD, [1 + e for e in ed], whole))
        # sides in the order (12), (13), (23): edges 0, 2, 1
        su = [eu[0], eu[2], eu[1]]; sd = [ed[0], ed[2], ed[1]]
        say(f"   eta_u on (12),(13),(23) = {[mp.nstr(e, 5) for e in su]}; eta_d = {[mp.nstr(e, 5) for e in sd]};"
            f" max |eta| = {mp.nstr(max(abs(e) for e in su + sd), 4)}")
        say(f"     check: |V| = {mp.nstr(r['Vus'], 6)}, {mp.nstr(r['Vcb'], 6)}, {mp.nstr(r['Vub'], 6)}, J = {mp.nstr(r['J'], 4)};"
            f" mass ratios up {mp.nstr(r['su'][0]**2/r['su'][2]**2, 4)}, {mp.nstr(r['su'][1]**2/r['su'][2]**2, 4)};"
            f" down {mp.nstr(r['sd'][0]**2/r['sd'][2]**2, 4)}, {mp.nstr(r['sd'][1]**2/r['sd'][2]**2, 4)}")
        rows.append(dict(eta_u=[float(e) for e in su], eta_d=[float(e) for e in sd],
                         V=[float(r['Vus']), float(r['Vcb']), float(r['Vub']), float(r['J'])]))
    # unperturbed mass ratios for comparison
    r0, _ = mixing(table(*QU, [1, 1, 1]), table(*QD, [1, 1, 1]))
    say(f"   unperturbed: up {mp.nstr(r0['su'][0]**2/r0['su'][2]**2, 4)}, {mp.nstr(r0['su'][1]**2/r0['su'][2]**2, 4)};"
        f" down {mp.nstr(r0['sd'][0]**2/r0['sd'][2]**2, 4)}, {mp.nstr(r0['sd'][1]**2/r0['sd'][2]**2, 4)}")
    results[lab] = rows

# (2) Koide both sectors, real amounts: the ratios are locked (PB2); try to solve anyway with 4 real unknowns
#     (mean-free real on u and on d): expected no solution
for whole in ((False, True) if PART in ('all', '2') else ()):
    def fun(xu, yu, xd, yd, whole=whole):
        Mu = table(*KOIDE, [1 + e for e in mean_free(xu, yu)], whole)
        Md = table(*KOIDE, [1 + e for e in mean_free(xd, yd)], whole)
        r, _ = mixing(Mu, Md)
        return [r['Vus'] - G['Vus'], r['Vcb'] - G['Vcb'], r['Vub'] - G['Vub'], (r['J'] - G['J'])*1000]
    lab = f"Koide both, real side amounts, {'whole event' if whole else 'hop'} weighting"
    sols = solve(fun, 4, rstarts(12, 0.4), lab)
    results[lab] = [[float(a) for a in x] for x in sols]
    # best reachable: scan |V_us| = 0.225 with u unperturbed, d along each direction, read the other two
    best = []
    for k in range(36):
        ang = 2*mp.pi*k/36
        def g1(t):
            r, _ = mixing(table(*KOIDE, [1, 1, 1], whole), table(*KOIDE, [1 + e for e in mean_free(t*mp.cos(ang), t*mp.sin(ang))], whole))
            return r['Vus'] - G['Vus']
        try:
            t = mp.findroot(g1, mp.mpf('0.1'))
        except Exception:
            continue
        r, _ = mixing(table(*KOIDE, [1, 1, 1], whole), table(*KOIDE, [1 + e for e in mean_free(t*mp.cos(ang), t*mp.sin(ang))], whole))
        best.append((float(ang), float(t), float(r['Vcb']), float(r['Vub']), float(r['J'])))
    vc = [b[2] for b in best]; vb = [b[3] for b in best]
    say(f"   with |V_us| = 0.225 imposed, over 36 directions of (eta_d): |V_cb| in [{min(vc):.4f}, {max(vc):.4f}],"
        f" |V_ub| in [{min(vb):.4f}, {max(vb):.4f}], |J| <= {max(abs(b[4]) for b in best):.2e}; t (size) in"
        f" [{min(b[1] for b in best):.3f}, {max(b[1] for b in best):.3f}]")
    results[lab + ' scan'] = best

# (3) Koide both sectors, COMPLEX amounts on the down sides (u unperturbed): 4 real unknowns
def cplx(x1, y1, x2, y2):
    # mean-free complex amounts: eta_b = a1 w^{-b} + a2 w^{-2b}, a1 = x1 + i y1, a2 = x2 + i y2
    a1 = mp.mpc(x1, y1); a2 = mp.mpc(x2, y2); ww = mp.expjpi(mp.mpf(2)/3)
    return [a1*ww**(-b) + a2*ww**(-2*b) for b in range(3)]
def fun(x1, y1, x2, y2):
    r, _ = mixing(table(*KOIDE, [1, 1, 1]), table(*KOIDE, [1 + e for e in cplx(x1, y1, x2, y2)]))
    return [r['Vus'] - G['Vus'], r['Vcb'] - G['Vcb'], r['Vub'] - G['Vub'], (r['J'] - G['J'])*1000]
lab = "Koide both, complex side amounts on down (hop weighting)"
sols = solve(fun, 4, rstarts(25, 0.3), lab) if PART in ('all', '3') else []
rows = []
for x in sols:
    ed = cplx(*x)
    r, _ = mixing(table(*KOIDE, [1, 1, 1]), table(*KOIDE, [1 + e for e in ed]))
    sd = [ed[0], ed[2], ed[1]]
    r0, _ = mixing(table(*KOIDE, [1, 1, 1]), table(*KOIDE, [1, 1, 1]))
    say(f"   eta_d on (12),(13),(23): |eta| = {[mp.nstr(abs(e), 4) for e in sd]}, arg/pi = {[mp.nstr(mp.arg(e)/mp.pi, 4) for e in sd]};"
        f" Koide Q of d: {mp.nstr(koideQ(r['sd']), 8)} (unperturbed {mp.nstr(koideQ(r0['sd']), 8)});"
        f" mass ratios {mp.nstr(r['sd'][0]**2/r['sd'][2]**2, 5)}, {mp.nstr(r['sd'][1]**2/r['sd'][2]**2, 5)}"
        f" (unperturbed {mp.nstr(r0['sd'][0]**2/r0['sd'][2]**2, 5)}, {mp.nstr(r0['sd'][1]**2/r0['sd'][2]**2, 5)})")
    rows.append(dict(abs=[float(abs(e)) for e in sd], arg_over_pi=[float(mp.arg(e)/mp.pi) for e in sd],
                     Q=float(koideQ(r['sd']))))
results[lab] = rows
OUT['results'] = results
json.dump(OUT, open(f'<local-path>', 'w'), indent=1, default=str)
open(f'<local-path>', 'w').write("\n".join(out) + "\n")
