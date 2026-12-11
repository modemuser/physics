import os, json, itertools, math
import sympy as sp
import mpmath as mp
mp.mp.dps = 50
HERE = os.path.dirname(os.path.abspath(__file__))
out = open(os.path.join(HERE, 'out.txt'), 'w')
def P(*a):
    s = ' '.join(str(x) for x in a); print(s); out.write(s + '\n')

def cartan(n):
    C = sp.zeros(n, n)
    for i in range(n): C[i, i] = 2
    def e(a, b): C[a, b] = -1; C[b, a] = -1
    for a, b in [(1,3),(3,4),(2,4)]:  # 1-based
        if a <= n and b <= n: e(a-1, b-1)
    for a in range(4, n):
        e(a-1, a)
    return C
def refl(C, k):
    n = C.shape[0]; R = sp.eye(n)
    for j in range(n): R[k, j] -= C[k, j]
    return R
def word(C, order):
    M = sp.eye(C.shape[0])
    for k in order: M = refl(C, k) * M   # first in list applied first
    return M
x = sp.symbols('x')

# ---------- Task 1
P('== Task 1: c_n = R_{n-1}...R_0')
Ccox = {}
rows = []
for n in range(3, 17):
    C = cartan(n); T = word(C, list(range(n)))
    cp = sp.factor(T.charpoly(x).as_expr())
    ccl = sp.expand(T.charpoly(x).as_expr())
    formula = sp.cancel((x**(n-2)*(x**3-x-1) + x**3+x**2-1)/(x-1))
    ok = sp.expand(formula - ccl) == 0
    det = C.det()
    roots = sp.Poly(ccl, x).nroots(n=40, maxsteps=500)
    # unit-circle roots with positive angle, smallest; real roots >1
    ang = sorted([mp.arg(mp.mpc(complex(r))) if False else float(sp.arg(r)) for r in roots if abs(abs(r)-1) < 1e-12 and sp.im(r) > 1e-12])
    real = sorted([float(sp.re(r)) for r in roots if abs(sp.im(r)) < 1e-12 and abs(sp.re(r)) > 1+1e-9])
    Ccox[n] = (C, T)
    if real:
        rho = real[-1]; eta = math.log(rho); tau = rho + 1/rho
        rows.append((n, int(det), 'rho', rho, 'eta', eta, 'tau', tau))
        P(f'n={n} det={det} poly_ok={ok} rho={rho:.12f} eta={eta:.12f} tau={tau:.12f} tau-2={tau-2:.6e} (tau-2)/(9-n)={(tau-2)/(9-n):.6f}')
    else:
        th = ang[0] if ang else float('nan'); tau = 2*math.cos(th)
        h = 2*math.pi/th if th == th else None
        rows.append((n, int(det), 'h', h, 'theta', th, 'tau', tau))
        P(f'n={n} det={det} poly_ok={ok} theta_min={th:.12f} h={h:.6f} tau={tau:.12f} tau-2={tau-2:.6e} (tau-2)/(9-n)={(tau-2)/(9-n) if n!=9 else float("nan"):.6f}   factor: {cp}')
P('n=9 factor:', sp.factor(sp.expand(Ccox[9][1].charpoly(x).as_expr())))
# check Lean T10 matrix
T10lean = sp.Matrix([[-1,0,1,0,0,0,0,0,0,0],[0,-1,0,1,0,0,0,0,0,0],[-1,0,0,1,0,0,0,0,0,0],[-1,-1,0,1,1,0,0,0,0,0],
 [-1,-1,0,1,0,1,0,0,0,0],[-1,-1,0,1,0,0,1,0,0,0],[-1,-1,0,1,0,0,0,1,0,0],[-1,-1,0,1,0,0,0,0,1,0],[-1,-1,0,1,0,0,0,0,0,1],[-1,-1,0,1,0,0,0,0,0,0]])
P('wordMat(0..9) == Lean T10:', Ccox[10][1] == T10lean)

# analytic continuation n(theta)
P('\n-- n as analytic function of the angle: (n-2) s = Log R(e^s), R = -(x^3+x^2-1)/(x^3-x-1)')
def nfun(th, k=None):
    xx = mp.e**(1j*th)
    R = -(xx**3+xx**2-1)/(xx**3-xx-1)
    psi = mp.arg(R)
    return psi
# find n(theta) continuously: for theta=2pi/h_n check (n-2)theta - psi in 2 pi Z
for n, hh in [(6,12),(7,18),(8,30),(5,8),(4,5)]:
    th = 2*math.pi/hh
    psi = nfun(th)
    q = ((n-2)*th - psi)/(2*math.pi)
    P(f'n={n} theta=2pi/{hh}: ((n-2)theta - psi)/2pi = {float(q):.10f}')
# n(theta) near 0 series: ratio (9-n)/theta^2
mp.mp.dps = 40
def n_of_theta(th):
    # unwrap: n-2 = (psi + 2 pi k)/th, choose k so that th->0 gives 7: psi(th) ~ 7 th + ...
    psi = nfun(th)
    k = round(float((7*th - psi)/(2*mp.pi)))
    return 2 + (psi + 2*mp.pi*k)/th
def n_of_eta(et):
    xx = mp.e**et
    R = -(xx**3+xx**2-1)/(xx**3-xx-1)
    return 2 + mp.log(R)/et if R > 0 else None
for th in [1e-3, 1e-2, 0.05, 2*math.pi/30, 2*math.pi/18, 2*math.pi/12]:
    P(f'theta={th:.6f}: n={mp.nstr(n_of_theta(th),12)}  (9-n)/theta^2={mp.nstr((9-n_of_theta(th))/th**2,10)}')
for et in [1e-3, 1e-2, 0.05, math.log(1.1762808518), 0.2]:
    nn = n_of_eta(et)
    P(f'eta={et:.6f}: n={mp.nstr(nn,12)}  (9-n)/(-eta^2)={mp.nstr((9-nn)/(-et**2),10)}')
# series: 9-n = -c theta^2 ... fit
c0 = mp.mpf(0)
th = mp.mpf('1e-6'); P('limit (n-9)/theta^2 at theta->0:', mp.nstr((n_of_theta(th)-9)/th**2, 12), ' (rational? ) ', mp.identify((n_of_theta(th)-9)/th**2))
# find real n for tau at integer n by solving (continuation of eta): n_of_eta(eta_10) should be 10
for n in [10,11,12,13,14,15,16]:
    r = [r for r in rows if r[0]==n][0]; et = r[5]
    P(f'check n_of_eta(eta_{n}) = {mp.nstr(n_of_eta(et),12)}')

# ---------- Task 2
P('\n== Task 2: Mercator across nine')
etas = {r[0]: r[5] for r in rows if r[2]=='rho'}
thetas = {r[0]: r[5] for r in rows if r[2]=='h'}
thetas = {n:t for n,t in thetas.items() if n != 9 and n<9}
P('eta_m:', {m: round(v, 9) for m, v in etas.items()})
res = {}
for n, th in sorted(thetas.items()):
    for name, phi in [('artanh(sin th)', math.atanh(math.sin(th))), ('2artanh(tan th/2)', 2*math.atanh(math.tan(th/2)) if th < math.pi/2 else None)]:
        if phi is None: continue
        best = []
        for m, eta in etas.items():
            for k in range(1, 31):
                for l in range(1, 31):
                    if math.gcd(k, l) != 1: continue
                    # phi = (k/l) eta  with k,l<=6 only
                    if k <= 6 and l <= 6:
                        d = phi/(eta*k/l) - 1
                        best.append((abs(d), m, k, l))
        best.sort()
        P(f'n={n} theta={th:.9f} {name}={phi:.9f}; best simple multiples (rel misfit, m, k/l): {[(round(b[0],5), b[1], f"{b[2]}/{b[3]}") for b in best[:3]]}')
    # theta as day total / per tick: tick total 30 theta ; sin(30 th) etc not meaningful mod 2pi; per-day turn
    # reverse: eta_m -> equivalent circular angle sin th' = tanh eta
for m, eta in sorted(etas.items()):
    thp = math.asin(math.tanh(eta)); h_eq = 2*math.pi/thp
    P(f'm={m} eta={eta:.9f}: sin th = tanh eta -> th={thp:.9f}, 2pi/th = {h_eq:.5f}; half form 2 atan(tanh(eta/2)) = {2*math.atan(math.tanh(eta/2)):.9f}')
P('Mercator partner pushed through the analytic n(.) : n_of_eta(artanh sin theta_n), n_of_theta(asin tanh eta_m)')
for n in (5,6,7,8):
    th = thetas[n]; ph = mp.atanh(mp.sin(th))
    P(f'  n={n}: phi={mp.nstr(ph,10)} -> n_of_eta(phi) = {mp.nstr(n_of_eta(ph),10)};  half-form 2 artanh(tan(th/2)) -> {mp.nstr(n_of_eta(2*mp.atanh(mp.tan(th/2))),10)}')
for m in (10,11,12,13,14,15,16):
    et = etas[m]; thp = mp.asin(mp.tanh(et))
    P(f'  m={m}: th=asin tanh eta={mp.nstr(thp,10)} -> n_of_theta = {mp.nstr(n_of_theta(thp),10)};  half-form 2atan(tanh(eta/2)) -> {mp.nstr(n_of_theta(2*mp.atan(mp.tanh(et/2))),10)}')
# eta_m vs theta_n in same units
P('theta_n:', {n: round(t, 9) for n, t in thetas.items()})
P('ratios eta_m/theta_n (m=10..12, n=6..8):')
for m in (10,11,12):
    P(m, {n: round(etas[m]/thetas[n], 6) for n in (6,7,8) if n in thetas})
P('(tau_n - 2)(9-n)^-1 sequence tells slope; also tau_{18-n} vs tau_n (mirror about nine):')
tau = {r[0]: r[7] for r in rows}
for n in range(3, 9):
    P(f'n={n}: tau_n-2={tau[n]-2:.8f}   tau_{18-n}-2={tau[18-n]-2:.8f} sum={(tau[n]-2)+(tau[18-n]-2):.8f}' if 18-n in tau else f'n={n}: tau-2={tau[n]-2:.8f}')

# ---------- Task 3
P('\n== Task 3: E9 counts')
C9 = cartan(9); C8 = cartan(8)
delta = [2,3,4,6,5,4,3,2,1]
order_turn9c = [3,1,2,4,0,5,6,7,8]
def mir(v, i):
    Cv = sum(C9[i, j]*v[j] for j in range(9))
    w = list(v); w[i] -= Cv; return w
def turn9c(v):
    for i in order_turn9c: v = mir(v, i)
    return v
# E8 roots: orbit of simple roots under reflections (node coords)
def refl8(a, i):
    ca = sum(C8[i, j]*a[j] for j in range(8)); b = list(a); b[i] -= ca; return tuple(b)
roots = set(tuple(1 if j == i else 0 for j in range(8)) for i in range(8))
fr = list(roots)
while fr:
    nf = []
    for a in fr:
        for i in range(8):
            b = refl8(a, i)
            if b not in roots: roots.add(b); nf.append(b)
    fr = nf
roots = sorted(roots); assert len(roots) == 240
P('roots', len(roots))
Tvec = [3,6,8,15,10,6,3,1]
def pair(a, b): return sum(a[i]*C8[i, j]*b[j] for i in range(8) for j in range(8))
def ofPair(a, n): return [a[i]+delta[i]*n for i in range(8)] + [n]
rec = {}
bad_sign = 0
incs_vs_theta = set()
for a in roots:
    v = ofPair(a, 0); lev = []; g_th = []; W = list(a)
    incs = []
    for t in range(30):
        v2 = turn9c(v); incs.append(v2[8] - v[8]); g_th.append(W[7])
        v = v2
        # W alpha: first 8 coords of v minus level*delta
        W = [v[i] - v[8]*delta[i] for i in range(8)]
    assert W == list(a)  # returns after 30
    f = pair(Tvec, a)
    rec[a] = dict(incs=incs, gth=g_th, f=f, shift=sum(incs))
# relation between increments and <W^t alpha, theta>
same = sum(1 for a in roots if rec[a]['incs'] == rec[a]['gth'])
neg = sum(1 for a in roots if rec[a]['incs'] == [-g for g in rec[a]['gth']])
shift_eq_minus_f = sum(1 for a in roots if rec[a]['shift'] == -rec[a]['f'])
shift_eq_f = sum(1 for a in roots if rec[a]['shift'] == rec[a]['f'])
P(f'increments == <W^t a, theta>: {same}/240; == minus: {neg}/240; day shift == -f: {shift_eq_minus_f}/240; == +f: {shift_eq_f}/240')
# find which shift-by-one relation: incs[t] vs gth[t+1]
for s in (0,1,-1):
    cnt = sum(1 for a in roots if all(rec[a]['incs'][t] == rec[a]['gth'][(t+s) % 30] for t in range(30)))
    cntn = sum(1 for a in roots if all(rec[a]['incs'][t] == -rec[a]['gth'][(t+s) % 30] for t in range(30)))
    P(f'  incs[t] = +gth[t+{s}] for {cnt}/240; = -gth[t+{s}] for {cntn}/240')
vals = sorted(set(g for a in roots for g in rec[a]['incs']))
P('values of increments:', vals)
# bit g_t := the increment? use bit = -increment so that level shifts by minus the bit
for a in roots:
    r = rec[a]; g = [-d for d in r['incs']]
    r['g'] = g
    r['E'] = sum(1 for z in g if z == 0); r['Q'] = 30 - r['E']
    r['sf'] = sum(g); r['sq'] = sum(z*z for z in g)
from collections import Counter
cnt = Counter((rec[a]['E'], rec[a]['Q'], rec[a]['sf'], rec[a]['sq']) for a in roots)
P('(E,Q,signed sum f,sum of squares): number of roots')
for k in sorted(cnt): P('  ', k, cnt[k])
P('check f(root) == signed sum:', sum(1 for a in roots if rec[a]['sf'] == rec[a]['f']), '/240 ; f=-pair?', sum(1 for a in roots if rec[a]['sf'] == -rec[a]['f']))
P('E=Q=15 roots:', sum(1 for a in roots if rec[a]['E'] == 15))
P('roots with E=0:', sum(1 for a in roots if rec[a]['E'] == 0), ' with Q=0:', sum(1 for a in roots if rec[a]['Q'] == 0))
# hinge quantities
hin = {}
for a in roots:
    r = rec[a]; E, Q = r['E'], r['Q']
    if E > 0 and Q > 0:
        phi = 0.5*math.log(Q/E); s = (Q-E)/30
        hin[a] = (phi, s, E/Q)
        assert abs(math.tanh(phi) - s) < 1e-12
P('distinct (E,Q) hinge values:')
seen = set()
for a in roots:
    r = rec[a]; k = (r['E'], r['Q'])
    if k in seen or a not in hin: continue
    seen.add(k); phi, s, N = hin[a]
    P(f'  E={k[0]} Q={k[1]} alpha={k[0]/30:.4f} omega={k[1]/30:.4f} phi={phi:.6f} sin th={s:.6f} N={N:.6f} theta(deg)={math.degrees(math.asin(s)):.3f}')
# ring lengths and counts per orbit
orbit_of = {}
orbs = []
for a in roots:
    if a in orbit_of: continue
    o = []; v = list(ofPair(a, 0)); cur = a
    while True:
        o.append(cur); orbit_of[cur] = len(orbs)
        v = turn9c(v); cur = tuple(v[i]-v[8]*delta[i] for i in range(8))
        if cur == a: break
    orbs.append(o)
P('number of W-rings:', len(orbs), 'ring lengths:', sorted(Counter(len(o) for o in orbs).items()))
# is (E,Q) constant on a ring? 
P('(E,Q) constant on each ring:', all(len(set((rec[b]['E'],rec[b]['Q']) for b in o)) == 1 for o in orbs))
P('(E,Q,f) by ring length:')
cc = Counter((len(o), rec[o[0]]['E'], rec[o[0]]['Q'], rec[o[0]]['sf']) for o in orbs)
for k in sorted(cc): P('  ring', k, 'x', cc[k])
json.dump({str(tuple(int(z) for z in a)): dict(E=int(rec[a]['E']), Q=int(rec[a]['Q']), f=int(rec[a]['sf']), sq=int(rec[a]['sq']), g=[int(z) for z in rec[a]['g']]) for a in roots}, open(os.path.join(HERE, 'e9_counts.json'), 'w'))

# ---------- Task 4
P('\n== Task 4: E10 lift, c_+(alpha)')
mp.mp.dps = 60
def eig_data(T):
    n = T.shape[0]
    M = mp.matrix(T.tolist())
    # largest real eigenvalue via polynomial root
    cpoly = sp.Poly(T.charpoly(x).as_expr(), x)
    rts = [r for r in cpoly.nroots(n=60, maxsteps=1000) if abs(sp.im(r)) < 1e-30 and sp.re(r) > 1+1e-9]
    rho = mp.mpf(str(sp.re(max(rts, key=lambda r: sp.re(r)))))
    return M, rho
def right_eig(M, lam):
    n = M.rows
    A = M - lam*mp.eye(n)
    # null vector via solving with last component normalization by SVD-ish: use QR; simple: inverse iteration
    v = mp.matrix([1]*n)
    B = A + mp.mpf(10)**(-40)*mp.eye(n)
    for _ in range(4): v = mp.lu_solve(B, v); v = v/mp.norm(v)
    return v
def cplus_functional(T, Cn):
    """kappa_i such that c_+(alpha)=sum_i kappa_i alpha_i, c_+ = (w^T C v)/(w^T C u), w left-null (C-adjoint) eigvec for 1/rho."""
    M, rho = eig_data(T)
    u = right_eig(M, rho); w = right_eig(M, 1/rho)    # T w = w/rho
    Cm = mp.matrix(Cn.tolist())
    den = (w.T*Cm*u)[0]
    kap = [(w.T*Cm)[i]/den for i in range(Cn.shape[0])]
    return rho, u, w, kap
res10 = {}
for nn in (10, 11, 12):
    Cn = cartan(nn); Tn = Ccox[nn][1] if nn != 10 else T10lean
    rho, u, w, kap = cplus_functional(Tn, Cn)
    # sanity: growth
    cp = {a: sum(kap[i]*a[i] for i in range(8)) for a in roots}
    res10[nn] = (rho, kap, cp)
    P(f'-- E{nn}: rho={mp.nstr(rho,15)} ln rho={mp.nstr(mp.log(rho),15)}')
    P('   kappa_0..7 (norm u by max=1):', [mp.nstr(k, 8) for k in kap[:8]])
    # linear check against f:
    CT = [sum(C8[i, j]*Tvec[j] for j in range(8)) for i in range(8)]
    P('   C.Tvec =', CT)
    ratios = [kap[i]/CT[i] if CT[i] != 0 else None for i in range(8)]
    P('   kappa_i/(C.Tvec)_i:', [mp.nstr(r, 8) if r is not None else None for r in ratios])
    # c_+ against f: group by f
    byf = {}
    for a in roots: byf.setdefault(rec[a]['sf'], []).append(cp[a])
    spread = {f: (float(min(v)), float(max(v))) for f, v in sorted(byf.items())}
    P('   c_+ min/max by f:', {f: (round(lo, 6), round(hi, 6)) for f, (lo, hi) in spread.items()})
    byEQ = {}
    for a in roots: byEQ.setdefault((rec[a]['E'], rec[a]['Q'], rec[a]['sf']), []).append(cp[a])
    P('   groups by (E,Q,f): count, c_+ min, max')
    for k in sorted(byEQ): P('     ', k, len(byEQ[k]), round(float(min(byEQ[k])), 6), round(float(max(byEQ[k])), 6))
    # is c_+ constant on a ring-orbit? (no) what about |c_+| or c_+ squared function of (E,Q)?
    inv = {}
    for a in roots: inv.setdefault((rec[a]['E'], rec[a]['Q'], abs(rec[a]['sf'])), set()).add(round(float(abs(cp[a])), 9))
    P('   distinct |c_+| per (E,Q,|f|):', {k: len(v) for k, v in sorted(inv.items())})
    P('   total distinct |c_+| values over 240:', len(set(round(float(abs(c)), 9) for c in cp.values())))
    # sum of c_+ over a ring / correlation with f
    import statistics
    xs = [rec[a]['sf'] for a in roots]; ys = [float(cp[a]) for a in roots]
    corr = sum((a-0)*(b-0) for a, b in zip(xs, ys))/math.sqrt(sum(a*a for a in xs)*sum(b*b for b in ys))
    P('   correlation(f, c_+) =', round(corr, 6))
    # exact: kappa ratio to kappa_0 as rational function of rho? use minimal polynomial identification
    k0 = kap[0]
    if nn == 10:
        for i in range(1, 8):
            vec = [kap[i]/k0] + [rho**j for j in range(10)]
            rel = mp.pslq(vec, maxcoeff=50, maxsteps=100000)
            poly = -sum(sp.Integer(rel[j+1])*x**j for j in range(10))/rel[0]
            val = sum(mp.mpf(int(-rel[j+1]/rel[0]))*rho**j for j in range(10))
            P(f'     kappa_{i}/kappa_0 = {sp.expand(poly)} at rho_10; residual {mp.nstr(abs(val-kap[i]/k0),3)}')

# ---------- Task 4b: the genuinely continued W: tower order 3,1,2,4,0,5,6,7,8 then 9, 10, ...
P('\n== Task 4b: continued W_n = R_{n-1}...R_9 R_8 ... in tower order, lift [alpha,0..0]')
for nn in (10, 11, 12):
    Cn = cartan(nn)
    ordr = [3,1,2,4,0,5,6,7,8] + list(range(9, nn))
    Wn = word(Cn, ordr)
    rho, u, w, kap = cplus_functional(Wn, Cn)
    P(f'-- W_{nn} (tower order): charpoly == Coxeter poly? ', sp.expand(Wn.charpoly(x).as_expr()-Ccox[nn][1].charpoly(x).as_expr())==0, ' rho=', mp.nstr(rho, 12))
    cp = {a: sum(kap[i]*a[i] for i in range(8)) for a in roots}
    P('   kappa_0..7:', [mp.nstr(k, 7) for k in kap[:8]], ' / C.Tvec ratios', [mp.nstr(kap[i]/[-2,-3,-2,6,-1,-1,-1,-1][i], 6) for i in range(8)])
    byEQ = {}
    for a in roots: byEQ.setdefault((rec[a]['E'], rec[a]['Q'], rec[a]['sf']), []).append(cp[a])
    P('   groups (E,Q,f): n, min, max of c_+ :')
    for k in sorted(byEQ): P('     ', k, len(byEQ[k]), round(float(min(byEQ[k])), 5), round(float(max(byEQ[k])), 5))
    P('   distinct |c_+|:', len(set(round(float(abs(c)), 9) for c in cp.values())))
    # check also: is c_+ constant along W9-rings? (E8-part of W)
    const_ring = all(max(float(cp[b]) for b in o) - min(float(cp[b]) for b in o) < 1e-9 for o in orbs)
    P('   c_+ constant on each E9 ring:', const_ring)

# ---------- Task 4c: ring average of c_+ is proportional to f
P('\n== Task 4c: ring-average and the W-fixed line')
def Wapply(a):
    v = turn9c(ofPair(a, 0)); return tuple(v[i]-v[8]*delta[i] for i in range(8))
Wm = sp.Matrix(8, 8, lambda i, j: Wapply(tuple(1 if k == j else 0 for k in range(8)))[i])
P('W (8x8) charpoly factor:', sp.factor(Wm.charpoly(x).as_expr()), ' W^30 = 1:', Wm**30 == sp.eye(8))
ns = (Wm - sp.eye(8)).nullspace()
P('fixed space dimension:', len(ns))
fixv = ns[0]; fixv = fixv/ sp.gcd(list(fixv)) if False else fixv
fv = pair(Tvec, [int(z) for z in (fixv*sp.ilcm(*[sp.fraction(z)[1] for z in fixv]))])
fixi = [int(z) for z in (fixv*sp.ilcm(*[sp.fraction(z)[1] for z in fixv]))]
P('fixed vector (node coords):', fixi, ' f(fixed)=', fv)
for tag, getk in [('T10 (Lean)', lambda: cplus_functional(T10lean, cartan(10))),
                  ('W_10 tower order', lambda: cplus_functional(word(cartan(10), [3,1,2,4,0,5,6,7,8,9]), cartan(10))),
                  ('W_11', lambda: cplus_functional(word(cartan(11), [3,1,2,4,0,5,6,7,8,9,10]), cartan(11))),
                  ('W_12', lambda: cplus_functional(word(cartan(12), [3,1,2,4,0,5,6,7,8,9,10,11]), cartan(12)))]:
    rho, u, w, kap = getk()
    cp = {a: sum(kap[i]*a[i] for i in range(8)) for a in roots}
    slope = sum(kap[i]*fixi[i] for i in range(8))/fv
    ratios = []
    for o in orbs:
        mean = sum(cp[b] for b in o)/len(o)
        f = rec[o[0]]['sf']
        if f != 0: ratios.append(mean/f)
        else: ratios.append(mean)
    nz=[r for o,r in zip(orbs,ratios) if rec[o[0]]['sf']!=0]
    P('   nonzero-f rings: ring-mean/f max deviation from slope =', mp.nstr(max(abs(r-slope) for r in nz),3))
    P(f'{tag}: slope kappa(fixed)/f(fixed)={mp.nstr(slope,15)}; ring mean(c_+)/f spread: min {mp.nstr(min(r for r in ratios[:]),10)} max {mp.nstr(max(ratios),10)}; zero-f ring means max |.| = {mp.nstr(max(abs(sum(cp[b] for b in o)/len(o)) for o in orbs if rec[o[0]]["sf"]==0),5)}')
    # fraction of variance of c_+ explained by f (least squares through origin)
    num = sum(float(cp[a])*rec[a]['sf'] for a in roots); den = sum(rec[a]['sf']**2 for a in roots)
    b = num/den
    ss = sum(float(cp[a])**2 for a in roots); rs = sum((float(cp[a])-b*rec[a]['sf'])**2 for a in roots)
    P(f'   best fit c_+ ~ b f: b={b:.6f}, share of sum c_+^2 explained = {1-rs/ss:.4f}')

rho, u, w, kap = cplus_functional(T10lean, cartan(10))
sl = sum(kap[i]*fixi[i] for i in range(8))/fv/ kap[0]
rel = mp.pslq([sl]+[rho**j for j in range(10)], maxcoeff=500, maxsteps=100000)
P('T10: slope/kappa_0 PSLQ [ratio, rho^0..9]:', rel)
