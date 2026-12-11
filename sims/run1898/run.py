import sys, os, json
sys.dont_write_bytecode = True
import numpy as np
from scipy.integrate import solve_ivp
HERE = os.path.dirname(os.path.abspath(__file__))
OUT = open(os.path.join(HERE, 'out.txt'), 'w')
RES = {}
def P(*a):
    s = ' '.join(str(x) for x in a); print(s); OUT.write(s + '\n'); OUT.flush()

n = 4096
y = np.arange(n, dtype=float)
k = 2 * np.pi * np.fft.fftfreq(n)
YS = 2048.0

def u_of(yy, M, s=1.0):
    d = yy - YS
    return M / (2 * np.sqrt(d * d + s * s))
def du_of(yy, M, s=1.0):
    d = yy - YS
    return -M * d / (2 * (d * d + s * s) ** 1.5)

def packet(m, y0, sig, q0=0.0):
    g = np.exp(-(y - y0) ** 2 / (4 * sig ** 2)) * np.exp(1j * q0 * y)
    gk = np.fft.fft(g)
    w = np.arccos(np.clip(np.cos(m) * np.cos(k), -1, 1))
    lam = np.exp(-1j * w)
    if m == 0:
        v0 = (k > 0).astype(complex); v1 = (k <= 0).astype(complex)
    else:
        c, s = np.cos(m), np.sin(m)
        v0 = 1j * s * np.exp(-1j * k); v1 = lam - np.exp(-1j * k) * c
        nr = np.sqrt(abs(v0) ** 2 + abs(v1) ** 2); v0 /= nr; v1 /= nr
        ph = v0 / abs(v0); v0 = v0 / ph; v1 = v1 / ph
    psi = np.array([np.fft.ifft(gk * v0), np.fft.ifft(gk * v1)])
    return psi / np.sqrt(np.sum(abs(psi) ** 2))

def run(psi, A, T, rec=1):
    """A: (n,2,2) per-place 2x2 (coin and field), step = shift after A. Returns centroid y_c(t), t=0..T."""
    psi = psi.copy(); yc = []; refl = []
    for t in range(T + 1):
        Pn = abs(psi[0]) ** 2 + abs(psi[1]) ** 2
        yc.append(np.sum(y * Pn))
        if t == T: break
        a0 = A[:, 0, 0] * psi[0] + A[:, 0, 1] * psi[1]
        a1 = A[:, 1, 0] * psi[0] + A[:, 1, 1] * psi[1]
        psi = np.array([np.roll(a0, 1), np.roll(a1, -1)])
    return np.array(yc), psi

def coin(m):
    m = np.broadcast_to(np.asarray(m, float), (n,))
    c, s = np.cos(m), np.sin(m)
    A = np.zeros((n, 2, 2), complex)
    A[:, 0, 0] = c; A[:, 1, 1] = c; A[:, 0, 1] = 1j * s; A[:, 1, 0] = 1j * s
    return A
def mm(F, A): return np.einsum('nab,nbc->nac', F, A)
def F_a(eps):   # turn-back
    c, s = np.cos(eps), np.sin(eps); F = np.zeros((n, 2, 2), complex)
    F[:, 0, 0] = c; F[:, 1, 1] = c; F[:, 0, 1] = 1j * s; F[:, 1, 0] = 1j * s; return F
def F_b(d):     # same phase on both movers
    F = np.zeros((n, 2, 2), complex); F[:, 0, 0] = np.exp(-1j * d); F[:, 1, 1] = np.exp(-1j * d); return F
def F_c(d):     # opposite phases
    F = np.zeros((n, 2, 2), complex); F[:, 0, 0] = np.exp(-1j * d); F[:, 1, 1] = np.exp(1j * d); return F
def F_d(eps):   # event of two (Hadamard) as a rotation by eps
    c, s = np.cos(eps), np.sin(eps); h = 1 / np.sqrt(2)
    H = np.array([[h, h], [h, -h]])
    F = c[:, None, None] * np.eye(2)[None] - 1j * s[:, None, None] * H[None]
    return F

def accel(yc, T):
    t = np.arange(T + 1, dtype=float)
    X = np.stack([t ** 2 / 2, t ** 4], 1)
    sol = np.linalg.lstsq(X, yc - yc[0], rcond=None)[0]
    return sol[0]

# ---------------------------------------------------------------- 1. ruler only
P('=== 1. RULER ONLY (uniform step at every place; the places are the coordinate) ===')
def xmap(M, x0=0.0):
    xs = np.linspace(-1500, 1500, 300001); u = M / (2 * np.sqrt((xs) ** 2 + 4.0))
    psi2 = (1 + u) ** 2
    ycum = np.concatenate([[0], np.cumsum(0.5 * (psi2[1:] + psi2[:-1]) * np.diff(xs))])
    return xs, ycum, psi2
xs, ycum, psi2 = xmap(30.0)
y_to_x = lambda yy: np.interp(yy, ycum, xs)
res1 = {}
T = 2000
for m in (0.1, 0.3, 0.6):
    y0 = 2048.0
    yc, _ = run(packet(m, y0, 30), coin(m), T)
    dev = np.max(abs(yc - yc[0]))
    xc = y_to_x(yc - yc[0] + ycum[np.searchsorted(xs, 50.0)])
    res1[f'rest_m{m}'] = float(dev)
    P(f'(a) massive m={m}: max |y_c(t)-y_c(0)| over {T} ticks = {dev:.2e} places (a packet at rest; x(y) is a readout of the same y)')
# light speed in x
x_start = 50.0; iy = np.searchsorted(xs, x_start); yc0 = ycum[iy]
psi0 = packet(0.0, 800.0, 30, q0=0.4)
yc, _ = run(psi0, coin(0.0), 1500)
vy = (yc[1500] - yc[0]) / 1500
P(f'(b) light: dy/dt = {vy:.12f} places/tick (a place a tick, exact up to packet spread)')
for xx in (20.0, 50.0, 100.0, 400.0):
    ii = np.searchsorted(xs, xx)
    P(f'    coordinate speed dx/dt at x={xx}: 1/psi^2 = {1/psi2[ii]:.6f}  (= dx/dy times dy/dt, dx/dy = 1/psi^2)')
RES['ruler_only_rest_displacement'] = res1; RES['light_vy'] = float(vy)
P('(c) PROOF (two lines): the step is the same unitary U_e at every place, so it commutes with translation in the place')
P('    coordinate y; psi(y,t)=sum_k phi(k) exp(i k y - i w(k) t) has centroid velocity <dw/dk> = 0 for a packet with <k>=0. x(y) with')
P('    dx = dy/psi^2 is a relabelling of places: no force, no redshift (frequency per tick is w(k) at every place). Flat space in y.')
P('    3D by hand (known, from memory): a ray with index n = psi^2 = (1+u)^2 ~ 1 + 2u = 1 + M/r bends by int d_b n ds = 2M/b: half of 4M/b.')
P('    A body at rest: H = w(p/psi^2), dH/dx = 0 at p = 0: no force.')

# ---------------------------------------------------------------- 2. pair as a light clock
P('\n=== 2. A PAIR AS A LIGHT CLOCK (two light-like walkers bouncing, one place per tick) ===')
def pair_rate(Lp, T=40000):
    r, l = 0, Lp; dr, dl = +1, -1; meet = 0; pr = r - l
    for t in range(T):
        r += dr; l += dl
        if r >= Lp: r = Lp; dr = -1
        if r <= 0: r = 0; dr = +1
        if l >= Lp: l = Lp; dl = -1
        if l <= 0: l = 0; dl = +1
        cur = r - l
        if cur == 0 or cur * pr < 0: meet += 1
        pr = cur
    return meet / T
xs2, ycum2, psi2b = xmap(30.0)
res2 = {}
Lfix = 200
D = 200.0
Lfarp = int(round(ycum2[np.searchsorted(xs2, 1000 + D/2)] - ycum2[np.searchsorted(xs2, 1000 - D/2)]))
rfar = pair_rate(Lfarp)
for xx in (-300.0, -100.0, 100.0, 300.0, 1000.0):
    ii = np.searchsorted(xs2, xx)
    i0 = np.searchsorted(xs2, xx - D / 2); i1 = np.searchsorted(xs2, xx + D / 2)
    Lx = int(round(ycum2[i1] - ycum2[i0]))
    ri = pair_rate(Lfix); rii = pair_rate(Lx)
    pp = psi2b[ii]
    P(f'x={xx:7.1f} psi^2={pp:.4f} | (i) fixed {Lfix} places: rate {ri:.6f} /tick | (ii) fixed D={D} in x ({Lx} places): rate {rii:.6f}, rate/rate(far)={rii/rfar:.4f}, psi^2(far)/psi^2={psi2b[np.searchsorted(xs2,1000.0)]/pp:.4f}, 1/psi^2={1/pp:.4f}, N=(1-u)/(1+u)={(1-(np.sqrt(pp)-1))/np.sqrt(pp):.4f}')
    res2[str(xx)] = [ri, rii, 1 / pp]
RES['pair'] = res2
P('(i) is the same everywhere: no clock. (ii) gives about 1/psi^2 (1 - 2u at first order) but D in x has to be fixed by something outside the')
P('    one-place-a-tick rule (nothing in the model does it): it is a ruler in x, i.e. a second clock rule in disguise.')

# ---------------------------------------------------------------- 3. coherent fields
P('\n=== 3. A STATIC CROWD AS A COHERENT 2x2 AT EACH PLACE (matter walker, one place a tick) ===')
M = 6.0; d0 = 150; y0 = YS + d0; T = 200; sig = 20.0
u = u_of(y, M); du0 = du_of(y0, M); aN = 2 * du0
P(f'field u=M/(2 d), M={M}, packet at d={d0} (u={u_of(y0,M):.4f}), sigma={sig}, T={T}; Newton a_N = 2 u\' = {aN:.4e} places/tick^2 (N~1-2u; V=-2mu)')
P('ratio R = a_measured / a_N (negative = away from the dense region). Fit y_c = y0 + a t^2/2 + b t^4, field off subtracted.')
res3 = {}
def fit3(yc):
    t = np.arange(len(yc), dtype=float)
    X = np.stack([t, t ** 2 / 2, t ** 4], 1)
    return np.linalg.lstsq(X, yc - yc[0], rcond=None)[0]
def measure(m, Afield, q0=0.0):
    """released at rest: q0 is tuned (kinetic momentum zero: initial velocity < 1e-7)"""
    for it in range(5):
        psi = packet(m, y0, sig, q0)
        yc, _ = run(psi, Afield, T)
        v0, a, b = fit3(yc)
        if abs(v0) < 1e-8: break
        q0 -= v0 * np.tan(m)
    return a
rows = []
for m in (0.1, 0.3, 0.6):
    base = measure(m, coin(m))
    for g in (+2.0, -2.0):
        for name, fn in (('a turn-back', F_a), ('b same phase', F_b), ('c opp. phase', F_c), ('d event-of-two', F_d)):
            F = fn(g * u)
            a = measure(m, mm(F, coin(m))) - base
            R = a / aN
            rows.append((name, m, g, R))
            pred = {'a turn-back': -(g / 2) * 1 / np.tan(m), 'b same phase': -(g / 2) / np.tan(m), 'c opp. phase': 0.0, 'd event-of-two': np.nan}[name]
            P(f'  {name:15s} m={m} g={g:+.0f}: R = {R:+.4f}   (hand: {pred:+.4f})')
            res3[f'{name}|m={m}|g={g}'] = float(R)
# (e) own-partner meetings: mu = m N
Nf = lambda uu: (1 - uu) / (1 + uu)
P('(e) the body\'s own coin applied less often in the field: mu(y) = m N(y), N=(1-u)/(1+u) (coherent, mean field):')
for m in (0.1, 0.3, 0.6):
    base = measure(m, coin(m))
    mu = m * Nf(u)
    a = measure(m, coin(mu)) - base
    Nn = (1 - u_of(y0, M)) / (1 + u_of(y0, M))
    dN = (Nf(u_of(y0 + 1, M)) - Nf(u_of(y0 - 1, M))) / 2
    hand = -(m * dN) / np.tan(m * Nn)  # -mu' cot mu
    P(f'  m={m}: a/a_N = {a/aN:.4f}; hand -mu\' cot mu / a_N = {hand/aN:.4f};  clock-rule value m cot m * (N\'/ (2u\')) = {m/np.tan(m)*dN/du0/2:.4f}')
    res3[f'e|m={m}'] = float(a / aN)
for m in (0.3,):
    base = measure(m, coin(m)); mu = m * (1 - 2 * u)
    a = measure(m, coin(mu)) - base
    P(f'  linear mu = m(1-2u), m={m}: a/a_N = {a/aN:.4f}')
# (e) light: m=0, q0=0.4 R-mover
psi = packet(0.0, y0 - 600, 30, q0=0.4)
yc, _ = run(psi, coin(0.0 * u), 600)
P(f'(e) light m=0: nothing in the coin to change: dy/dt = {(yc[-1]-yc[0])/600:.8f} (exactly the free value); the field does not touch it')
for name, fn in (('a', F_a), ('d', F_d), ('b', F_b), ('c', F_c)):
    psiL = packet(0.0, YS - 300, 20, q0=0.4)
    A = mm(fn(2.0 * u_of(y, 6.0)), coin(0.0))
    yc, ps = run(psiL, A, 700)
    Pn = abs(ps[0]) ** 2 + abs(ps[1]) ** 2
    refl = np.sum(Pn[y < YS - 100]); trans = np.sum(Pn[y > YS - 100])
    # speed before reaching the field: first 100 ticks
    v1 = (yc[100] - yc[0]) / 100
    P(f'  light (m=0) in form {name}: initial speed {v1:.5f}, after 700 ticks: weight left behind y<{int(YS-100)}: {refl:.4f}; centroid {yc[-1]-yc[0]:.1f}')
RES['field_forms'] = res3

# ---- the strong field fall of (e) against the clock rule (CRY-1205 point law) and Newton
P('\n--- (e) in a strong field against the clock rule (point trajectories from Hamilton; packet for (e)) ---')
def wk(kk, mu): return np.arccos(np.clip(np.cos(mu) * np.cos(kk), -1, 1))
def traj(kind, m, M, d0, T):
    def Nfun(yy): return Nf(u_of(yy, M))
    def dN(yy):
        uu = u_of(yy, M); return -2 / (1 + uu) ** 2 * du_of(yy, M)
    def rhs(t, s):
        yy, kk = s; Nn = Nfun(yy); w_ = wk(kk, m * Nn if kind == 'e' else m); sw = np.sin(w_)
        if kind == 'clock':
            return [Nn * np.cos(m) * np.sin(kk) / sw, -dN(yy) * w_]
        mu = m * Nn
        return [np.cos(mu) * np.sin(kk) / sw, -(np.sin(mu) * np.cos(kk) / sw) * m * dN(yy)]
    sol = solve_ivp(rhs, [0, T], [YS + d0, 0.0], method='DOP853', rtol=1e-11, atol=1e-11, dense_output=True)
    return sol
Ms, ds, Ts, m = 60.0, 400, 800, 0.3
us = u_of(YS + ds, Ms)
P(f'M={Ms}, d={ds}: u={us:.3f}, N0={Nf(us):.4f}')
se = traj('e', m, Ms, ds, Ts); sc = traj('clock', m, Ms, ds, Ts)
us_ = u_of(y, Ms)
psi = packet(m, YS + ds, 20.0); yc_e, _ = run(psi, coin(m * Nf(us_)), Ts)
for t in (200, 400, 600, 800):
    yN = -0.5 * 2 * abs(du_of(YS + ds, Ms)) * t * t
    P(f'  t={t}: displacement  clock-rule point {se.sol(t)[0]*0 + sc.sol(t)[0]-(YS+ds):+9.3f} | (e) point {se.sol(t)[0]-(YS+ds):+9.3f} | (e) packet {yc_e[t]-(YS+ds):+9.3f} | Newton const-a {yN:+9.3f}')
RES['strong'] = {str(t): [float(sc.sol(t)[0] - YS - ds), float(se.sol(t)[0] - YS - ds), float(yc_e[t] - YS - ds)] for t in (200, 400, 600, 800)}
# speed law
ee = traj('e', m, Ms, ds, 800)
P('  speed law check (point): (e) v^2 vs (cos^2 mu - cos^2 mu0)/sin^2 mu0 and vs CRY-1205 clock-rule law:')
for t in (300, 500, 800):
    yy = ee.sol(t)[0]; v = ee.sol(t)[1]; Nn = Nf(u_of(yy, Ms))
    mu = m * Nn; mu0 = m * Nf(us)
    kk = ee.sol(t)[1]; w_ = wk(kk, mu); vg = np.cos(mu) * np.sin(kk) / np.sin(w_)
    P(f'   t={t}: v^2={vg**2:.5f}  formula (e) {(np.cos(mu)**2-np.cos(mu0)**2)/np.sin(mu0)**2:.5f}  Einstein 1-N^2/N0^2 {1-(Nn/Nf(us))**2:.5f}  CRY-1205 {1-np.sin(m)**2/np.sin(m*Nf(us)/Nn)**2:.5f}')

# ---- quenched random version of (e)
P('\n--- (e) quenched: each place occupied by a field chi with probability p=2u(y); coin applied only at empty places (paired with uniform-p control) ---')
rng = np.random.default_rng(1898)
m = 0.3; nr = 240
diffs = []
for r in range(nr):
    rr = rng.random(n)
    occ = rr < 2 * u; occc = rr < 2 * u_of(y0, M)
    mf = m * (~occ); mc = m * (~occc)
    psi = packet(m, y0, sig)
    y1, _ = run(psi, coin(mf), T); y2, _ = run(psi, coin(mc), T)
    diffs.append(accel(y1, T) - accel(y2, T))
diffs = np.array(diffs)
P(f'  m={m}: a/a_N = {diffs.mean()/aN:.3f} +- {diffs.std(ddof=1)/np.sqrt(nr)/abs(aN):.3f}  (mean over {nr} realisations; coherent mean-field value above)')
RES['quenched'] = [float(diffs.mean() / aN), float(diffs.std(ddof=1) / np.sqrt(nr) / abs(aN))]

# ---------------------------------------------------------------- 4. classical tests, Hamiltonians of the reductions
import math
P('\n=== 4. WEAK-FIELD TESTS (Hamiltonians of the reductions; 2D plane; isotropic u=M/(2r)) ===')
Mw = 1e-3
def Nc(r): u_ = Mw / (2 * r); return (1 - u_) / (1 + u_)
def psi_(r): return 1 + Mw / (2 * r)
def Hlight(kind):
    def H(x0, x1, p0, p1):
        r = math.hypot(x0, x1); pn = math.hypot(p0, p1)
        n_ = psi_(r) ** 2 / (Nc(r) if kind == 'both' else 1.0)
        return pn / n_
    return H
def Hbody(kind):
    def H(x0, x1, p0, p1):
        r = math.hypot(x0, x1); pp2 = (p0 * p0 + p1 * p1) / psi_(r) ** 4
        if kind == 'einstein': return Nc(r) * math.sqrt(pp2 + 1.0)
        if kind == 'e': return math.sqrt(pp2 + Nc(r) ** 2)
    return H
def hamilton(Hf, x0, p0, T, events=None, rtol=1e-12):
    e = 1e-6
    def rhs(t, s):
        a, b, c, d = s
        gx0 = (Hf(a + e, b, c, d) - Hf(a - e, b, c, d)) / (2 * e)
        gx1 = (Hf(a, b + e, c, d) - Hf(a, b - e, c, d)) / (2 * e)
        gp0 = (Hf(a, b, c + e, d) - Hf(a, b, c - e, d)) / (2 * e)
        gp1 = (Hf(a, b, c, d + e) - Hf(a, b, c, d - e)) / (2 * e)
        return [gp0, gp1, -gx0, -gx1]
    return solve_ivp(rhs, [0, T], list(x0) + list(p0), method='DOP853', rtol=rtol, atol=1e-13, events=events)
Lr = 400.0; defl = {}
for kind in ('ruler', 'both'):
    sol = hamilton(Hlight(kind), [-Lr, 1.0], [1.0, 0.0], 2 * Lr * 1.1)
    pf = sol.y[2:, -1]; ang = abs(math.atan2(pf[1], pf[0]))
    defl[kind] = ang
    P(f'light, {kind}: deflection = {ang:.4e}; / (4M/b) = {ang/(4*Mw):.4f}  (b=1, start 400 away; finite-range error ~ b/L)')
RES['bending'] = {k_: float(v / (4 * Mw)) for k_, v in defl.items()}
def periapsis_shift(kind):
    Hf = Hbody(kind); ra = 1.0; vc = math.sqrt(Mw / ra)
    p0 = [0.0, 0.85 * vc * psi_(ra) ** 4]
    def ev(t, s): return s[0] * s[2] + s[1] * s[3]
    ev.direction = 1.0
    sol = hamilton(Hf, [ra, 0.0], p0, 1300.0, events=[ev], rtol=1e-12)
    ye = sol.y_events[0]
    ang = np.array([math.atan2(s[1], s[0]) for s in ye]); rs = [math.hypot(s[0], s[1]) for s in ye]
    return ang, rs
for kind in ('einstein', 'e'):
    ang, rs = periapsis_shift(kind)
    if len(ang) >= 3:
        d_ = np.diff(ang); shift = np.mean((d_ + np.pi) % (2 * np.pi) - np.pi) * -1.0 if False else np.mean(np.mod(d_ + np.pi, 2 * np.pi) - np.pi)
        rp = np.mean(rs); pl = 2 * 1.0 * rp / (1.0 + rp); ein = 6 * np.pi * Mw / pl
        P(f'periapsis shift per orbit, H={kind}: {shift:.5e} rad;  Einstein 6 pi M/p = {ein:.5e}; ratio {shift/ein:.4f}  (r_peri={rp:.4f}, {len(ang)-1} orbits)')
        RES[f'perihelion_{kind}'] = float(shift / ein)
    else:
        P(f'periapsis events for {kind}: {len(ang)} (too few)')
P('ruler only (no clock): no force at rest; bound orbits of bodies do not exist at Newtonian speeds (force ~ v^2).')
json.dump(RES, open(os.path.join(HERE, 'results.json'), 'w'), indent=1, default=float)
