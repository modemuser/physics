"""Run 1667: light bending as an actual walk. Hold-by-arrival unitary Dirac walk on a chain of nodes, four rules (a)-(d),
eikonal 2D deflection for the walks' local laws, first-order/second-order bookkeeping in shares, Gauss law on a stretched net, horizon.
Units: node side 1, c = 1 per tick for the free node walk (the 1666 convention c=1/2 only changes the scale, K and ratios are scale free).
Usage: python run.py [part ...]   parts: s1 s2 s3 s4 s5 s6
"""
import numpy as np, json, sys, os
import sympy as sp
from scipy.integrate import solve_ivp
OUT = {}
HERE = '<local-path>'

# ------------------------------------------------------------------ profile (node coordinates, 1D line or radius)
def prof(U):
    N = (2-U)/(2+U); psi = 1+U/2; L = psi**2
    return N, psi, L
SC = 1.0    # places per node link in flat space (resolution of the integer delays); set by s3
RULES = {   # name: (theta_node(m, L, N), D(L, N)); L = psi^2 per node link times SC
    'a': (lambda m, L, N: m+0*L,   lambda L, N: SC*L),
    'b': (lambda m, L, N: m*SC*L,  lambda L, N: SC*L),
    'c': (lambda m, L, N: m*SC*L,  lambda L, N: SC*L/N),
    'd': (lambda m, L, N: m+0*L,   lambda L, N: SC*L/N),
}
def dither(D):
    """real delays D_i >= 1 -> integer delays with the same running sum (error diffusion)"""
    c = np.cumsum(D); r = np.floor(c+0.5); r = np.r_[0.0, r]
    out = np.diff(r)
    assert out.min() >= 1, out.min()
    return out.astype(int)

# ------------------------------------------------------------------ S1 bookkeeping (sympy)
def s1():
    U = sp.symbols('U', positive=True); k, m = sp.symbols('k m', positive=True)
    N = (2-U)/(2+U); L = (1+U/2)**2
    res = {}
    forms = {'a': sp.sqrt(m**2+k**2)/L, 'b': sp.sqrt(m**2+k**2/L**2), 'c': N*sp.sqrt(m**2+k**2/L**2), 'd': N*sp.sqrt(m**2+k**2)/L}
    rest = {r: sp.series(sp.simplify(f.subs(k, 0)/m), U, 0, 3).removeO() for r, f in forms.items()}
    # light speed
    light = {r: sp.series(sp.simplify(sp.diff(f.subs(m, 0), k)), U, 0, 3).removeO() for r, f in forms.items()}
    res['rest_over_m'] = {r: str(v) for r, v in rest.items()}
    res['light_speed'] = {r: str(v) for r, v in light.items()}
    res['K_light'] = {r: float(-sp.diff(light[r], U).subs(U, 0)) for r in forms}
    res['fall_over_Newton_first_order'] = {r: float(-sp.diff(rest[r], U).subs(U, 0)) for r in forms}  # a/a_N = -d(E_rest/m)/dU
    # shares: omega = (1+U/2)/2, alpha = (1-U/2)/2 (budget one), clock N = alpha/omega, pairs (2 omega)^2
    om = (1+U/2)/2; al = (1-U/2)/2
    cands = {'ticks alpha / pairs (2w)^2': al/(2*om)**2,
             'ticks-per-bit N / pairs (2w)^2': (al/om)/(2*om)**2,
             'N alone (clock only, uniform places)': al/om,
             '1/(2w)^2 alone (ruler only)': 1/(2*om)**2,
             'alpha*omega / pairs': al*om/(2*om)**2,
             'alpha / (omega pairs) with pairs = (2w): length 2w': (al/om)/(2*om),
             'N^2 / (2w)^2': (al/om)**2/(2*om)**2,
             'N / (2w)^3 (a volume density of pairs)': (al/om)/(2*om)**3}
    target = N/L
    cr = {}
    for nm, e in cands.items():
        ser = sp.series(e, U, 0, 3).removeO()
        cr[nm] = dict(series=str(sp.expand(ser)), K=float(-sp.diff(ser, U).subs(U, 0)), exact_equals_target=bool(sp.simplify(e-target) == 0))
    res['shares_candidates'] = cr
    res['target_series'] = str(sp.expand(sp.series(target, U, 0, 3).removeO()))
    # Gauss law on the stretched net: div(grad n / L) = 0 with L = (2n/T)^2 => 1/n harmonic
    s = sp.symbols('s', positive=True)     # s = a/r
    psi_sc = 1/(1-s)                       # psi = 2n/T = 1/(1-s)
    Nsc = (2-psi_sc)/psi_sc
    UN = 2*s                                # Newton potential in the sense N = 1 - U_N at first order
    gtt = sp.expand(sp.series(Nsc**2, s, 0, 3).removeO())
    gij = sp.expand(sp.series(psi_sc**4, s, 0, 3).removeO())
    # PPN: g_tt = 1 - 2 UN + 2 beta UN^2 ; g_ij = 1 + 2 gamma UN + (3/2) delta UN^2
    beta = sp.solve(sp.Eq(gtt.coeff(s, 2), 2*sp.Symbol('b')*UN.coeff(s, 1)**2), sp.Symbol('b'))[0]
    gamma = sp.solve(sp.Eq(gij.coeff(s, 1), 2*sp.Symbol('g')*UN.coeff(s, 1)), sp.Symbol('g'))[0]
    res['gauss_self_consistent_net'] = dict(gtt=str(gtt), gij=str(gij), beta=float(beta), gamma=float(gamma))
    # isotropic Schwarzschild (harmonic psi): U = M/r, UN = U
    gtt0 = sp.expand(sp.series(N**2, U, 0, 3).removeO()); gij0 = sp.expand(sp.series(L**2, U, 0, 3).removeO())
    res['gauss_flat_net_isotropic'] = dict(gtt=str(gtt0), gij=str(gij0), beta=float(sp.solve(sp.Eq(gtt0.coeff(U, 2), 2*sp.Symbol('b')), sp.Symbol('b'))[0]),
                                           gamma=float(sp.solve(sp.Eq(gij0.coeff(U, 1), 2*sp.Symbol('g')), sp.Symbol('g'))[0]))
    # rule (c) with the hop N times ruler: exact coordinate speed vs Schwarzschild null speed; beta of N^2 on a flat-net harmonic field
    OUT['s1'] = res; print(json.dumps(res, indent=1)); return res

# ------------------------------------------------------------------ the unitary walk with holds
class Walk:
    """nodes i = 0..n-1, spinor (R, L), hold counter s = 0..hmax; hold h_i after ARRIVAL at node i (h_i + 1 = ticks between coins at i)."""
    def __init__(self, theta, h):
        self.n = len(h); self.h = np.asarray(h, int); self.hmax = int(self.h.max())
        self.th = np.asarray(theta, float)
        self.cc = np.cos(self.th); self.ss = 1j*np.sin(self.th)
        n = self.n
        self.R = np.zeros((self.hmax+1, n), complex); self.L = np.zeros((self.hmax+1, n), complex)
        self.hr = np.r_[self.h[1:], 0]      # destination hold for a move to i+1 (index i)
        self.hl = np.r_[0, self.h[:-1]]     # destination hold for a move to i-1
        self.idx = np.arange(n)
    def step(self):
        R, L = self.R, self.L
        Rn = np.zeros_like(R); Ln = np.zeros_like(L)
        Rn[:-1] = R[1:]; Ln[:-1] = L[1:]          # countdown s -> s-1
        a = self.cc*R[0] + self.ss*L[0]; b = self.ss*R[0] + self.cc*L[0]   # coin on active
        i = self.idx
        ok = i < self.n-1
        np.add.at(Rn, (self.h[i[ok]+1], i[ok]+1), a[ok])
        ok = i > 0
        np.add.at(Ln, (self.h[i[ok]-1], i[ok]-1), b[ok])
        self.R, self.L = Rn, Ln
    def launch(self, env):
        """start in the lowest delay-line branch: amplitude in every hold slot s = 0..h_i with the Floquet phase lam^s, lam = exp(i theta_i / D_i) (the k = 0 positive eigenstate of coin and holds)"""
        D = self.h+1.0; lam = np.exp(1j*self.th/D)
        for s_ in range(self.hmax+1):
            m = self.h >= s_
            self.R[s_, m] = (env/np.sqrt(2*D)*lam**s_)[m]; self.L[s_, m] = (env/np.sqrt(2*D)*lam**s_)[m]
    def prob(self):
        return (np.abs(self.R)**2 + np.abs(self.L)**2).sum(0)

def Hcl(x, k, rule, m, M, hx=1e-3):
    """exact node-lattice law: E = arccos(cos th cos k)/D, th, D from the rule, profile U = M/x"""
    def f(x):
        U = M/x; N, psi, L = prof(U)
        th = RULES[rule][0](m, L, N); D = RULES[rule][1](L, N)
        return th, D
    th, D = f(x)
    return np.arccos(np.clip(np.cos(th)*np.cos(k), -1, 1))/D

def ensemble(rule, m, M, x0, sx, T, n=1500, seed=1):
    """classical ensemble (Wigner Gaussian, sigma_k = 1/(2 sx)) of H = E(x,k); RK4; returns mean x at T and at 0"""
    rng = np.random.default_rng(seed)
    x = x0 + sx*rng.standard_normal(n); k = (1/(2*sx))*rng.standard_normal(n)
    def dH(x, k):
        e = 1e-5
        dk = (Hcl(x, k+e, rule, m, M)-Hcl(x, k-e, rule, m, M))/(2*e)
        dx = (Hcl(x+1e-3, k, rule, m, M)-Hcl(x-1e-3, k, rule, m, M))/2e-3
        return dk, -dx
    dt = 0.5*SC; out = []
    for s in range(int(T*SC/dt)):
        a1, b1 = dH(x, k); a2, b2 = dH(x+0.5*dt*a1, k+0.5*dt*b1); a3, b3 = dH(x+0.5*dt*a2, k+0.5*dt*b2); a4, b4 = dH(x+dt*a3, k+dt*b3)
        x = x+dt/6*(a1+2*a2+2*a3+a4); k = k+dt/6*(b1+2*b2+2*b3+b4)
    return x.mean()

def run_fall(rule, m, M=100., x0=500., sx=30., T=500, nn=1000, xs=150.):
    T = int(T*SC)
    xg = xs+np.arange(nn).astype(float)
    U = M/xg; N, psi, L = prof(U)
    th = RULES[rule][0](m, L, N); D = RULES[rule][1](L, N); h = dither(D)-1
    w = Walk(th, h)
    env = np.exp(-(xg-x0)**2/(4*sx**2)); env /= np.sqrt((env**2).sum())
    w.launch(env)
    xs_t = []
    for t in range(T):
        w.step()
    p = w.prob(); pn = p.sum(); xm = (p*xg).sum()/pn
    p0 = env**2
    return xm, (p*(xg-xm)**2).sum()**0.5/pn**0.5, pn

# ------------------------------------------------------------------ S2: uniform Bloch check by the walk itself
def s2():
    res = {}
    # one-period unitary on a ring with twisted phase: states R,L with hold counters; uniform theta, integer hold h.
    for (th, h) in [(0.2, 0), (0.2, 2), (0.5, 3), (0.1, 1)]:
        D = h+1
        for kk in [0.0, 0.3]:
            n = 16
            w = Walk(np.full(n, th), np.full(n, h))
            # periodic ring: override step with wrap (use own small implementation)
            dim = 2*(h+1)
            U = np.zeros((dim, dim), complex)
            # state index: comp*(h+1)+s ; twisted Bloch: moving right multiplies by e^{-ik}, left by e^{+ik} (plane wave amplitude e^{ikx})
            def idx(c, s): return c*(h+1)+s
            cc, ss = np.cos(th), 1j*np.sin(th)
            for c in range(2):
                for s in range(h+1):
                    if s > 0: U[idx(c, s-1), idx(c, s)] += 1
                    else:
                        # coin then move; incoming plane wave: amplitude at i+1 from i: phase e^{-ik}(for R), e^{+ik} (for L)
                        for c2 in range(2):
                            amp = cc if c2 == c else ss
                            ph = np.exp(-1j*kk) if c2 == 0 else np.exp(1j*kk)
                            U[idx(c2, h), idx(c, 0)] += amp*ph
            assert np.allclose(U.conj().T@U, np.eye(dim))
            ev = np.sort(np.angle(np.linalg.eigvals(U)))
            En = np.arccos(np.cos(th)*np.cos(kk))
            pred = sorted([((s*En+2*np.pi*j+np.pi)%(2*np.pi)-np.pi)/D for s in (+1, -1) for j in range(D)])
            pred = np.sort([(((s*En+2*np.pi*j)/D)+np.pi) % (2*np.pi)-np.pi for s in (+1, -1) for j in range(D)])
            res[f'th={th},h={h},k={kk}'] = dict(lowest_branch_phase=float(np.min(np.abs(ev))), predicted_E_over_D=float(En/D), max_dev_all_branches=float(np.max(np.abs(ev-pred))))
    OUT['s2'] = res; print(json.dumps(res, indent=1)); return res

# ------------------------------------------------------------------ S3: fall of a packet under each rule; real walk vs classical ensemble of the same H
def s3():
    global SC
    SC = float(os.environ.get('SC', '10'))
    res = {'SC': SC}
    for rule in 'abcd':
        for th0 in (0.1, 0.2, 0.4):
            m = th0 if rule in 'ad' else th0/SC
            xm, wd, pn = run_fall(rule, m); xf, _, _ = run_fall(rule, m, M=1e-12)
            xm = xm-(xf-500)     # subtract the free walk's own drift (zitterbewegung of the not-quite-eigenstate start), as run 1643 did
            xe = ensemble(rule, m, 100., 500., 30., 500)
            res[f'{rule} theta0={th0}'] = dict(dx_walk=float(xm-500), dx_ens=float(xe-500), ratio=float((xm-500)/(xe-500)) if abs(xe-500) > 1e-9 else None, norm=float(pn))
            print(rule, th0, res[f'{rule} theta0={th0}'], flush=True)
    OUT['s3'] = res; return res

# ------------------------------------------------------------------ S3b: first-order fall a/a_N of the point particle for each rule from the exact node law (small U, k=0)
def s3b():
    res = {}
    for rule in 'abcd':
        for m in (0.01, 0.05, 0.2, 0.4):
            M = 1.0; x = 1e4   # U = 1e-4: first order
            e = 1e-2
            f = lambda xx: Hcl(xx, 0.0, rule, m, M)
            force = -(f(x+e)-f(x-e))/(2*e)
            kk = 1e-3; inv_in = (Hcl(x, kk, rule, m, M)+Hcl(x, -kk, rule, m, M)-2*Hcl(x, 0.0, rule, m, M))/kk**2   # d2E/dk2 = 1/inertia
            a = force*inv_in
            res[f'{rule} m={m}'] = float(a/(M/x**2))
    OUT['s3b'] = res; print(json.dumps(res, indent=1)); return res

# ------------------------------------------------------------------ S4: 2D eikonal: light and bodies at speeds under each rule's local law
def eik(rule, m, v, M=2e-3, b=20.0):
    U = sp.symbols('U'); kk2 = sp.symbols('kk2')
    N, psi, L = prof(U)
    a_ = {'a': (1/L, 1, 1), 'b': (1, 1, 1/L), 'c': (N, 1, 1/L), 'd': (N/L, 1, 1)}[rule]   # (clock factor, mass coeff, hop coeff)
    E = a_[0]*sp.sqrt((m*a_[1])**2 + (a_[2])**2*kk2) if m > 0 else a_[0]*a_[2]*sp.sqrt(kk2)
    # careful: rule (a): sqrt(m^2+k^2)/L ; (b): sqrt(m^2 + k^2/L^2) -> clock 1, hop 1/L ; (c) N sqrt(m^2 + k^2/L^2) ; (d) N sqrt(m^2+k^2)/L ; all as clock*sqrt(m^2 + hop^2 k^2) with hop=1 or 1/L
    if rule == 'a': E = (1/L)*sp.sqrt(m**2+kk2)
    if rule == 'b': E = sp.sqrt(m**2+kk2/L**2)
    if rule == 'c': E = N*sp.sqrt(m**2+kk2/L**2)
    if rule == 'd': E = (N/L)*sp.sqrt(m**2+kk2)
    dEdU = sp.lambdify((U, kk2), sp.diff(E, U), 'numpy'); dEdk2 = sp.lambdify((U, kk2), sp.diff(E, kk2), 'numpy'); Ef = sp.lambdify((U, kk2), E, 'numpy')
    def H(x, k):
        r = np.linalg.norm(x); Uu = M/r; k2 = k@k
        return dEdk2(Uu, k2)*2*k, -dEdU(Uu, k2)*(-M/r**2)*x/r
    X = 300*b; x0 = np.array([-X, b]); k0 = np.array([(m*v/np.sqrt(1-v*v)) if m > 0 else 1.0, 0.0])
    # energy at infinity E_inf = Ef(0,k0^2): hold E, solve k0 so that the far state is the free one (start at -X where U = M/X ~ 1e-6 (tiny) ; ignore)
    def rhs(t, y):
        dx, dk = H(y[:2], y[2:4]); return np.r_[dx, dk]
    ev = lambda t, y: y[0]-X; ev.terminal = True; ev.direction = 1
    v0 = H(x0, k0)[0]; vv = np.linalg.norm(v0)
    sol = solve_ivp(rhs, [0, 3*2*X/vv], np.r_[x0, k0], method='DOP853', rtol=1e-12, atol=1e-13, events=ev)
    y = sol.y_events[0][0]; v1 = H(y[:2], y[2:4])[0]
    ang = np.arctan2(v1[1], v1[0])-np.arctan2(v0[1], v0[0])
    alpha = -ang            # toward the mass (below the line y=b means... sign: mass at origin, ray at y=b>0 bends toward -y)
    vinf = np.linalg.norm(H(np.array([-1e9, 0.0]), k0)[0])
    aN = 2*M/(b*vinf**2)
    return alpha, vinf, alpha/aN, sol.y_events[0][0][0]

def s4():
    res = {}
    for rule in 'abcd':
        r = {}
        al, vinf, ratio, _ = eik(rule, 0.0, 1.0)
        r['light_K'] = float(ratio)       # light: Newton at v=1 is K=1 (alpha_N = 2M/b)
        for v in (0.3, 0.6, 0.9):
            al, vinf, ratio, _ = eik(rule, 0.1, v)
            r[f'body v={v} (measured v {vinf:.3f})'] = float(ratio)
        res[rule] = r; print(rule, r, flush=True)
    OUT['s4'] = res; return res

# ------------------------------------------------------------------ S5: Shapiro transit in the real walk along the line at impact parameter b, and the horizon
def s5():
    res = {}
    M = 0.5; b = 20.0
    xg = np.arange(-6000, 6001).astype(float)
    U = M/np.sqrt(xg**2+b**2); N, psi, L = prof(U)
    for rule in 'abcd':
        D = RULES[rule][1](L, N); h = dither(D)-1
        w = Walk(np.zeros(len(xg)), h)
        # massless right mover launched at the left end: transit by the real walk
        w.R[0, 0] = 1.0
        t = 0
        while True:
            w.step(); t += 1
            if abs(w.R[:, -1]).sum() > 0.5: break
        # reference: free chain with U=0 takes len-1 ticks
        dt = t-(len(xg)-1)
        # first order: dt = kappa * integral U dx = kappa * M * ln(...)
        ref = (U).sum()
        res[rule] = dict(delay_ticks=int(dt), sumU=float(ref), delay_over_sumU=float(dt/ref), sum_D_minus_1=float((D-1).sum()))
        print(rule, res[rule], flush=True)
    # (note: transit counted from node 0 to node n-1: (n-1) coins)
    OUT['s5'] = res; return res

def s6():
    res = {}
    M = 2.0; rh = M/2
    # nodes x_i = rh*(1 + eps_i): spacing delta; massless walker moving INTO the horizon from far: arrival time at node i (real walk checked on a short case)
    delta = 0.01*rh; xs = rh + delta*np.arange(1, 4001)           # 0.01 rh .. 40 rh
    U = M/xs; N, psi, L = prof(U); D = L/N
    # time to travel from the far end (index 3999) in to index j: sum of D over j..3998 (moving to lower x): reverse the chain: walker moves right in reversed order
    D_rev = D[::-1]; h = dither(D_rev)-1
    # real walk of the first 600 nodes into the horizon (reversed chain) as a check against the sum
    n_chk = 600
    w = Walk(np.zeros(n_chk), h[-n_chk-1:-1] if False else h[:n_chk])
    w.R[0, 0] = 1.0; t = 0
    while abs(w.R[:, -1]).sum() < 0.5:
        w.step(); t += 1
    res['walk_vs_sum_first600'] = dict(ticks=int(t), sum_h_plus1=int(h[1:n_chk].sum()))
    # arrival time against the distance eps = (x - rh)/rh from the horizon
    eps = (xs-rh)/rh
    # cumulative time from far to node j
    tt = np.cumsum(D_rev)  # tt[i] = time to be AT reversed node i (plus the first)
    eps_rev = eps[::-1]
    # fit t vs ln(1/eps) over eps from 0.5 to 0.02
    sel = (eps_rev > 0.02) & (eps_rev < 0.5)
    A = np.polyfit(np.log(1/eps_rev[sel]), tt[sel], 1)
    res['dt_dln_inv_eps'] = float(A[0]); res['predicted_8rh'] = 8*rh; res['predicted_4M'] = 4*M
    # Schwarzschild tortoise in isotropic coordinates (exact): integral of (1+U/2)^3/(1-U/2) dx numerically for comparison
    from scipy.integrate import quad
    f = lambda x: (1+M/(2*x))**3/(1-M/(2*x))
    ex = [quad(f, x1, x2)[0] for x1, x2 in [(xs[-1], xs[0])]]
    res['sum_D_over_dx_vs_quad'] = dict(sum=float(D.sum()*delta), quad=float(ex[0]))
    res['time_to_nearest_node_eps0.01'] = float(tt[-1]); res['time_to_eps0.1'] = float(tt[np.argmin(abs(eps_rev-0.1))]); res['time_to_eps1'] = float(tt[np.argmin(abs(eps_rev-1.0))])
    # divergence: halving eps adds 8 rh ln 2 each time
    OUT['s6'] = res; print(json.dumps(res, indent=1)); return res

# ------------------------------------------------------------------ S7: Gauss law on a stretched net (discrete radial shells), and the uniform-net control (rule e)
def s7():
    from scipy.optimize import fsolve
    res = {}
    a = 8.0; r = np.arange(40, 441).astype(float); R = len(r)
    ana = 1/(1-a/r)               # psi = 2n/T, n(inf) = T/2: stretched-net solution 1/psi = 1 - a/r
    iso = 1+a/r                   # flat-net harmonic solution
    Phi = None
    def resid(n):
        rm = 0.5*(r[1:]+r[:-1]); Lm = (0.5*(n[1:]+n[:-1]))**2
        flux = rm**2*(n[1:]-n[:-1])/Lm        # same for every shell link in the static state
        out = np.diff(flux)                   # conservation at interior shells
        return np.r_[out, n[-1]-ana[-1], flux[0]-(0.5*(r[0]+r[1]))**2*(ana[1]-ana[0])/(0.5*(ana[0]+ana[1]))**2]
    n0 = iso.copy()
    n = fsolve(resid, n0, xtol=1e-13)
    res['max |n - stretched analytic 1/(1-a/r)|'] = float(np.max(abs(n-ana)))
    res['max |n - flat-net harmonic 1+a/r|'] = float(np.max(abs(n-iso)))
    res['n at r=40 (stretched solve / analytic / harmonic)'] = [float(n[0]), float(ana[0]), float(iso[0])]
    OUT['s7'] = res; print(json.dumps(res, indent=1)); return res


if __name__ == '__main__':
    parts = sys.argv[1:] or ['s1', 's2', 's3b', 's4', 's5', 's6', 's3']
    for p in parts:
        globals()[p]()
        json.dump(OUT, open(HERE+'results_'+p+'.json', 'w'), indent=1, default=float)

