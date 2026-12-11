"""Run 1664: T1 (light bending, Shapiro, redshift by eikonal rays), T2 (equivalence numbers), T4 (dispersion expansions).
Units: cube side 1, c = 1/2. Count profile of run 1636/1643: N = (2-U)/(2+U), U = M/r (cube units, M geometric = G M_phys / c^2).
Rules (see lab_notes): R1 = run 1643 (only the mass phase follows the clock), R2 = clock on everything, R3 = N^2 on the hop speed.
"""
import numpy as np, json, sys, itertools
from scipy.integrate import solve_ivp
C0 = 0.5
OUT = {}

# ---------------------------------------------------------------- dispersions
def theta(k):
    P = np.prod(np.cos(k)); return 0.5*np.arccos(np.clip(P, -1, 1))
def gtheta(k):
    c = np.cos(k); s = np.sin(k); P = np.prod(c)
    den = np.sqrt(max(1-P*P, 1e-300))
    return 0.5*np.array([s[a]*np.prod(np.delete(c, a)) for a in range(3)])/den
def omega_s(k): return np.arccos(np.prod(np.cos(np.asarray(k)/2)))
# body (run 1621 form): cos E = cos th sqrt((1+Gamma)/4)
def Gam(k):
    c = np.cos(k); return c[0]*c[1]+c[0]*c[2]+c[1]*c[2]
def Ebody(k, th):
    s = np.sqrt((1+Gam(k))/4); return np.arccos(np.cos(th)*s)
def gEbody(k, th):
    c = np.cos(k); sn = np.sin(k); s = np.sqrt((1+Gam(k))/4)
    E = np.arccos(np.cos(th)*s); sE = np.sin(E)
    dG = np.array([-sn[0]*(c[1]+c[2]), -sn[1]*(c[0]+c[2]), -sn[2]*(c[0]+c[1])])
    ds = dG/(8*s)
    dk = -np.cos(th)*ds/sE
    dth = np.sin(th)*s/sE
    return dk, dth

# ---------------------------------------------------------------- field
def fieldN(x, M):
    r = np.linalg.norm(x); U = M/r
    N = (2-U)/(2+U); dN = 4*M/((2+U)**2*r**2)
    return N, dN*x/r
def cGR(x, M):
    r = np.linalg.norm(x); U = M/r; psi = 1+U/2
    c = (1-U/2)/psi**3
    dc_dU = -0.5/psi**3 - 1.5*(1-U/2)/psi**4
    return c, dc_dU*(-M/r**2)*x/r

# ---------------------------------------------------------------- Hamiltonians: return H, dH/dk, dH/dx
def make_H(rule, M, nu=None, cont=False):
    if rule == 'R1light':        # light under the run-1643 rule: no coupling
        return lambda x, k: (theta(k), gtheta(k), np.zeros(3))
    if rule == 'R2light':        # H = N theta(k)
        def f(x, k):
            N, gN = fieldN(x, M); return N*theta(k), N*gtheta(k), theta(k)*gN
        return f
    if rule == 'R3light':        # H = N^2 theta(k)
        def f(x, k):
            N, gN = fieldN(x, M); return N**2*theta(k), N**2*gtheta(k), 2*N*theta(k)*gN
        return f
    if rule == 'GRlight':        # exact isotropic Schwarzschild null speed N/psi^2
        def f(x, k):
            c, gc = cGR(x, M); return c*theta(k), c*gtheta(k), theta(k)*gc
        return f
    if cont:                     # bodies, continuum: E^2 = m^2 N^a + c^2 k^2 f
        m = nu
        if rule == 'R1body':     # E^2 = (m N)^2 + c^2 k^2
            def f(x, k):
                N, gN = fieldN(x, M); E = np.sqrt((m*N)**2+C0**2*(k@k))
                return E, C0**2*k/E, m*m*N*gN/E
            return f
        if rule == 'R2body':     # E = N sqrt(m^2 + c^2 k^2)
            def f(x, k):
                N, gN = fieldN(x, M); e = np.sqrt(m*m+C0**2*(k@k))
                return N*e, N*C0**2*k/e, e*gN
            return f
        if rule == 'R3body':     # E^2 = (m N)^2 + N^4 c^2 k^2
            def f(x, k):
                N, gN = fieldN(x, M); kk = C0**2*(k@k); E = np.sqrt((m*N)**2+N**4*kk)
                return E, N**4*C0**2*k/E, (m*m*N*gN+2*N**3*kk*gN)/E
            return f
    if rule == 'R1body_lat':     # run 1643 lattice law, th = nu N
        def f(x, k):
            N, gN = fieldN(x, M); th = nu*N; dk, dth = gEbody(k, th)
            return Ebody(k, th), dk, dth*nu*gN
        return f
    raise ValueError(rule)

def trace(H, x0, k0, X, tmax=None, with_time=True):
    """integrate until x[0] = +X; returns deflection angle (rad, positive toward the mass), time, final state"""
    def rhs(t, y):
        x, k = y[:3], y[3:6]
        _, dk, dx = H(x, k)
        return np.r_[dk, -dx, 1.0]
    ev = lambda t, y: y[0]-X
    ev.terminal = True; ev.direction = 1
    v0 = H(x0, k0)[1]
    T = 2.5*(X-x0[0])/max(v0[0], 1e-9) if tmax is None else tmax
    sol = solve_ivp(rhs, [0, T], np.r_[x0, k0, 0.0], method='DOP853', rtol=1e-12, atol=1e-13, events=ev)
    y = sol.y_events[0][0]
    v1 = H(y[:3], y[3:6])[1]
    ang = np.arctan2(v1[1], v1[0]) - np.arctan2(v0[1], v0[0])
    return -ang, y[6], y, v0

def Lshap(x1, x2, b):   # int dl / r along straight line from -x1 to +x2 at impact b
    return np.log((x2+np.sqrt(x2**2+b**2))*(x1+np.sqrt(x1**2+b**2))/b**2)

# ---------------------------------------------------------------- T1 numerics
res = {}
def light_case(rule, M, b, k0, X=None, direction=(1, 0, 0)):
    """k0 = momentum at infinity (the energy at infinity is theta(k0)); impact parameter b; straight start at distance X"""
    from scipy.optimize import brentq
    d = np.array(direction, float); d /= np.linalg.norm(d)
    perp = {(1, 0, 0): np.array([0, 1.0, 0]), (1, 1, 0): np.array([-1, 1.0, 0])/np.sqrt(2), (1, 1, 1): np.array([1, -1.0, 0])/np.sqrt(2)}[tuple(int(round(z/np.min(np.abs(d[np.abs(d) > 0])))) for z in d)]
    X = 300*b if X is None else X
    H = make_H(rule, M)
    x0 = -X*d + b*perp
    E_inf = theta(k0*d)
    c0 = H(x0, k0*d)[0]/theta(k0*d)                         # local speed factor at the start
    kk = brentq(lambda s: c0*theta(s*d) - E_inf, k0*0.5, k0*2.0, xtol=1e-15)   # same energy
    k0v = kk*d
    def rhs(t, y):
        x, k = y[:3], y[3:6]; _, dk, dx = H(x, k); return np.r_[dk, -dx, 1.0]
    ev = lambda t, y: y[:3]@d - X
    ev.terminal = True; ev.direction = 1
    vinf = gtheta(k0*d)                                      # free velocity at infinity (N = 1)
    sol = solve_ivp(rhs, [0, 3*2*X/np.linalg.norm(vinf)], np.r_[x0, k0v, 0.0], method='DOP853', rtol=1e-12, atol=1e-13, events=ev)
    y = sol.y_events[0][0]; v1 = H(y[:3], y[3:6])[1]
    v0 = H(x0, k0v)[1]
    cosang = v1@v0/np.linalg.norm(v1)/np.linalg.norm(v0)
    ang = np.arccos(np.clip(cosang, -1, 1))
    toward = -(v1-v0)@perp
    sign = 1 if toward > 0 else -1
    chord = np.linalg.norm(y[:3]-x0)                          # delay relative to the straight line between the same endpoints
    dt = y[6] - chord/np.linalg.norm(vinf)
    return sign*ang, dt, vinf

def table_light():
    out = {}
    M = 0.05
    for rule in ['R1light', 'R2light', 'R3light', 'GRlight']:
        rows = []
        for b in (20., 40., 80.):
            a, dt, v0 = light_case(rule, M, b, 0.05)
            aN = 2*M/b                               # Newton at speed c from the body law (nu -> 0): 2 GM/(c^2 b), GM = c^2 M
            S = Lshap(300*b, 300*b, b)
            rows.append(dict(b=b, M=M, alpha=a, alpha_over_2M_b=a*b/(2*M), shapiro_over_2ML_c=dt/(2*M*S)*1.0))
        out[rule] = rows
    return out

def small_M_limit(rule):
    """extrapolate K = alpha b / (2M) to M/b -> 0"""
    b = 40.; vals = []
    for M in (0.4, 0.2, 0.1, 0.05):
        a, dt, v0 = light_case(rule, M, b, 0.05)
        vals.append((M/b, a*b/(2*M)))
    return vals

# (the T1 driver is t1.py, T4 is t4.py, T2 is t2.py; this file is their library)
