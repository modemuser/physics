import sys
sys.dont_write_bytecode = True
"""Run 1894: S(M) of the nearly full shell, counted bottom-up; T = dM/dS.  Self-contained."""
import sys, json, math
sys.dont_write_bytecode = True
import sympy as sp
import numpy as np
from math import lgamma, log, pi, sqrt

R = {}
M, B, a, rho, k = sp.symbols('M B a rho k', positive=True)
L = 8  # undirected links per BCC cube (2 vertices x 4 links); links/volume = L/a^3.  Linear in every constant below.
u = M/(2*rho); psi = 1+u

# ---- 1a radii
rho_k = sp.simplify(M/2*B/(B-2*k))
R['rho_k'] = str(rho_k)
# check alpha=(1-u)/2 = k/B at rho_k
assert sp.simplify(((1-u)/2).subs(rho, rho_k) - k/B) == 0
# N at rho_1
N1 = sp.simplify(((1-u)/(1+u)).subs(rho, rho_k.subs(k,1)))
R['N_at_rho1'] = str(N1)
# areal radius / area of the limit sphere
A_lim = sp.simplify(4*sp.pi*rho**2*psi**4).subs(rho, M/2)
R['A_limit'] = str(sp.simplify(A_lim))

# ---- 1b places in a shell for ruler weights psi^p (p=2: places only along links; 4,6: if the ruler also dilated across)
def places(p, r1, r2):
    f = sp.expand(4*sp.pi*rho**2*psi**p)
    F = sp.integrate(sp.simplify(f), rho)
    return sp.simplify((L/a**3)*(F.subs(rho, r2)-F.subs(rho, r1)))
shell = {}
for p in (2, 4, 6):
    P = places(p, rho_k, rho_k.subs(k, k+1))
    shell[p] = sp.simplify(P)
    R[f'places_shell_k_p{p}'] = str(shell[p])
P0 = {p: sp.simplify(shell[p].subs(k, 0)) for p in shell}
P1 = {p: sp.simplify(shell[p].subs(k, 1)) for p in shell}
R['P0_p2'] = str(P0[2]); 
# large B limit of shell 0, shell 1 (leading)
for p in (2, 4, 6):
    R[f'P0_largeB_p{p}'] = str(sp.simplify(sp.limit(P0[p]*B, B, sp.oo)))
    R[f'P1_largeB_p{p}'] = str(sp.simplify(sp.limit(P1[p]*B, B, sp.oo)))
print('P0 (p=2) =', P0[2]); print('P0*B large B', {p: sp.limit(P0[p]*B, B, sp.oo) for p in (2,4,6)})

# ---- 2/3 numerics
def P_k_num(Mv, Bv, av, kv, p=2):
    return float(shell[p].subs({M: Mv, B: Bv, a: av, k: kv}))
def counts_shell(Mv, Bv, av, kv, p=2):
    Pk = P_k_num(Mv, Bv, av, kv, p)
    Q = Bv-kv
    return dict(places=Pk, bits=Pk*Q, empties=Pk*kv,
                crowd=Pk*(lgamma(Bv+1)-lgamma(kv+1)-lgamma(Bv-kv+1)))
def slope(f, M1, M2):
    return math.log(f(M2)/f(M1))/math.log(M2/M1)

res_scal = {}
print('\n== exponents in M, innermost shells k=0,1,2 (p=2) ==')
for label, Bfun in [('B=30', lambda Mv: 30.0), ('B=120', lambda Mv: 120.0), ('B=beta M/a, beta=8/sqrt3', lambda Mv: 8/sqrt(3)*Mv + 2)]:
    for kv in (0, 1, 2):
        for key in ('places', 'bits', 'empties', 'crowd'):
            fM = lambda Mv: counts_shell(Mv, Bfun(Mv), 1.0, kv)[key]
            try:
                e = slope(fM, 2000.0, 4000.0)
            except Exception:
                e = float('nan')
            res_scal[f'{label}|k={kv}|{key}'] = e
        print(label, 'k=%d' % kv, {key: round(res_scal[f'{label}|k={kv}|{key}'], 3) for key in ('places','bits','empties','crowd')})
R['exponents_shell'] = res_scal

# summed from limit out to u_cut: kmax = floor(B(1-u_cut)/2)
def region(Mv, Bv, av, ucut, p=2):
    kmax = int(math.floor(Bv*(1-ucut)/2))
    tot = dict(places=0.0, bits=0.0, empties=0.0, crowd=0.0)
    for kv in range(0, kmax+1):
        c = counts_shell(Mv, Bv, av, kv, p)
        for key in tot: tot[key] += c[key]
    return tot, kmax
reg = {}
print('\n== exponents in M for region limit..u_cut (p=2) ==')
for label, Bfun in [('B=30', lambda Mv: 30.0), ('B=120', lambda Mv: 120.0), ('B=beta M/a', lambda Mv: 8/sqrt(3)*Mv+2)]:
    for ucut in (0.5, 0.8, 0.9):
        out = {}
        for key in ('places', 'bits', 'empties', 'crowd'):
            f = lambda Mv: region(Mv, Bfun(Mv), 1.0, ucut)[0][key]
            out[key] = round(slope(f, 200.0, 400.0), 3)
        reg[f'{label}|ucut={ucut}'] = out
        print(label, ucut, out)
R['exponents_region'] = reg

# places with p=4,6 weights: M-scaling of shell 0 at B=beta M
print('\n== shell-0 places exponent, B=beta M/a, p=2,4,6 ==')
R['shell0_places_exponent_by_p'] = {}
for p in (2,4,6):
    e = slope(lambda Mv: P_k_num(Mv, 8/sqrt(3)*Mv+2, 1.0, 0, p), 2000., 4000.)
    R['shell0_places_exponent_by_p'][p] = e; print(p, e)

# ---- thickness in places, B-dependence.  places along a link = psi^2 per link, link length ell = sqrt3 a/2
ell = sqrt(3)/2
def thickness_places(Mv, Bv, kv=0):
    # number of places crossed radially, links taken radial for simplicity (upper bound); psi^2 evaluated at rho_k..rho_{k+1}
    r1 = Mv/2*Bv/(Bv-2*kv); r2 = Mv/2*Bv/(Bv-2*(kv+1))
    f = lambda r: (r + Mv/2)  # int psi^2 drho = int (1+M/2r)^2 drho ... done numerically below
    xs = np.linspace(r1, r2, 2001); ps = (1+Mv/(2*xs))**2
    return np.trapezoid(ps, xs)/ell
th = {}
for Bv in (30, 120):
    th[f'B={Bv}'] = {Mv: thickness_places(Mv, Bv) for Mv in (10., 100., 1000.)}
th['B=beta M/a'] = {Mv: thickness_places(Mv, 8/sqrt(3)*Mv+2) for Mv in (10., 100., 1000.)}
R['places_across_shell0'] = th
print('\nplaces across shell 0 (a=1):', th)

# ---- 3 the constant c: places in shell 0 = c A/a^2, B=beta M/a (large M exact limit) ; one-place-thick beta
beta = sp.symbols('beta', positive=True)
cP = sp.simplify(sp.limit(P0[2].subs(B, beta*M/a)*a**2/ A_lim, M, sp.oo))
R['c_places_shell0_beta_general'] = str(cP)
# one place thick: 4*M/(B-2)/ell=1 at large M => beta*M/a = 4M/(ell a)   (ell in units of a: sqrt3/2)
beta_one = sp.nsimplify(4/(sp.sqrt(3)/2))
R['beta_one_place_thick'] = str(sp.simplify(beta_one))
c_one = sp.simplify(cP.subs(beta, beta_one)); R['c_places_one_place_thick'] = str(c_one)
print('\nc(places, shell 0) = ', cP, ' at beta=', beta_one, ' c =', c_one, float(c_one))
# bits in shell 0 = B * places ; empties in shell 1 = 1 * P1 ; crowd shell1 = ln B * P1
P1large = sp.simplify(sp.limit(P1[2].subs(B, beta*M/a)*a**2/A_lim, M, sp.oo))
R['c_empties_shell1'] = str(P1large)
print('c(empties shell 1, B=beta M/a) =', P1large, ' at one-place beta:', float(P1large.subs(beta, beta_one)))

# ---- 4 temperature
c = float(c_one)
# S = c A/a^2 = 16 pi c M^2/a^2 ; T = dM/dS = a^2/(32 pi c M); Hawking 1/(8 pi M): a^2 = 4 c l_P^2
a_eq = math.sqrt(4*c)
T = {}
T['T_over_hawking_for_a=1_lP'] = (1/(32*pi*c))/(1/(8*pi))   # = 1/(4c)
T['a_for_equality_in_lP'] = a_eq
T['bound_step_lP'] = 1.1435
T['a_if_axis_step_is_a/2_lP'] = None
print('\nT/T_H at a=l_P: ', T['T_over_hawking_for_a=1_lP'], ' a_eq (cube side, l_P) =', a_eq,
      ' -> axis step if a=2s:', a_eq/2, ' bound 1.1435')
# general beta: places-law constant, a_eq = sqrt(4 c(beta)) ; c(beta)=2*... compare 
for bv in (1., 2., 8/sqrt(3), 4., 8., 16.):
    cb = float(cP.subs(beta, bv)); print('  beta=%.3f c=%.4f a_eq=%.4f l_P' % (bv, cb, math.sqrt(4*cb)))
# B fixed: S ~ M^3
print('Fixed B: S=s M^3 => T = M/(3S) ~ 1/M^2: not 1/M; shown by exponent 3 above')

# ---- 5 crowd temperature, Tolman
def Tfar_crowd(Bv, eps=1.0):
    Nn = 1/(Bv-1); return eps*Nn/math.log(Bv-1)   # |T_far|, local |T| = eps/ln(B-1)
def Th(Mv): return 1/(8*pi*Mv)
sol = {}
for Mv in (1., 10., 100., 1e3, 1e6):
    # B such that (B-1) ln(B-1) = 8 pi M eps   (eps=1 in Planck units; guide only)
    f = lambda x: x*math.log(x) - 8*pi*Mv
    lo, hi = 2.0, 1e12
    for _ in range(200):
        mid = (lo+hi)/2
        if f(mid) > 0: hi = mid
        else: lo = mid
    sol[Mv] = (lo+1, (lo+1)/Mv)
R['B_for_equal_temperature'] = {str(k_): v for k_, v in sol.items()}
print('\nB(M) with (B-1)ln(B-1)=8 pi M (eps=1): B, B/M =', sol)
# at B = beta M with beta=8/sqrt3:  ratio T_far/T_H
rat = {Mv: Tfar_crowd(8/sqrt(3)*Mv+2)/Th(Mv) for Mv in (10., 100., 1e3, 1e6)}
R['Tfar_over_TH_at_B_beta_M'] = {str(k_): v for k_, v in rat.items()}
print('T_far/T_H at B=beta M:', rat)
rat30 = {Mv: Tfar_crowd(30)/Th(Mv) for Mv in (1., 10., 100.)}
R['Tfar_over_TH_B30'] = {str(k_): v for k_, v in rat30.items()}
print('T_far/T_H at B=30:', rat30)
# self-consistency M*(B): shell-1 crowd entropy S1 = P1 ln B ~ s M^3 ; T=dM/dS = M/(3 S1) = Tfar  => M*
def s1(Bv):  # P1/M^3 at fixed B, a=1
    return float(shell[2].subs({M: 1.0, B: Bv, a: 1.0, k: 1}))
Mstar = {}
for Bv in (30., 120., 1000.):
    S_per_M3 = s1(Bv)*log(Bv)
    # M/(3 S) = Tfar => M^2 = 1/(3 S_per_M3 Tfar)
    Mstar[Bv] = math.sqrt(1/(3*S_per_M3*Tfar_crowd(Bv)))
R['Mstar_shell1_crowd_fixedB'] = {str(k_): v for k_, v in Mstar.items()}
print('M* where T=dM/dS (shell-1 crowd entropy, fixed B) equals crowd Tolman T_far, a=1 eps=1:', Mstar)

# ---- 6 toy
def toy(mu, Bt=30, J=1500, nu=1.0, M0=1.0, nwalk=200000, rec=(10, 30, 100, 300, 1000, 3000, 10000, 30000, 100000, 200000)):
    rr = np.arange(1, J+1, dtype=float)
    e = np.zeros(J)           # excess bits (over the B/2 background) at each radius shell
    out = []
    for w in range(1, nwalk+1):
        Min = M0 + mu*np.concatenate(([0.0], np.cumsum(e)[:-1]))
        uu = np.minimum(1.0, Min/(2*rr))
        n = nu*rr**2*(1+uu)**2     # places in the radial shell, ruler weight psi^2 (p=2)
        cap = n*Bt*uu/2.0          # excess bits a shell can hold: Q <= B(1+u)/2
        room = e < cap - 1e-12
        idx = np.nonzero(room)[0]
        if len(idx) == 0: break
        j = idx[-1]; e[j] += 1.0
        if w in rec:
            Mtot = M0 + mu*e.sum()
            full = np.nonzero(uu >= 1.0)[0]
            rf = rr[full[-1]] if len(full) else 0.0
            out.append(dict(walkers=w, rho_edge=float(rr[j]), M=float(Mtot), rho_full=float(rf), bits=float(e.sum()),
                            bits_in_full=float(e[:len(full)].sum())))
    return out
toys = {}
for mu in (0.05, 0.5):
    try:
        t = toy(mu, nwalk=30000, J=600, rec=(100, 300, 1000, 3000, 10000, 30000))
    except Exception as ex:
        t = [str(ex)]
    toys[str(mu)] = t
    print('\ntoy mu=', mu)
    for r in t: print(r)
    if len(t) > 2 and isinstance(t[0], dict):
        xs = np.array([r['rho_edge'] for r in t]); ys = np.array([r['bits'] for r in t])
        if len(set(xs)) > 1:
            print('  bits vs rho_edge exponent ~', np.polyfit(np.log(xs), np.log(ys), 1)[0])
        xs = np.array([max(r['rho_full'], 1e-9) for r in t]); 
R['toy'] = toys

# ---- toy 2: fall until blocked by a full place (inside-out). full = Q=B, i.e. excess B/2 per place.
def toy2(mu, Bt=30, J=300, nu=1.0, M0=1e-9, nwalk=60000, rec=(100,300,1000,3000,10000,30000,60000)):
    rr = np.arange(1, J+1, dtype=float); e = np.zeros(J); out = []
    for w in range(1, nwalk+1):
        Min = M0 + mu*np.concatenate(([0.0], np.cumsum(e)[:-1]))
        uu = np.minimum(1.0, Min/(2*rr)); n = nu*rr**2*(1+uu)**2
        cap = n*Bt/2.0
        idx = np.nonzero(e < cap-1e-12)[0]
        if len(idx)==0: break
        e[idx[0]] += 1.0
        if w in rec:
            full = np.nonzero(e >= cap-1e-9)[0]
            rf = rr[full[-1]] if len(full) else 0.0
            N = e.sum(); Mt = M0+mu*N
            out.append(dict(walkers=w, rho_full=float(rf), M=float(Mt), u_at_rho_full=float(Mt/(2*max(rf,1))), M_over_2=float(Mt/2)))
    return out
toys2 = {}
for mu in (0.002, 0.02):
    t = toy2(mu); toys2[str(mu)] = t; print('\ntoy2 mu=', mu)
    for r in t: print(r)
    xs = np.array([max(r['rho_full'],1) for r in t]); ys = np.array([r['walkers'] for r in t])
    m = xs > 2
    if m.sum() > 2: print('  bits vs rho_full exponent ~', np.polyfit(np.log(xs[m]), np.log(ys[m]), 1)[0])
R['toy2'] = toys2
json.dump(R, open('sims/batch18/ReviewC1/results.json', 'w'), indent=1, default=str)
