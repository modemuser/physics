import json, itertools, math
import numpy as np, sympy as sp
from mpmath import mp, mpf, cos, acos, atan, sqrt, pi, degrees, atan2
mp.dps = 30
R = {}
me, sme = mpf('0.51099895069'), mpf('0.00000000016')
mm, smm = mpf('105.6583755'), mpf('0.0000023')
mt, smt = mpf('1776.93'), mpf('0.09')
masses = [me, mm, mt]; sig = [sme, smm, smt]
def geom(ms):
    r = [sqrt(m) for m in ms]
    S = sum(r); N2 = sum(m for m in ms)
    # order modes: n=0 tau, n=1 e, n=2 mu (as sigma_n at delta=2/9)
    M = [r[2], r[0], r[1]]
    a = S/3
    z = sum((M[n]-a)*mp.expj(2*pi*n/3) for n in range(3))   # perp part, = (3/2)*amp*e^{-i delta}/... 
    # cos(delta+2pi n/3): sum_n cos(delta+2pi n/3) e^{+2 pi i n/3} = (3/2) e^{-i delta}
    delta = -atan2(z.imag, z.real)
    A = abs(z)/(mpf(3)/2)/a            # amplitude ratio, sqrt2 for Koide
    polar = acos(S/(sqrt(3)*sqrt(N2)))
    Q = N2/S**2
    return dict(delta=delta, A=A, polar=polar, Q=Q, S=S, N2=N2)
g0 = geom(masses)
# error propagation by derivative
def prop(key):
    var = 0
    for i in range(3):
        h = sig[i]
        ms = list(masses); ms[i] += h
        d = (geom(ms)[key]-g0[key])
        var += d**2
    return sqrt(var)
R['measured'] = {k: [float(g0[k]), float(prop(k))] for k in ['delta','A','polar','Q']}
R['measured']['polar_deg'] = [float(degrees(g0['polar'])), float(degrees(prop('polar')))]
R['measured']['delta_deg'] = [float(degrees(g0['delta'])), float(degrees(prop('delta')))]
R['measured']['delta_minus_2_9'] = [float(g0['delta']-mpf(2)/9), float(prop('delta'))]
R['measured']['Q_minus_2_3'] = [float(g0['Q']-mpf(2)/3), float(prop('Q'))]
# note: with A free, delta from perp part is a separate estimate (here all 3 masses used, A free)
print('measured', R['measured'])

# ---------- exact geometry ----------
d = sp.Rational(2, 9)
def Mvec(delta, a=1):  # exact-ish: numeric sympy with floats later; symbolic for Koide angle
    return [a*(1+sp.sqrt(2)*sp.cos(delta+2*sp.pi*n/3)) for n in range(3)]
# seats tau1..tau4 orthonormal in R^4; u = sum/2 ; t_j = tau_j - u/2
tau = [np.eye(4)[j] for j in range(4)]
u = sum(tau)/2
t = [tau[j]-u/2 for j in range(4)]
# space: s_j with Gram 3/4,-1/4: cube body diagonals; two chiralities for the assignment g(t_j) = s_(5-j)
diag = [np.array(v)/2 for v in [(1,1,1),(1,-1,-1),(-1,1,-1),(-1,-1,1)]]  # s_1..s_4 (cyclic orientation of 2,3,4 about s_1 chosen: one of two)
def cubeset():
    ax = [np.array(v,float) for v in [(1,0,0),(0,1,0),(0,0,1)]]
    fd = [np.array(v,float) for v in [(1,1,0),(1,-1,0),(1,0,1),(1,0,-1),(0,1,1),(0,1,-1)]]
    bd = [np.array(v,float) for v in [(1,1,1),(1,-1,-1),(-1,1,-1),(-1,-1,1)]]
    return ax, fd, bd
def ang(a,b):
    c = a@b/np.linalg.norm(a)/np.linalg.norm(b)
    return math.degrees(math.acos(max(-1,min(1,c))))
def line_ang(a,b):
    x = ang(a,b); return min(x,180-x)
delta = 2/9
Mk = np.array([float(1+math.sqrt(2)*math.cos(delta+2*math.pi*k/3)) for k in range(3)])  # M_k, k = 0,1,2 (seat order = mode n)
S = Mk.sum(); N2 = (Mk**2).sum()
R['exact_form'] = dict(Q=N2/S**2, cos_polar_seats=S/(math.sqrt(3)*math.sqrt(N2)))
# seats orthonormal: M = sum M_k tau_k : polar to (1,1,1), azimuth about (1,1,1) from seat projection
f0 = np.ones(3)/math.sqrt(3)
M3 = Mk
perp = M3 - (M3@f0)*f0
polar_seats = ang(M3, np.ones(3))
# azimuth from seat-0 projection
proj = [np.eye(3)[k]-(np.eye(3)[k]@f0)*f0 for k in range(3)]
e1 = proj[0]/np.linalg.norm(proj[0]); e2 = np.cross(f0, e1)
def az(v):
    p = v-(v@f0)*f0
    return math.degrees(math.atan2(p@e2, p@e1))
R['seats'] = dict(polar_deg=polar_seats, azimuth_M=az(M3), azimuth_seat_proj=[az(np.eye(3)[k]) for k in range(3)])
D = np.array([1.,0.,-1.])
R['seats']['azimuth_D_if_D_on_seat_order_123'] = az(D)
# ---- mapping to space ----
out = {}
for name, order in [('s_(5-k): seats 1,2,3 -> s4,s3,s2', [3,2,1])]:
    for chi in (+1,-1):
        sv = [diag[i] for i in range(4)]
        if chi == -1:
            sv = [-v for v in sv]  # inversion: other chirality of the whole frame (mirror image)
        # M_s = sum_k M_k s_(5-k)  (k=1..3 -> s_4,s_3,s_2), k index of seat = mode index here
        Ms = sum(Mk[k]*sv[order[k]] for k in range(3))
        s1 = sv[0]
        # t-side checks (exact numerics)
        Mt = sum(Mk[k]*t[k] for k in range(3))
        polar_t = ang(Mt, t[3])
        polar_s = ang(Ms, s1)
        # azimuth about s1 measured from projection of s_(5-seat0)=s_4, and of cube axes, face diagonals, other body diagonals
        ax, fd, bd = cubeset()
        axis = s1/np.linalg.norm(s1)
        def azs(v, ref):
            p = lambda w: w-(w@axis)*axis
            r = p(ref); r /= np.linalg.norm(r); e2_ = np.cross(axis, r)
            q = p(v); return math.degrees(math.atan2(q@e2_, q@r))
        ref = sv[3]  # s_4 is the image of seat 1 (mode 0)
        out[f'chi{chi}'] = dict(polar_Ms_to_s1_deg=polar_s, polar_Mt_to_t4_deg=polar_t, arctan2_deg=math.degrees(math.atan(2)),
            az_Ms_from_s4=azs(Ms,ref), az_s2=azs(sv[1],ref), az_s3=azs(sv[2],ref), az_s4=azs(sv[3],ref),
            az_cube_axes=[azs(a,ref) for a in ax], az_face_diag_perp=[azs(f,ref) for f in fd if abs(f@axis)<1e-9],
            norm_Ms2=float(Ms@Ms), formula_norm=float(N2-S**2/4))
        # nearest of the 13 lines to M_s
        lines = [('axis',a) for a in ax]+[('face',f) for f in fd]+[('body',b) for b in bd]
        res = sorted((line_ang(Ms,v), n, tuple(int(x) for x in v)) for n,v in lines)
        out[f'chi{chi}']['nearest13'] = res[:5]
        # also full lattice list: low-index directions within 2 deg of M_s
        near = []
        for v in itertools.product(range(-4,5), repeat=3):
            if v==(0,0,0) or math.gcd(math.gcd(abs(v[0]),abs(v[1])),abs(v[2]))!=1: continue
            a_ = line_ang(Ms, np.array(v,float))
            if a_<2.0: near.append((round(a_,3), v))
        out[f'chi{chi}']['low_index_within_2deg_of_Ms'] = sorted(near)[:12]
R['space'] = out
# ---- D, orders on the circle ----
orders = {}
for perm in itertools.permutations(range(3)):
    rank = np.zeros(3)
    for pos, ax_ in enumerate(perm): rank[ax_] = pos-1   # (-1,0,1)
    orders[''.join('xyz'[i] for i in perm)] = az(rank)
R['circle_seat_frame'] = dict(seat_proj=[az(np.eye(3)[k]) for k in range(3)], D_1_0_m1=az(D), orders_as_rank_vectors=orders, M_azimuth=az(M3))
# six assignments of (e,mu,tau) to seats 1,2,3 and D = (1,0,-1) on seats 1,2,3
mm_ = {'tau':float(math.sqrt(1776.93)), 'e':math.sqrt(0.51099895069), 'mu':math.sqrt(105.6583755)}
asg = []
for p in itertools.permutations(['e','mu','tau']):
    v = np.array([mm_[x] for x in p])
    pp = v-(v@f0)*f0
    a1 = math.degrees(math.atan2(pp@e2, pp@e1)); aD = az(D)
    dd = (a1-aD+180)%360-180
    asg.append(dict(seats123=p, azimuth_M=a1, azimuth_D=aD, M_minus_D_deg=dd, D_dot_M=float(v@D)))
R['assignments'] = asg
# ---- item 5: x in span(tau1..tau4) ----
r = np.sqrt(np.array([0.51099895069,105.6583755,1776.93]))   # measured guide, order e,mu,tau
Sg = r.sum(); N2g = (r**2).sum()
res5 = {}
# (a) x orthogonal to u : M_4 = -S ; lambda^2 (N2 + S^2) = 1
lam = 1/math.sqrt(N2g+Sg**2)
x = np.array(list(lam*r)+[-lam*Sg])
res5['x_perp_u'] = dict(c_over_lambda=-Sg, m4_MeV_guide=Sg**2, m4_over_mtau=Sg**2/1776.93, ratio_to_sum_m=Sg**2/(r**2).sum(),
    comp_u=float(x@u), comp_t4=float(x@t[3]/np.linalg.norm(t[3])), cos_to_tau4=x[3], angle_from_tau4_deg=math.degrees(math.acos(abs(x[3]))))
# (b) equal weight: <x,u>^2 = 1/2 ; lambda S = sigma, c = +-sqrt2 - sigma ; use Koide |M|^2 = 2 S^2/3 and measured
sol = []
for sgn in (+1,-1):
    # unknown sigma=lam*S ; lam^2 N2 + c^2 = 1 ; c = sgn*sqrt2 - sigma ; with N2 = (2/3) S^2 ; sigma^2 (N2/S^2) + c^2 =1
    q = N2g/Sg**2
    sg = sp.symbols('sg', real=True)
    eq = sp.Eq(q*sg**2 + (sgn*sp.sqrt(2)-sg)**2, 1)
    for s_ in sp.solve(eq, sg):
        s_ = float(s_); c = sgn*math.sqrt(2)-s_
        # <x,u> = (S lam + c)/2 = (sigma + c)/2 = sgn*sqrt2/2 -> with unit x: need <x,u>^2=1/2 means |<x,u>| = 0.7071: (sigma+c)/2 = ±0.7071 ok by construction
        sol.append(dict(sign_of_u_component=sgn, sigma=s_, c=c, c_over_sigma_times_S=None, M4_over_S=c/s_, m4_MeV_guide=(c/s_*Sg)**2))
res5['equal_weight_solutions'] = sol
# (c) x = M normalised (c = 0): u-weight, t-weight
res5['x_in_seats123'] = dict(u_weight=(Sg/2)**2/N2g, t_weight=1-(Sg/2)**2/N2g)
R['item5'] = res5
# ---- natural angles near 12.7324 deg ----
target = math.degrees(2/9)
cand = []
for p in range(1,10):
    for q in range(1,10):
        if math.gcd(p,q)==1:
            cand.append((abs(math.degrees(math.atan(p/q))-target), f'arctan({p}/{q})', math.degrees(math.atan(p/q))))
dirs = [v for v in itertools.product(range(-2,3), repeat=3) if v!=(0,0,0) and math.gcd(math.gcd(abs(v[0]),abs(v[1])),abs(v[2]))==1]
seen = {}
for a in dirs:
    for b in dirs:
        A_ = ang(np.array(a,float), np.array(b,float))
        if 0.1 < A_ < 90:
            if abs(A_-target)<2:
                seen[round(A_,6)] = (a,b)
for k,(a,b) in seen.items(): cand.append((abs(k-target), f'angle{a},{b}', k))
cand.sort()
R['near_angles'] = dict(target=target, first=[(round(c[0],4), c[1], round(c[2],4)) for c in cand[:15]], n_atan=len([c for c in cand if c[1].startswith('arctan') and c[0]<2]), n_pairs_distinct_angles=len(seen))
sig_deg = float(degrees(prop('delta')))
R['near_angles']['sigma_deg_of_measured_delta'] = sig_deg
R['near_angles']['sigma_units_of_best'] = cand[0][0]/sig_deg
# ---- walk: angle between q and grad e (splitting direction) ----
best = (0, None)
rng = np.random.default_rng(1)
for _ in range(200000):
    q = rng.normal(size=3); q /= np.linalg.norm(q)
    g_ = 2*np.array([q[0]*(q[1]**2+q[2]**2), q[1]*(q[0]**2+q[2]**2), q[2]*(q[0]**2+q[1]**2)])
    if np.linalg.norm(g_)<1e-9: continue
    a_ = ang(q,g_)
    if a_>best[0]: best=(a_, q)
R['walk'] = dict(max_angle_q_to_grad_e_deg=best[0], at=list(np.abs(best[1])), angle_axis_to_diagonal_deg=math.degrees(math.acos(1/math.sqrt(3))))
json.dump(R, open('<local-path>','w'), indent=1, default=str)
print(json.dumps(R, indent=1, default=str))
