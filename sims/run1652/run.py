"""Run 1652: one-place horizon: entropy candidates, heat law, first law, Tolman temperature. Writes results.json here."""
import sys, json, itertools, numpy as np, scipy.sparse as sp, scipy.sparse.linalg as spl
from mpmath import mp, mpf, gamma, pi, log, exp, sqrt
sys.path.insert(0, '<local-path>')
from lib import build, solve_static
mp.dps = 30
OUT = '<local-path>'
res = {}
G0 = gamma(mpf(1)/4)**4/(4*pi**3); K = 3*G0-1
m_T = 1/(2*K)                      # marks per tick / T
Mcube = 6/(pi*K); Max = 2*Mcube    # M_max
A = 16*pi*Max**2
res['G0']=float(G0); res['3G0-1']=float(K); res['m/T']=float(m_T); res['M_max_ax']=float(Max); res['A_ax2']=float(A)
S_over = 12*pi/K**2                # S = S_over * T/W nats
res['S_coeff(S=coeff*T/W)']=float(S_over); res['check_A*pi^2/(4*48)']=float(A*pi**2/(4*48))
res['e^S_at_T=W']=float(exp(S_over)); res['ln42']=float(log(42)); res['gap_exponent']=float(S_over-log(42)); res['gap_rel_of_e^S']=float(exp(S_over)/42-1)
res['W_if_S=T ln2 (swap)']=float(S_over/log(2)); res['W_beat']=float(2*S_over/log(2))
# ---------- (a) deficit sums on the net
c = 3*m_T/pi                       # alpha - 1/2 = -c/r (cube), T=1
res['c']=float(c); res['sphere_divergence_coeff_16pi c^2 per cube']=float(16*pi*c**2)
def h(a):
    a = np.asarray(a, float); out = np.zeros_like(a)
    ok = (a > 0) & (a < 1); out[ok] = -a[ok]*np.log(a[ok]) - (1-a[ok])*np.log(1-a[ok]); return out
alpha_ring = float(1/K)
d_body = np.log(2); d_ring = np.log(2) - float(h(np.array([alpha_ring]))[0])
res['alpha_ring']=alpha_ring; res['d_body']=float(d_body); res['d_ring_each']=float(d_ring); res['d_body+8ring']=float(d_body+8*d_ring)
rows = []
for R in (8, 12, 16, 24, 32, 40, 48):
    sites, idx, nb = build(R); N = len(sites)
    Am, rhs, s, *_ = solve_static(R, [(0, 0, 0)], 1.0, sites=sites, idx=idx, nb=nb)
    In = spl.spsolve(Am.tocsc(), rhs); alpha = s*In
    r = np.sqrt((sites**2).sum(1))/2.0
    d = np.log(2) - h(alpha)
    ib = idx[R, R, R]
    ring = (r > 0) & (r < 0.9)
    rest = r > 0.9
    # reference point-source solve: n_i - mean_nb n = 0 (ordinary), origin: n0 - mean = -3m ; outside n = 1/2
    ar = np.arange(N); rr=[];cc=[];vv=[]; b = np.zeros(N); diag = np.ones(N)
    for k in range(8):
        j = nb[:, k]; out = j < 0
        b[out] += 1/16; m_ = ~out
        rr.append(ar[m_]); cc.append(j[m_]); vv.append(np.full(m_.sum(), -1/8))
    rr.append(ar); cc.append(ar); vv.append(diag)
    Mref = sp.csr_matrix((np.concatenate(vv), (np.concatenate(rr), np.concatenate(cc))), shape=(N, N))
    b[ib] += -3*float(m_T)
    nref = spl.spsolve(Mref.tocsc(), b)
    dl = nref - 0.5
    dref = 2*dl**2
    Dex = d.sum(); Dref_rest = dref[rest].sum(); Dex_rest = d[rest].sum()
    F = d[ib] + d[ring].sum() + Dex_rest - Dref_rest
    # far-field check: alpha-1/2 times r on the axis region r in [R/8, R/4] cubes
    mid = (r > R/16) & (r < R/8)
    cfit = float(np.median(-(alpha[mid]-0.5)*r[mid]))
    rows.append(dict(R=R, N=int(N), D_exact=float(Dex), D_ref_rest=float(Dref_rest), F_finite=float(F), exact_rest_minus_ref_rest=float(Dex_rest-Dref_rest),
                     ring_alpha_mean=float(alpha[ring].mean()), body_alpha=float(alpha[ib]), c_far_estimate=cfit, ring_n=int(ring.sum())))
    print(rows[-1], flush=True)
res['deficit_rows']=rows
Rs = np.array([x['R'] for x in rows], float); De = np.array([x['D_exact'] for x in rows])
big = Rs >= 16
P = np.polyfit(np.stack([Rs[big], np.ones(big.sum()), 1/Rs[big]],1).T[0]*0+Rs[big], De[big], 1)
M3 = np.stack([Rs[big], np.ones(big.sum()), 1/Rs[big]], 1); co = np.linalg.lstsq(M3, De[big], rcond=None)[0]
res['fit_D=a1 R+a0+a_-1/R']=dict(a1=float(co[0]), a0=float(co[1]), am1=float(co[2]))
Dr = np.array([x['D_ref_rest'] for x in rows]); cor = np.linalg.lstsq(M3, Dr[big], rcond=None)[0]
res['fit_Dref_rest']=dict(a1=float(cor[0]), a0=float(cor[1]), am1=float(cor[2]))
# ---------- horizon check: mean-field consistency numbers
res['in_body_arrivals/T']=float(m_T)
# ---------- 2. heat law
kappa = 1/(4*Max); heat_old = kappa*A/32
res['kappa=1/(4M)']=float(kappa); res['heat_old_kappa*A/32 (=pi M/8)']=float(heat_old); res['pi*M/8']=float(pi*Max/8)
res['1.5/(3G0-1)']=float(mpf(3)/2/K); res['ratio heat/(m/T)']=float(heat_old/m_T)
# for any body: m/T = pi M_ax/24 (Gauss) ; heat = pi M/8: ratio 3 for every M
for Mtest in (0.1, 0.7, 3.0):
    res[f'ratio_any_body_M={Mtest}'] = float((pi*Mtest/8)/(pi*Mtest/24))
# old crystal numbers
res['old_M_far']=float(4/(pi*G0)); res['old_heat']=float(1/(2*G0)); res['old_pi*M/8']=float(pi*(4/(pi*G0))/8); res['old_area_256/(pi G0^2)']=float(256/(pi*G0**2))
res['old_Gauss_const(M=8h/pi)']=float((4/(pi*G0))/(1/(2*G0))*pi/1)  # = 8
res['new_Gauss_const(M_ax=24 m/(pi T))']=24
# ---------- 3. first law on full-marking balls
cube = {1:0.600658,9:1.864,15:2.137,27:2.792,59:3.593,65:3.734,137:4.904,537:7.834,1411:10.890}
pts = np.array([(a,b_,c_) for a in range(-40,41) for b_ in range(-40,41) for c_ in range(-40,41) if a%2==b_%2==c_%2])
rad = np.sqrt((pts**2).sum(1))/2
srt = np.sort(rad)
balls = []
SIG = np.array(list(itertools.product([1,-1],repeat=3)))
pset = {tuple(p) for p in pts}
for Nn, Mc in cube.items():
    rho = srt[Nn-1]+1e-9
    if Nn < len(srt) and abs(srt[Nn]-srt[Nn-1])<1e-9: continue
    inside = pts[rad<=rho]
    S = {tuple(p) for p in inside}
    bd = sum(1 for p in inside if any(tuple(p+s_) not in S for s_ in SIG))
    Sd = float(pi**3/3*mpf(Mc)**2)   # S*(W/T)
    balls.append(dict(N=Nn, rho=float(rho), M_cube=Mc, boundary_places=bd, S_times_W_over_T=Sd, per_boundary=Sd/bd, per_N=Sd/Nn, per_N23=Sd/Nn**(2/3)))
    print(balls[-1])
res['balls']=balls
# ---------- 4. Tolman at the ring
T_H = 1/(8*pi*Max); N_ring = alpha_ring/(1-alpha_ring)
res['T_H_per_tick']=float(T_H); res['N_ring']=float(N_ring); res['T_local_ring']=float(T_H/N_ring); res['quarter_turn']=float(pi/2)
res['T_local/(pi/2)']=float(T_H/N_ring/(pi/2))
# lapse from isotropic Schwarzschild at the ring radius (r=sqrt3/2 cube, M_cube): N=(1-M/2r)/(1+M/2r)
rr_ = sqrt(3)/2; Ms = Mcube
res['N_isotropic_at_ring_radius']=float((1-Ms/(2*rr_))/(1+Ms/(2*rr_)))
res['horizon_iso_radius_cube']=float(Ms/2)
json.dump(res, open(OUT,'w'), indent=1)
print(json.dumps({k:v for k,v in res.items() if k not in ('deficit_rows','balls')}, indent=1))
