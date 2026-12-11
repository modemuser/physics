"""run1636 part B: box solves (Gauss law, check vs closed form), far field & static form vs Schwarzschild, two bodies."""
import sys, json, time, numpy as np, scipy.sparse.linalg as spl
sys.path.insert(0, '<local-path>')
from partA import *
OUT = {}
g0 = G0
mclosed = lambda q: q / (2 * (1 + q * (3 * g0 - 2)))

# ---------- B1: box solves, Gauss law
def flux_surface(In, s, sites, idx, nb, rho, T=1.0):
    """net outward tick flux across the cube surface {max|coord| < rho} (places inside -> outside), from link fluxes f."""
    inside = (np.abs(sites).max(1) < rho)
    tot = 0.0
    for k in range(8):
        j = nb[:, k]
        sel = inside & np.array([True] * len(sites))
        for i in np.where(inside)[0]:
            pass
    return None

def link_f(In, s, nb, i, k, T=1.0):
    """tick flux on link i -> nb[i,k] (leaving place i). Reservoir neighbour: use y' arrivals g = T/16 via f(1 - s/4*... ) handled by caller."""
    j = nb[i, k]
    if j < 0:
        # leaving to the reservoir: f = s_i (In_i/16 + g/2), g = T/16
        return s[i] * (In[i] / 16 + T / 32)
    den = 1 - s[i] * s[j] / 4
    return (s[i] * In[i] / 16 + s[i] * s[j] * In[j] / 32) / den

box = []
for R, q in [(12, 1.0), (16, 1.0), (24, 1.0), (32, 1.0), (16, 0.5), (24, 0.5), (24, 0.1)]:
    t = time.time()
    sites, idx, nb = build(R)
    A, rhs, s, *_ = solve_static(R, [(0, 0, 0)], q, sites=sites, idx=idx, nb=nb)
    In = spl.spsolve(A.tocsc(), rhs)
    iB = idx[R, R, R]
    m = q * In[iB]
    # Gauss: net outward tick flux across cube surfaces of several sizes; include flux in from reservoir (T/16 per link) when rho = R
    gauss = []
    for rho in (3, 5, R // 2, R - 1):
        inside = np.abs(sites).max(1) < rho
        net = 0.0
        for k in range(8):
            j = nb[:, k]
            for_i = np.where(inside)[0]
            jj = j[for_i]
            out_mask = np.array([(jj_ < 0) or (not inside[jj_]) for jj_ in jj])
            ii = for_i[out_mask]
            for i in ii:
                f_out = link_f(In, s, nb, i, k)
                j_ = nb[i, k]
                if j_ < 0: f_in = 1 / 16
                else: f_in = link_f(In, s, nb, j_, int(REV[k]))
                net += f_out - f_in
        gauss.append((rho, net, net + m))
    # place counts
    n_a = s * In
    box.append(dict(R=R, q=q, In_B=In[iB], m=m, m_closed_infinite=mclosed(q), gauss=gauss, time=time.time() - t,
                    min_In=In.min(), max_In=In.max()))
    print(box[-1], flush=True)
OUT['box'] = box

# ---------- B2: far field and the static form (infinite lattice, exact)
def u_of(sol, x):
    In = field(sol, x)
    return 1 - 2 * In / sol['T']              # ordinary place: n_a = In

rows = {}
for q in (1.0, 0.5):
    sol = cluster_solve([(0, 0, 0)], q)
    m = q * sol['In'][sol['ix'][(0, 0, 0)]]
    M = 12 * m                                  # T = 1
    pts = []
    dirs = {'axis': lambda k: (2 * k, 0, 0), 'face': lambda k: (2 * k, 2 * k, 0), 'body': lambda k: (k, k, k)}
    rad = {'axis': lambda k: k, 'face': lambda k: k * np.sqrt(2), 'body': lambda k: k * np.sqrt(3) / 2}
    for name in dirs:
        for k in ([1, 2, 4, 8, 16, 32] if name != 'body' else [2, 4, 8, 16, 32, 64]):
            x = dirs[name](k); r = rad[name](k)
            u = u_of(sol, x)
            U = 2 * u; alpha = (1 - u) / 2; omega = (1 + u) / 2
            N = alpha / omega; L = (2 * omega) ** 2
            Us = M / (np.pi * r)                   # M here is 12 m; U = M/r needs M = 12 m/pi
            Us = 12 * m / (np.pi * r)
            Ns = (2 - Us) / (2 + Us); Ls = (1 + Us / 2) ** 2
            pts.append(dict(dir=name, r=r, u=u, U=U, U_schw=Us, ratio=U / Us, N=N, N_schw=Ns, L=L, L_schw=Ls,
                            identity_residual=N ** 2 - (1 - 2 * U / L)))
    # near field
    near = []
    for x, lab in [((0, 0, 0), 'body'), ((1, 1, 1), 'ring (nn, r=0.866)'), ((2, 0, 0), 'second shell axis r=1'), ((2, 2, 0), 'r=1.414'), ((2, 2, 2), 'r=1.732')]:
        In = field(sol, x)
        s_here = (1 - q) if x == (0, 0, 0) else 1.0
        na = s_here * In
        a = na; om = 1 - a
        Nn = a / om; Ln = (2 * om) ** 2
        r = np.linalg.norm(x) / 2
        Us = 12 * m / (np.pi * r) if r > 0 else float('inf')
        near.append(dict(place=lab, In=In, n_alpha=na, N=Nn, L=Ln, U=2 * (om - a), U_schw=Us,
                         N_schw=(2 - Us) / (2 + Us) if r > 0 else None, L_schw=(1 + Us / 2) ** 2 if r > 0 else None))
    rows[str(q)] = dict(m=m, M=12 * m / np.pi, points=pts, near=near)
    print('q', q, 'm', m, 'M', 12 * m / np.pi)
    for p in pts: print({k: (round(v, 6) if isinstance(v, float) else v) for k, v in p.items()})
    for p in near: print(p)
OUT['far'] = rows

# ---------- B3: two bodies, exact
two = []
for d2 in [(1, 1, 1), (2, 0, 0), (2, 2, 0), (2, 2, 2), (4, 0, 0), (8, 0, 0), (16, 0, 0), (32, 0, 0), (64, 0, 0)]:
    for q in (1.0, 0.5):
        sol1 = cluster_solve([(0, 0, 0)], q)
        m1 = q * sol1['In'][sol1['ix'][(0, 0, 0)]]
        sol2 = cluster_solve([(0, 0, 0), d2], q)
        mm = [q * sol2['In'][sol2['ix'][tuple(b)]] for b in [(0, 0, 0), d2]]
        d = np.linalg.norm(d2) / 2
        M1 = 12 * m1 / np.pi; Mt = 12 * sum(mm) / np.pi
        # u at the midpoint-ish probe points: on axis beyond body 2 and perpendicular bisector
        dd = np.array(d2)
        probes = {}
        for lab, x in [('perp_at_2d', None), ('beyond', None)]:
            pass
        # perpendicular probe: a place equidistant: use (d2/2 + perpendicular) if parity ok; use far-away point along y at 4d: place (0, 2*Y, 0)+? keep simple: far point (0, 2Y, 0) with Y = 4 max(d,1) rounded
        res = dict(d2=list(d2), d=d, q=q, m1_single=m1, m_body1=mm[0], m_body2=mm[1], dM_exact=Mt - 2 * M1, M1=M1, M_total=Mt)
        res['dM_times_d_over_M1M1'] = (Mt - 2 * M1) * d / (M1 * M1)
        # STA-049 form (shape): (M1+M2 - M1 M2/d)/(1 - M1 M2/(4 d^2))
        res['M_STA049_shape'] = (2 * M1 - M1 * M1 / d) / (1 - M1 * M1 / (4 * d * d))
        # departure of u at probe places
        for lab, x in [('P_far_y', (0, 2 * int(max(8 * d, 16)), 0)), ('P_mid', tuple(int(c) for c in (dd // 2) + (0, 0, 0)))]:
            pass
        far_pt = (0, 2 * int(max(8 * d, 16)) , 0)   # all-even site
        u2 = 1 - 2 * field(sol2, far_pt)
        u1a = 1 - 2 * field(sol1, far_pt)
        u1b = 1 - 2 * field(sol1, np.array(far_pt) - np.array(d2))
        res['far_point'] = list(far_pt); res['u_two'] = u2; res['u_sum_single'] = u1a + u1b
        res['rel_departure_far'] = (u2 - (u1a + u1b)) / (u1a + u1b)
        # near-body-2 point: place on the line at distance 2 cubes beyond body 2 (even sites)
        near_pt = tuple(int(c) for c in np.array(d2) + np.array((4, 0, 0)))
        u2n = 1 - 2 * field(sol2, near_pt)
        u1n = (1 - 2 * field(sol1, near_pt)) + (1 - 2 * field(sol1, np.array(near_pt) - np.array(d2)))
        res['near_point'] = list(near_pt); res['u_two_near'] = u2n; res['u_sum_single_near'] = u1n
        res['rel_departure_near'] = (u2n - u1n) / u1n
        two.append(res)
        print({k: (round(v, 7) if isinstance(v, float) else v) for k, v in res.items()}, flush=True)
OUT['two'] = two
json.dump(OUT, open('<local-path>', 'w'), indent=1, default=float)
