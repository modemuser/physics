# Run 1897: time turned around the Mercator chart, temperature measured in a probe (batch 20 seed 'pulling the coil')
import sys, os
sys.dont_write_bytecode = True
import json, math, time
import numpy as np
import scipy.linalg as sla
HERE = os.path.dirname(os.path.abspath(__file__))
M = 0.002          # mass angle (as batch 19 T4)
B = 30             # ticks per period for the whole-count version
T_START = time.time()

# ---- generators (copied from sims/batch19/WhatTheObserverSees/run.py) ----
def build_W_circ(n, m):
    ks = 2.0*math.pi*np.fft.fftfreq(n)
    blk = np.zeros((n, 2, 2), dtype=complex)
    for i, k in enumerate(ks):
        cw = max(-1.0, min(1.0, math.cos(m)*math.cos(k))); w = math.acos(cw)
        if w < 1e-12:
            blk[i] = np.array([[k, -m], [-m, -k]], dtype=complex)
        else:
            U = np.array([[np.exp(-1j*k)*math.cos(m), 1j*np.exp(-1j*k)*math.sin(m)],
                          [1j*np.exp(1j*k)*math.sin(m), np.exp(1j*k)*math.cos(m)]], dtype=complex)
            blk[i] = (w/math.sin(w))*0.5j*(U-U.conj().T)
    Wb = np.fft.ifft(blk, axis=0)
    W = np.zeros((2*n, 2*n), dtype=complex)
    idx = np.arange(n); diff = (idx[:, None]-idx[None, :]) % n
    for a in range(2):
        for b in range(2):
            W[a::2, b::2] = Wb[diff, a, b]
    return 0.5*(W+W.conj().T)

def build_W_loc(n, m):
    W = np.zeros((2*n, 2*n), dtype=complex)
    for x in range(n):
        W[2*x, 2*x+1] = -m; W[2*x+1, 2*x] = -m
        if x+1 < n:
            W[2*x, 2*(x+1)] = -0.5j; W[2*(x+1), 2*x] = +0.5j
            W[2*x+1, 2*(x+1)+1] = +0.5j; W[2*(x+1)+1, 2*x+1] = -0.5j
    return W

def Hfrom(W, N):
    Nd = np.repeat(N, 2)
    H = 0.5*(Nd[:, None]+Nd[None, :])*W
    return 0.5*(H+H.conj().T)

def neg_projector(Wm):
    ev, V = np.linalg.eigh(Wm)
    Vn = V[:, ev < 0]
    return Vn @ Vn.conj().T, int((ev < 0).sum()), ev

# ---- the thermometer ----
def analyse(E, V, Pi, ia, T0, Ew, tag=None):
    sel = np.abs(E) <= Ew
    Ek = E[sel]; Vw = V[:, sel]; Va = Vw[ia, :]
    Bm = Vw.conj().T @ (Pi @ Vw)
    Q = Va.conj().T @ Va
    Dl = np.sum(Bm*Q.T, axis=1)            # weights of G^<
    Dg = np.diag(Q) - Dl                    # weights of G^>
    q = np.real(np.diag(Q))
    nth = 1.0/(np.exp(Ek/T0)+1.0)
    out = {'n_win': int(sel.sum()),
           'offdiag': float(np.linalg.norm(Bm-np.diag(np.diag(Bm)))/max(1e-30, np.linalg.norm(np.diag(Bm))))}
    b0 = 1.0/T0
    for name, (dg, dl) in {'state': (Dg, Dl), 'control': (q*(1-nth), q*nth)}.items():
        out[name] = thermo(Ek, dg, dl, T0)
    out['_D'] = (Ek, Dg, Dl, q)
    return out

def Gt(Ek, D, t):
    t = np.atleast_1d(t)
    return (D[None, :]*np.exp(-1j*Ek[None, :]*t[:, None])).sum(1)

def thermo(Ek, Dg, Dl, T0):
    b0 = 1.0/T0
    taus = np.linspace(0.2, 0.8, 13)*b0
    def Gp(tau): return (Dg[None, :]*np.exp(-Ek[None, :]*tau[:, None])).sum(1)
    def Gm(tau): return (Dl[None, :]*np.exp(-Ek[None, :]*tau[:, None])).sum(1)
    def f(b):
        a = Gp(taus); c = Gm(taus-b)
        return float(np.sum((np.log(np.abs(a)+1e-300)-np.log(np.abs(c)+1e-300))**2))
    bs = np.linspace(0.3, 3.0, 271)*b0
    fv = [f(b) for b in bs]; i = int(np.argmin(fv))
    from scipy.optimize import minimize_scalar
    lo, hi = bs[max(i-1, 0)], bs[min(i+1, len(bs)-1)]
    r = minimize_scalar(f, bounds=(lo, hi), method='bounded', options={'xatol': 1e-6*b0})
    bfit = float(r.x)
    a = Gp(taus); c = Gm(taus-bfit); ratio = a/c
    def res(b):
        a = Gp(taus); c = Gm(taus-b)
        return float(np.sqrt(np.mean(np.abs(a-c)**2))/np.sqrt(np.mean(np.abs(a)**2)))
    # detector: Gaussian switching, width sigma_E = T0/2
    sE = T0/2.0
    Egrid = np.linspace(-3, 3, 13)*T0
    def gh(D, E0): return np.real(np.sum(D*np.exp(-0.5*((E0-Ek)/sE)**2)))
    lnD = []; Eu = []
    for E0 in Egrid:
        gl = gh(Dl, E0); gg = gh(Dg, E0)
        if gl > 0 and gg > 0:
            lnD.append(math.log(gl/gg)); Eu.append(E0)
    if len(Eu) >= 4:
        p = np.polyfit(Eu, lnD, 1); Tdet = float(-1.0/p[0]) if p[0] < 0 else float('nan'); icpt = float(p[1])
    else:
        Tdet = float('nan'); icpt = float('nan')
    return {'T_kms_over_T0': float((1.0/bfit)/T0), 'beta_fit_over_beta0': float(bfit/b0),
            'sign_ratio_mean': [float(np.mean(ratio.real)), float(np.mean(ratio.imag))],
            'res_beta0': res(b0), 'res_beta0_half': res(0.5*b0), 'res_beta0_double': res(2*b0),
            'res_fit': res(bfit),
            'T_det_over_T0': float(Tdet/T0) if Tdet == Tdet else None, 'det_intercept': icpt}

def Nprof(y, kappa): return np.tanh(kappa*y)

# ---- scenarios ----
def setup(gen, side, L, kappa):
    if side == 'two':
        n = L; y = np.arange(n)-n/2+0.5
    else:
        n = L//2; y = np.arange(n)+0.5
    N = Nprof(y, kappa)
    W = build_W_loc(n, M) if gen == 'L' else build_W_circ(n, M)
    H = Hfrom(W, N)
    return n, y, N, W, H

def run_scenario(gen, side, L, kappa, y0s, rows):
    n, y, N, W, H = setup(gen, side, L, kappa)
    t0 = time.time()
    E, V = np.linalg.eigh(H)
    Pi_chart, nneg_w, evW = neg_projector(W)
    nneg_h = int((E < 0).sum())
    Vn = V[:, E < 0]; Pi_static = Vn @ Vn.conj().T
    T0 = kappa/(2*math.pi); Ew = 6*T0
    for y0 in y0s:
        j = int(round(y0-0.5+ (n/2 if side == 'two' else 0))); ia = [2*j, 2*j+1]
        for sname, Pi in (('chart', Pi_chart), ('static', Pi_static)):
            a = analyse(E, V, Pi, ia, T0, Ew)
            row = {'gen': gen, 'side': side, 'L': L, 'kappa': kappa, 'y0': y0, 'N_y0': float(N[j]), 'state': sname,
                   'n_neg_W': nneg_w, 'n_neg_H': nneg_h, 'n_win': a['n_win'], 'offdiag': a['offdiag'],
                   'state_res': a['state'], 'control': a['control']}
            rows.append(row)
    print(f'  [{gen} {side} L={L} k={kappa}] done in {time.time()-t0:.1f}s, total {time.time()-T_START:.0f}s', flush=True)
    return n, y, N, W, H, E, V, Pi_chart, Pi_static

# ---- whole-count version ----
def pattern(nn, tau):
    return (np.floor((tau+1)*nn/B)-np.floor(tau*nn/B)) == 1

def runs_of(act, lo, hi):
    out = []; x = lo
    while x < hi:
        if act[x]:
            a = x
            while x+1 < hi and act[x+1]: x += 1
            out.append((a, x))
        x += 1
    return out

def floquet(side, L, kappa):
    if side == 'two': n = L; y = np.arange(n)-n/2+0.5; mid = n//2
    else: n = L//2; y = np.arange(n)+0.5; mid = 0
    N = Nprof(y, kappa); nn = np.round(np.abs(N)*B).astype(int)
    c = math.cos(M); s = math.sin(M)
    X = np.eye(2*n, dtype=complex)
    right = np.arange(n) >= mid; left = ~right
    for tau in range(B):
        act = np.array([pattern(nn[x], tau) for x in range(n)])
        src = np.arange(2*n)
        for (lo, hi) in ((mid, n), (0, mid)):
            for (a0, b0) in runs_of(act, lo, hi):
                for x in range(a0, b0+1):
                    src[2*x] = 2*(x-1) if x > a0 else 2*a0+1
                    src[2*x+1] = 2*(x+1)+1 if x < b0 else 2*b0
        inv = np.argsort(src)
        permA = np.arange(2*n); permC = np.arange(2*n)
        for x in range(n):
            if right[x]:
                permC[2*x] = src[2*x]; permC[2*x+1] = src[2*x+1]
            else:
                permA[2*x] = inv[2*x]; permA[2*x+1] = inv[2*x+1]
        X = X[permA, :]
        X0 = X[0::2, :].copy(); X1 = X[1::2, :].copy()
        sg = np.where(right, 1.0, -1.0)
        ac = act
        Y0 = np.where(ac[:, None], c*X0+1j*(s*sg)[:, None]*X1, X0)
        Y1 = np.where(ac[:, None], 1j*(s*sg)[:, None]*X0+c*X1, X1)
        X[0::2, :] = Y0; X[1::2, :] = Y1
        X = X[permC, :]
    return n, y, N, X

def run_wholecount(side, L, kappa, y0s, rows):
    t0 = time.time()
    n, y, N, F = floquet(side, L, kappa)
    unit = np.linalg.norm(F.conj().T@F-np.eye(2*n))/np.sqrt(2*n)
    S, Z = sla.schur(F, output='complex')
    lam = np.diag(S); eps = -np.angle(lam)/B
    W = build_W_circ(n, M); Href = Hfrom(W, N)
    Eest = np.real(np.sum(Z.conj()*(Href@Z), axis=0))
    jbr = np.round((Eest-eps)*B/(2*np.pi)); Eunf = eps+2*np.pi*jbr/B
    Pi_chart, nneg_w, _ = neg_projector(W)
    T0 = kappa/(2*math.pi); Ew = 6*T0
    for variant, Ev in (('folded', eps), ('unfolded', Eunf)):
        Vn = Z[:, Ev < 0]; Pi_static = Vn@Vn.conj().T
        for y0 in y0s:
            j = int(round(y0-0.5+(n/2 if side == 'two' else 0))); ia = [2*j, 2*j+1]
            for sname, Pi in (('chart', Pi_chart), ('static', Pi_static)):
                a = analyse(Ev, Z, Pi, ia, T0, Ew)
                rows.append({'gen': 'whole-count-'+variant, 'side': side, 'L': L, 'kappa': kappa, 'y0': y0, 'N_y0': float(N[j]),
                             'state': sname, 'n_win': a['n_win'], 'offdiag': a['offdiag'], 'unitarity_defect': float(unit),
                             'frac_branch_nonzero_in_unfolded_window': float(np.mean(jbr[np.abs(Eunf) <= Ew] != 0)) if variant == 'unfolded' else None,
                             'state_res': a['state'], 'control': a['control']})
    print(f'  [whole-count {side} L={L} k={kappa}] unit {unit:.1e}, {time.time()-t0:.1f}s, total {time.time()-T_START:.0f}s', flush=True)

# ---- main ----
if __name__ == '__main__':
    results = {'M': M, 'B': B}
    rows = []
    kappa = 0.1; y0s = [2.5, 5.5, 10.5]
    keep = {}
    for L in (400, 600, 800):
        for gen in ('L', 'W'):
            for side in ('two', 'one'):
                r = run_scenario(gen, side, L, kappa, y0s, rows)
                if gen == 'L' and side == 'two' and L == 800: keep['L2'] = r
                if gen == 'W' and side == 'two' and L == 800: keep['W2'] = r
        results['rows'] = rows
        json.dump(results, open(os.path.join(HERE, 'results.json'), 'w'), indent=1)
    # kappa scan at L=800 two-sided
    for kap in (0.05, 0.2):
        for gen in ('L', 'W'):
            run_scenario(gen, 'two', 800, kap, [5.5, 10.5] if kap == 0.05 else [2.5, 5.5], rows)
    results['rows'] = rows
    json.dump(results, open(os.path.join(HERE, 'results.json'), 'w'), indent=1)

    # item 3: the turned clock, L generator, two-sided chart vacuum, L=800, y0=5.5
    n, y, N, W, H, E, V, Pic, Pis = keep['L2']
    T0 = kappa/(2*math.pi); b0 = 1/T0
    j = int(round(5.5-0.5+n/2)); ia = [2*j, 2*j+1]
    a = analyse(E, V, Pic, ia, T0, 6*T0); Ek, Dg, Dl, q = a['_D']
    lams = np.arange(0, 9)*math.pi/16
    tab = []
    for lam in lams:
        row = {'lambda_t_over_pi': float(lam/math.pi)}
        for r in (15.0, 30.0, 60.0):
            t = r*np.exp(-1j*lam)
            row[f'absGg_r{int(r)}'] = float(abs(Gt(Ek, Dg, t)[0])); row[f'absGl_r{int(r)}'] = float(abs(Gt(Ek, Dl, t)[0]))
        t = 30*np.exp(-1j*lam); g = Gt(Ek, Dg, t)[0]
        row['arg_Gg_r30_over_pi'] = float(np.angle(g)/math.pi)
        tab.append(row)
    results['turn_table'] = {'gen': 'L', 'state': 'chart', 'L': 800, 'kappa': kappa, 'y0': 5.5, 'T0': T0, 'rows': tab}
    # imaginary time: G^>(-i tau) and G^<(-i(tau-beta0)) at several tau/beta0 (antiperiodicity, item 4)
    ap = []
    for fr in (0.2, 0.35, 0.5, 0.65, 0.8):
        tau = fr*b0
        g1 = Gt(Ek, Dg, -1j*tau)[0]; g2 = Gt(Ek, Dl, -1j*(tau-b0))[0]
        g3 = Gt(Ek, Dl, -1j*(tau-0.5*b0))[0]; g4 = Gt(Ek, Dl, -1j*(tau-2*b0))[0]
        ap.append({'tau_over_beta0': fr, 'Gg': [g1.real, g1.imag], 'Gl_shift_beta0': [g2.real, g2.imag],
                   'ratio_beta0': [(g1/g2).real, (g1/g2).imag], 'ratio_half_beta0': float(abs(g1/g3)), 'ratio_2beta0': float(abs(g1/g4))})
    results['antiperiodicity_L_chart'] = ap
    # half turn to the mirror site (parity statement): singular values
    sel = np.abs(E) <= 6*T0; Ew_ = E[sel]; Vw = V[:, sel]
    Pw = Vw@Vw.conj().T
    Ut = (Vw*np.exp(-Ew_*0.5*b0)[None, :])@Vw.conj().T          # P_w e^{-H beta0/2}
    Mh = (Ut@(Pic*0+np.eye(2*n)-Pic)@Pw)
    jm = n-1-j; im = [2*jm, 2*jm+1]
    Gh = Mh[np.ix_(ia, ia)]
    Xc = (Pw@(np.eye(2*n)-Pic)@Pw)[np.ix_(ia, im)]
    results['half_turn_singular_values'] = {'G_half_turn_at_y0': np.linalg.svd(Gh, compute_uv=False).tolist(),
                                            'cross_correlator_y0_to_minus_y0': np.linalg.svd(Xc, compute_uv=False).tolist()}
    # item 5: non-locality of W
    nl = []
    for m_ in (0.002, 0.3):
        Wc = build_W_circ(400, m_); Wl = build_W_loc(400, m_)
        for d in (1, 2, 3, 5, 10, 20, 50, 100, 150, 199):
            vals = []; vl = []
            for x in range(0, 400-d, max(1,(400-d)//40)):
                vals.append(np.abs(Wc[2*x:2*x+2, 2*(x+d):2*(x+d)+2]).max()); vl.append(np.abs(Wl[2*x:2*x+2, 2*(x+d):2*(x+d)+2]).max())
            nl.append({'m': m_, 'd': d, 'W_walk_max': float(np.max(vals)), 'W_loc_max': float(np.max(vl))})
    results['nonlocality'] = nl
    json.dump(results, open(os.path.join(HERE, 'results.json'), 'w'), indent=1)
    print('main done', time.time()-T_START, flush=True)
    # whole-count version
    wc = []
    for side in ('two', 'one'):
        for L in (400, 600, 800):
            run_wholecount(side, L, kappa, y0s, wc)
            results['wholecount'] = wc
            json.dump(results, open(os.path.join(HERE, 'results.json'), 'w'), indent=1)
    print('all done', time.time()-T_START, flush=True)
