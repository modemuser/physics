"""Run 1686: what 'shared' has to mean. Usage: python run.py part   (parts: ana bd mc corr walk beta)
Everything RELATIVE to empty space (a = w = 1/2). u = U/2, a = (1-u)/2, w = (1+u)/2, N = a/w.
Process (one link): each tick ONE event of two: two i.i.d. arrivals, tick (a) or bit (w): BB (w^2), TB (2aw), TT (a^2).
BB makes a place; a place lives W ticks (window; death rule share independent); L = number of places on the link.
TB is an advancing event, DEALT to one of the L places uniformly; the walker advances if it is dealt its place.
"""
import numpy as np, json, sys, os, time
from math import sqrt
from multiprocessing import Pool
HERE = '<local-path>'
def shares(U):
    u = U/2; return (1-u)/2, (1+u)/2

# ------------------------------------------------------------------ the event stream (modes: iid, slot, arrival)
def markov_bits(n, w, lam, rng):
    fresh = rng.random(n) < (1-lam); fresh[0] = True
    val = rng.random(n) < w
    idx = np.where(fresh, np.arange(n), 0); np.maximum.accumulate(idx, out=idx)
    return val[idx]
def events(C, a, w, rng, mode, lam):
    if mode == 'iid':
        r = rng.random(C)
        BB = r < w*w; TB = (r >= w*w) & (r < w*w+2*a*w); return BB, TB
    if mode == 'slot':          # two slots, each a Markov chain across events; the two arrivals of ONE event independent
        x = markov_bits(C, w, lam, rng); y = markov_bits(C, w, lam, rng)
    else:                       # 'arrival': one Markov chain of arrivals, an event = two consecutive arrivals
        s = markov_bits(2*C, w, lam, rng); x = s[0::2]; y = s[1::2]
    return x & y, x ^ y

def sim(U, W, target_adv, seed, mode='iid', lam=0.0, C=4_000_000, max_ticks=2e9):
    a, w = shares(U); rng = np.random.default_rng(seed)
    carry = np.zeros(W, dtype=np.int32)
    t0 = 0; advt = []; Ls = []; Lsum = 0.0; invL = 0.0; nA = 0; Bcount = 0
    while nA < target_adv and t0 < max_ticks:
        BB, TB = events(C, a, w, rng, mode, lam)
        arr = np.concatenate([carry, BB.astype(np.int32)])
        c = np.concatenate([[0], np.cumsum(arr)])
        L = (c[W:W+C] - c[:C]).astype(np.float64)       # BB events in the W ticks before t
        Le = np.maximum(L, 1.0)
        hit = TB & (rng.random(C) < 1.0/Le)
        ti = np.nonzero(hit)[0]; advt.append(ti + t0); nA += len(ti)
        sel = np.arange(0, C, 997); Ls.append(np.stack([sel + t0, L[sel]], 1))
        Lsum += L.mean()*C; invL += (1.0/Le).mean()*C; Bcount += TB.sum()
        carry = arr[-W:]; t0 += C
    advt = np.concatenate(advt); Ls = np.concatenate(Ls)
    wait_place = t0/len(advt)
    # link crossings: start at a sparse tick with L_s places present, time to collect L_s advances
    k = np.searchsorted(advt, Ls[:, 0]); Lint = np.maximum(Ls[:, 1].astype(int), 1)
    ok = k + Lint - 1 < len(advt)
    tl = advt[(k + Lint - 1)[ok]] - Ls[ok, 0] + 1
    return dict(U=U, W=W, mode=mode, lam=lam, ticks=t0, adv=len(advt), wait_place=wait_place,
                wait_err=wait_place/sqrt(len(advt)), meanL=Lsum/t0, meaninvL=invL/t0, TBrate=Bcount/t0,
                link_time=float(tl.mean()), link_err=float(tl.std()/sqrt(len(tl))), link_rel_sd=float(tl.std()/tl.mean()), nlinks=int(len(tl)))
def _job(args): return sim(*args[:3], args[3], *args[4:])

def exact_wait(U, W):
    """exact mean wait per place at finite W: 1/(2aw E[1/max(L,1)]), L ~ Bin(W, w^2)"""
    from scipy.stats import binom
    a, w = shares(U); k = np.arange(0, W+1); pm = binom.pmf(k, W, w*w)
    return 1.0/(2*a*w*np.sum(pm/np.maximum(k, 1))), float(np.sum(pm*k))

# ------------------------------------------------------------------ parts
def ana():
    import sympy as sp
    u = sp.symbols('u'); a = (1-u)/2; w = (1+u)/2; N = a/w
    L = 4*w**2; B = 4*a*w; A = 4*a**2
    out = {}
    out['relative_rates'] = dict(L='(1+u)^2', B='1-u^2', A='(1-u)^2')
    rows = {}
    rows['dealt: per-place rate B/L'] = sp.simplify(B/L - N) == 0
    rows['dealt: time per link L/(B/L) = 4w^3/a'] = sp.simplify(L/(B/L) - 4*w**3/a) == 0
    rows['unshared: link time L/B = 1/N (light speed N, K=1)'] = sp.simplify(L/B - 1/N) == 0
    out['exact_identities'] = {k: bool(v) for k, v in rows.items()}
    # neighbours: series of the link time relative to vacuum, and of per-place clock
    cand = {'needed 4w^3/a': 4*w**3/a, 'psi^2/(2a) [advance on tick arrival, run 1675 R1]': L/(2*a),
            'psi^2/(4aw) [unshared TB]': L/B, 'psi^2/(4a^2) [TT]': L/A, 'a/w quotient^-1 only (no ruler)': 1/N}
    out['link_time_series'] = {k: str(sp.series(v, u, 0, 4).removeO()) for k, v in cand.items()}
    out['body_clock'] = {'N': str(sp.series(N, u, 0, 4).removeO()), 'N/psi^2 (T-link crossed place by place)': str(sp.series(N/L, u, 0, 4).removeO()),
                         'B unshared': str(sp.expand(B)), '2a per arrival': str(sp.expand(2*a)), '(2a)^2 TT': str(sp.expand(A))}
    # speeds at U = 1.5 (u = .75) for the discrimination table
    uv = 0.75
    out['at_U1.5'] = {k: float(v.subs(u, uv)) for k, v in cand.items()}
    # PPN: beta of g_tt = N^2 with U harmonic
    Ut = sp.symbols('Ut')   # U = 2u
    for nm, Nf, gam in (('shared (A): N = (1-u)/(1+u), psi^2 = (1+u)^2', N, None),):
        g = sp.series(N**2, u, 0, 3).removeO()
        out['beta_reading_A'] = float(sp.Rational(1, 1) * (g.coeff(u, 2)) / (2*(g.coeff(u, 1)/(-2))**2) / 1) if False else None
    s = sp.symbols('s')
    NA = (1-u)/(1+u); gA = sp.series(NA**2, u, 0, 3).removeO(); UN_A = u*2/2   # N = 1 - 2u..: Phi = 2u? N^2 = 1 - 4u + 8u^2 -> with Phi=2u: 1-2Phi+2 beta Phi^2 -> 8u^2 = 2 beta 4u^2: beta = 1
    out['beta_A'] = float(gA.coeff(u, 2)/(2*4/ 1) )   # coefficient 8u^2 / (2*Phi^2/u^2=8) -> 1
    NC = 1-2*s; out['beta_C'] = float(sp.series(NC**2, s, 0, 3).removeO().coeff(s, 2)/(2*(2**2)/1) * 4/ (2*1)) if False else None
    return out

def bd():
    """birth-death rules for the stationary place number, relative to empty space."""
    rng = np.random.default_rng(7); out = {}
    def mean_L(U, rule, ticks=400_000, kappa=0.02):
        a, w = shares(U); L = 0; acc = 0.0
        r = rng.random(ticks)
        for t in range(ticks):
            x = r[t]
            bb = x < w*w; tb = (x >= w*w) and (x < w*w+2*a*w); tt = not (bb or tb)
            if rule == 'const': k = kappa
            elif rule == 'TT': k = kappa if tt else 0
            elif rule == 'TB': k = kappa if tb else 0
            elif rule == 'tickarrival': k = kappa*(2*tt + tb)/2   # per tick arrival
            if L > 0 and k > 0: L -= rng.binomial(L, k)
            if bb: L += 1
            acc += L
        return acc/ticks
    pred = {'const (fixed lifetime/day, any share-independent hazard)': lambda a, w: 4*w*w,
            'TT-driven': lambda a, w: (w/a)**2, 'TB-driven': lambda a, w: w/a,
            'tick-arrival-driven': lambda a, w: 2*w*w/a}
    keys = {'const (fixed lifetime/day, any share-independent hazard)': 'const', 'TT-driven': 'TT', 'TB-driven': 'TB', 'tick-arrival-driven': 'tickarrival'}
    kap = {'const': 0.02, 'TT': 0.02, 'TB': 0.02, 'tickarrival': 0.02}
    res = {}
    for U in (0.3, 1.0):
        a, w = shares(U); a0 = w0 = 0.5
        for nm, rule in keys.items():
            m = mean_L(U, rule); m0 = mean_L(0.0, rule)
            res[f'U={U} {nm}'] = dict(sim_relative=m/m0, predicted=pred[nm](a, w), needed_4w2=4*w*w)
            print(f'U={U} {nm}: sim {m/m0:.4f} pred {pred[nm](a,w):.4f} needed {4*w*w:.4f}', flush=True)
    return res

def mc():
    Us = [0.0, 0.3, 0.6, 1.0, 1.5]; Ws = [16, 64, 256]
    jobs = []
    for W in Ws:
        for i, U in enumerate(Us):
            tgt = 1_000_000 if W <= 64 else 600_000
            jobs.append((U, W, tgt, 1000*W + i))
    with Pool(6) as p: res = p.map(_job, jobs)
    return res

def mc2():
    """higher statistics and larger W to show the 1/W convergence to the exact law"""
    Us = [0.0, 0.3, 0.6, 1.0, 1.5]; jobs = []
    for W, tgt in ((64, 3_000_000), (256, 3_000_000), (1024, 1_200_000)):
        for i, U in enumerate(Us): jobs.append((U, W, tgt, 7000+W+i, 'iid', 0.0, 4_000_000, 9e9))
    with Pool(7) as p: res = p.map(_job, jobs)
    return res

def corr2():
    jobs = []
    for mode in ('slot', 'arrival'):
        for i, U in enumerate((0.0, 0.6, 1.5)):
            jobs.append((U, 256, 1_500_000, 900+i, mode, 0.3, 4_000_000, 9e9))
    with Pool(6) as p: res = p.map(_job, jobs)
    return res

def corr():
    jobs = []
    for mode, lam in (('slot', 0.3), ('slot', -0.3), ('arrival', 0.3), ('arrival', -0.3)):
        for i, U in enumerate((0.0, 0.6, 1.5)):
            jobs.append((U, 64, 1_000_000, 500+i, mode, lam))
    with Pool(6) as p: res = p.map(_job, jobs)
    return res

def walk():
    """mean-field stochastic walk: links of node side 1; a link at share u holds L_int places (dithered L0*4w^2), each crossed by a geometric wait with
    success p = 2aw / (L0 * 4 w^2) per tick (TB dealt to the walker's place). Transit along a line at impact parameter b past mass M, U(r) = M/r."""
    rng = np.random.default_rng(11); L0 = 64; out = {}
    def link_times(Uarr, nw):
        a, w = shares(Uarr); Lreal = L0*4*w*w; p = 2*a*w/Lreal
        Lint = np.floor(Lreal[None, :] + rng.random((nw, len(Uarr)))).astype(np.int64)
        fails = rng.negative_binomial(Lint, np.broadcast_to(p[None, :], Lint.shape))
        return Lint + fails
    # local law from walks at constant U: relative link time
    Ug = np.array([0.0, 0.05, 0.1, 0.2, 0.4, 0.8, 1.2, 1.5])
    tt = link_times(np.repeat(Ug, 1), 400000); tm = tt.mean(0); ts = tt.std(0)
    rel = tm/tm[0]; a, w = shares(Ug)
    out['law'] = dict(U=Ug.tolist(), link_time_rel=rel.tolist(), exact=(4*w**3/a/(4*0.125/0.5)).tolist(), rel_sd=(ts/tm).tolist(), rel_sd_pred=(1/np.sqrt(L0*4*w*w)).tolist(),
                      unshared_1_over_N=(w/a).tolist(), clock_per_place=(tm[0]/ (tm/ (L0*4*w*w))/ (tm[0]/L0)).tolist())
    # per-place waits (body's phase rate relative to vacuum = (1/wait)/(1/wait0))
    Lreal = L0*4*w*w; wait = tm/Lreal; out['body_clock_measured'] = (wait[0]/wait).tolist(); out['N'] = (a/w).tolist()
    # first-order coefficient of the link time from walks at small U (central difference, fit)
    cf = np.polyfit(Ug[:5], rel[:5], 2); out['link_time_fit_coeffs_in_U'] = cf.tolist()     # rel = 1 + k1 U + k2 U^2 (+...)
    # Shapiro: transit along x in [-X, X], impact b
    X = 4000; b = 100.0; res = {}
    xs = np.arange(-X, X) + 0.5; r = np.sqrt(xs**2 + b*b)
    for M in (0.5, 2.0, 4.0):
        U = M/r; nw = 3000
        t = link_times(U, nw).sum(1); t0 = (np.broadcast_to(0, (1,)) + link_times(np.zeros_like(U), nw).sum(1))
        a_, w_ = shares(U); Lr = L0*4*w_**2; vac = L0*2*L0 / 1.0      # vacuum link time 2 L0^2? p0 = 1/(2 L0): L0 places * 2 L0 ticks
        vac_link = L0*(2*L0)
        dt = t.mean() - len(U)*vac_link; dterr = t.std()/sqrt(nw)
        newton_first = np.sum(U*vac_link)            # first-order delay of a clock-only (K = 1): 1/N - 1 = U + ..
        exact_shared = np.sum((4*w_**3/a_/(4*0.125/0.5) - 1)*vac_link)
        exact_unshared = np.sum((w_/a_ - 1)*vac_link)
        res[f'M={M}'] = dict(Umax=float(U.max()), delay=float(dt), err=float(dterr), over_newton_first=float(dt/newton_first), shared_exact_ratio=float(exact_shared/newton_first),
                             unshared_exact_ratio=float(exact_unshared/newton_first), measured_over_shared_exact=float(dt/exact_shared), meas_rel_sd_total=float(t.std()/t.mean()))
        print('walk', M, res[f'M={M}'], flush=True)
    out['shapiro'] = res
    # bending from the measured local law n(U) = rel(U): deflection = int d/db ln n dx, compare with the bare-Newton (n = 1 + U) value
    Uf = np.linspace(0, 0.1, 21); relf = np.interp(Uf, Ug, rel)
    # use direct high-statistics for small U
    tt2 = link_times(Uf, 600000).mean(0); rel2 = tt2/tt2[0]
    k1 = np.polyfit(Uf, rel2, 2)[1]; out['k1_measured_small_U'] = float(k1); out['K_bending_measured'] = float(k1/1.0)   # n = 1 + k1 U ; Newton-only (clock alone): k1 = 1 -> K = k1
    out['K_note'] = 'K = k1: first-order coefficient of the measured link-time law in U (U = M/r), the bare Newton (clock alone, 1/N) gives k1 = 1, the shared law gives 2'
    return out

def beta():
    from scipy.linalg import solve_banded
    import sympy as sp
    r0 = 4.0; J = 400; R = r0 + J; r = r0 + np.arange(J+1); cw = (r[:-1]+0.5)**2; T = 1.0
    def solve_profile(Lmid, nin, nout):
        c = cw/Lmid; n = np.zeros(J+1); n[0] = nin; n[-1] = nout
        ab = np.zeros((3, J-1)); rhs = np.zeros(J-1)
        for j in range(1, J):
            ab[1, j-1] = c[j-1]+c[j]
            if j > 1: ab[2, j-2] = -c[j-1]
            if j < J-1: ab[0, j] = -c[j]
        rhs[0] += c[0]*nin; rhs[-1] += c[J-1]*nout
        n[1:-1] = solve_banded((1, 1), ab, rhs); return n
    out = {}
    for U0 in (0.2, 0.5, 1.0):
        nin = T/2*(1+U0/2); res = {}
        for reading in ('A: places transmit (no events of their own)', 'C: every place an event/scatter (conduction 1/L)'):
            Lm = np.ones(J)
            for it in range(40):
                n = solve_profile(Lm, nin, T/2); psi = 2*n/T; psim = 0.5*(psi[:-1]+psi[1:])
                Lm = np.ones(J) if reading[0] == 'A' else psim**2
            harmA = T/2 + (nin-T/2)*(1/r-1/R)/(1/r0-1/R)
            invn = 1/nin + (1/(T/2)-1/nin)*(1/r0-1/r)/(1/r0-1/R); harmC = 1/invn
            res[reading] = dict(dev_n_harmonic=float(np.abs(n-harmA).max()), dev_1_over_n_harmonic=float(np.abs(n-harmC).max()))
        out[f'U0={U0}'] = res; print(U0, res, flush=True)
    u, s = sp.symbols('u s')
    # A: n harmonic: u = M/(2r); N = (1-u)/(1+u); Phi = -n1 u with N = 1 + n1 u -> n1 = -2, Phi = 2u; g_tt = N^2 = 1 - 2Phi + 2 beta Phi^2
    gA = sp.series(((1-u)/(1+u))**2, u, 0, 3).removeO(); Phi = 2*u
    bA = sp.solve(sp.Eq(gA.coeff(u, 2)*u**2, 2*sp.Symbol('b')*Phi**2), sp.Symbol('b'))[0]
    # C: 1/n harmonic: psi = 1/(1-s), N = 2/psi - 1 = 1 - 2 s; Phi = 2 s ; g_tt = N^2
    gC = sp.series((1-2*s)**2, s, 0, 3).removeO(); PhiC = 2*s
    bC = sp.solve(sp.Eq(gC.coeff(s, 2)*s**2, 2*sp.Symbol('b')*PhiC**2), sp.Symbol('b'))[0]
    out['beta_A'] = float(bA); out['beta_C'] = float(bC)
    return out

if __name__ == '__main__':
    part = sys.argv[1]; t = time.time()
    res = globals()[part]()
    json.dump(res, open(HERE + f'results_{part}.json', 'w'), indent=1, default=str)
    print(part, 'done', round(time.time()-t, 1), 's')
    if part in ('mc', 'corr', 'mc2', 'corr2'):
        for r in res: print({k: (round(v, 5) if isinstance(v, float) else v) for k, v in r.items()}, flush=True)
    elif part in ('ana', 'beta', 'bd', 'walk'): print(json.dumps(res, indent=1, default=str)[:6000])
