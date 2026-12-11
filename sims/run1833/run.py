"""Run 1833: amplifiers above E8 for the mass matrices' ratios. See lab_notes.md.
Measured masses are a GUIDE throughout. Exact where marked; most is floating point (digits)."""
import sys, os, json, math, itertools, ast
from fractions import Fraction as F
import numpy as np
from scipy.optimize import minimize_scalar, fsolve, brentq
HERE = os.path.dirname(os.path.abspath(__file__))
RES = {}
OUT = []
def say(*a):
    s = " ".join(str(x) for x in a); print(s); OUT.append(s)
rng = np.random.default_rng(1833)

# ---------------- measured masses (MeV), guide only
def pdg(path, key):
    d = json.load(open(path))
    for p in d['summaries']['properties']:
        if p['pdgid'] == key:
            v = p['pdg_values'][0]; return v['value'], v['error_positive']
ROOT = '<local-path>'
me, sme = pdg(ROOT + '/run1783/pdg/S003.json', 'S003M')
mm, smm = pdg(HERE + '/pdg/S004.json', 'S004M')
mt, smt = 1776.93, 0.09                       # PDG value_text +-0.09 (the cached error_positive is 0.0849: smaller)
LEP = dict(e=(me, sme), mu=(mm, smm), tau=(mt, smt))
QD = dict(d=(4.70, 0.07), s=(92.9, 0.7), b=(4186.0, 6.0))            # MeV; scale dependent
QU = dict(u=(2.16, 0.07), c=(1272.9, 4.5), t=(172600.0, 270.0))
def lnratio(sec, a, b):
    (ma, sa), (mb, sb) = sec[a], sec[b]
    return math.log(ma / mb), math.hypot(sa / ma, sb / mb)
SECT = {'lepton': (LEP, ('e', 'mu', 'tau')), 'down': (QD, ('d', 's', 'b')), 'up': (QU, ('u', 'c', 't'))}
RES['masses_MeV'] = {k: {kk: list(vv) for kk, vv in v[0].items()} for k, v in SECT.items()}

# ---------------- stretches
LAM = {'E10': 1.17628081826, 'E11': 1.23039143441, 'E12': 1.26123096113713885, 'E13': 1.28063815627, 'E16': 1.30840900621}
STR = {}
for k, v in LAM.items():
    STR[k] = math.log(v); STR[k + '^2'] = 2 * math.log(v)
RES['stretches'] = {k: math.exp(v) for k, v in STR.items()}

# =============== 1. table: ln(m_a/m_b)/ln(S)
say("=== 1. log-ratios in units of each stretch (guide: measured masses)")
tab = {}
for sec, (D, names) in SECT.items():
    pairs = [(names[1], names[0]), (names[2], names[1]), (names[2], names[0])]
    for a, b in pairs:
        y, sy = lnratio(D, a, b)
        row = {}
        for sn, L in STR.items():
            x = y / L; sx = sy / L
            ni = round(x); d_i = x - ni
            n2 = round(2 * x) / 2; n3 = round(3 * x) / 3
            row[sn] = dict(x=x, sx=sx, nearest_int=ni, dev_int=d_i, dev_int_sigma=abs(d_i) / sx,
                           dev_int_rel_mass=math.expm1(abs(d_i) * L),
                           dev_half_sigma=abs(x - n2) / sx, dev_third_sigma=abs(x - n3) / sx)
        tab[f'{sec}:{a}/{b}'] = dict(lnratio=y, sigma=sy, ratio=math.exp(y), row=row)
RES['table'] = tab
for key, v in tab.items():
    say(f"-- {key}: ratio {v['ratio']:.5g}  ln {v['lnratio']:.6f} +- {v['sigma']:.2g}")
    for sn in STR:
        r = v['row'][sn]
        say(f"   {sn:7s} x={r['x']:10.5f} +- {r['sx']:.1e}  nearest {r['nearest_int']:3d} dev {r['dev_int']:+.4f} = {r['dev_int_sigma']:.3g} sigma, {100*r['dev_int_rel_mass']:.2f}% in mass; half {r['dev_half_sigma']:.3g} s, third {r['dev_third_sigma']:.3g} s")

# =============== 1b/2. matrix shape + whole-number steps
def svals(t):                       # (s0, s1, s2) with s1=1, s2=t, s0^2=s1^2+s2^2
    return np.array([np.sqrt(1 + t * t), 1.0 * np.ones_like(t), t])
PERMS = list(itertools.permutations(range(3)))     # perm[k] = which s goes to generation k (k=0 lightest label e, 1 mu, 2 tau)
def curve(t, perm):
    S = svals(t); se, smu, stau = S[perm[0]], S[perm[1]], S[perm[2]]
    return np.log(smu / se), np.log(stau / smu)
def best_fit(y1, y2, L, perm, tg):
    a1, a2 = curve(tg, perm)
    d1 = y1 - a1; d2 = y2 - a2
    n1 = np.round(d1 / L); n2 = np.round(d2 / L)
    rho = np.hypot(d1 - n1 * L, d2 - n2 * L)
    i = int(np.argmin(rho))
    N1, N2 = n1[i], n2[i]
    lo = tg[max(i - 3, 0)]; hi = tg[min(i + 3, len(tg) - 1)]
    def f(t):
        A1, A2 = curve(np.array([t]), perm)
        return float(np.hypot(y1 - A1[0] - N1 * L, y2 - A2[0] - N2 * L))
    r = minimize_scalar(f, bounds=(lo, hi), method='bounded', options=dict(xatol=1e-14))
    t = r.x if r.fun < rho[i] else tg[i]
    return min(r.fun, rho[i]), t, int(N1), int(N2)
TG = np.exp(np.linspace(math.log(1e-4), 0.0, 3001))
yL1, sL1 = lnratio(LEP, 'mu', 'e'); yL2, sL2 = lnratio(LEP, 'tau', 'mu')
RES['lepton_y'] = [yL1, sL1, yL2, sL2]
say("\n=== 2a. pure ladder (equal steps n, real) with the matrix (s0,s1,s2) = (sqrt(1+t^2),1,t): n* per stretch and per assignment")
lad = {}
for sn, L in STR.items():
    for perm in PERMS:
        # a1(t) - a2(t) = y1 - y2
        g = lambda t: (lambda a: a[0] - a[1])(curve(np.array([t]), perm)) - (yL1 - yL2)
        ts = np.exp(np.linspace(math.log(1e-4), 0, 4001)); vals = [g(t)[0] if hasattr(g(t), '__len__') else g(t) for t in ts]
        sols = []
        for i in range(len(ts) - 1):
            if vals[i] * vals[i + 1] < 0:
                t0 = brentq(lambda t: float(np.squeeze(g(t))), ts[i], ts[i + 1], xtol=1e-15)
                a1, a2 = curve(np.array([t0]), perm)
                n = (yL1 - a1[0]) / L
                sols.append((t0, float(n)))
        lad[f'{sn}|{perm}'] = sols
        for t0, n in sols:
            say(f"   {sn:7s} perm(e,mu,tau)=s{perm}: t={t0:.5f} n*={n:9.4f}  nearest {round(n)} dev {n-round(n):+.4f} steps = {100*math.expm1(abs(n-round(n))*L):.2f}% in mass")
RES['ladder_real_n'] = {k: v for k, v in lad.items()}
say("   (equal steps: a1-a2 must equal 2.509; the matrix supplies it only through t, so n* follows; a whole n* would be one test)")

say("\n=== 2b. lepton scan: whole steps (n_mu, n_tau from e), t free in (1e-4, 1], all 6 assignments; residual in ln(mass)")
scan = {}
for sn, L in STR.items():
    best = None
    for perm in PERMS:
        r = best_fit(yL1, yL2, L, perm, TG)
        if best is None or r[0] < best[0][0]: best = (r, perm)
    (rho, t, n1, n2), perm = best
    scan[sn] = dict(rho=rho, t=t, n1=n1, n2=n2, perm=perm)
    # also all perms listed
    scan[sn]['all'] = {str(p): best_fit(yL1, yL2, L, p, TG) for p in PERMS}
RES['lepton_scan'] = scan
# chance: random targets in a box around the measured
NR = 250
chance = {sn: [] for sn in STR}
for _ in range(NR):
    y1 = yL1 + rng.uniform(-1, 1); y2 = yL2 + rng.uniform(-0.7, 0.7)
    for sn, L in STR.items():
        chance[sn].append(min(best_fit(y1, y2, L, p, TG)[0] for p in PERMS))
for sn in STR:
    c = np.array(chance[sn]); s = scan[sn]
    s['chance_p_le_observed'] = float((c <= s['rho']).mean()); s['chance_median'] = float(np.median(c))
    chi = math.hypot(0, 0)
    say(f"   {sn:7s} best rho={s['rho']:.3e} (in sigma ~ {s['rho']/sL1:.3g} on mu/e, {s['rho']/sL2:.3g} on tau/mu)  t={s['t']:.5f} steps(n_mu,n_tau-n_mu)=({s['n1']},{s['n2']}) perm s{s['perm']}; chance: median best {s['chance_median']:.2e}, P(random <= this)={s['chance_p_le_observed']:.2f} (N={NR})")
allmin = np.min([np.array(chance[sn]) for sn in STR], axis=0)
obsmin = min(scan[sn]['rho'] for sn in STR)
RES['lepton_scan_overall'] = dict(obs_min=obsmin, P_random_le=float((allmin <= obsmin).mean()))
say(f"   over all 10 stretches: best {obsmin:.3e}; P(random target does at least as well) = {(allmin <= obsmin).mean():.2f}")

# equal-step candidates (n,n) : what would the lepton residual be, with integer n and best t
say("\n   equal whole steps (n,n), t free: best residual per stretch (the 'geometric ladder with integer n')")
eq = {}
for sn, L in STR.items():
    bb = None
    for perm in PERMS:
        a1s, a2s = curve(TG, perm)
        for n in range(1, 80):
            rho = np.hypot(yL1 - a1s - n * L, yL2 - a2s - n * L); i = int(np.argmin(rho))
            if bb is None or rho[i] < bb[0]: bb = (float(rho[i]), n, float(TG[i]), perm)
    eq[sn] = bb; say(f"   {sn:7s} best (grid) rho={bb[0]:.3e} at n={bb[1]}, t={bb[2]:.4f}, perm s{bb[3]}")
RES['lepton_equal_steps'] = eq
def eqbest(y1, y2, L):
    b = 9e9
    for perm in PERMS:
        a1s, a2s = curve(TG, perm)
        for n in range(1, 80):
            b = min(b, float(np.min(np.hypot(y1 - a1s - n * L, y2 - a2s - n * L))))
    return b
chE = [eqbest(yL1 + rng.uniform(-1, 1), yL2 + rng.uniform(-0.7, 0.7), STR['E12']) for _ in range(120)]
RES['equal_steps_E12_chance'] = dict(observed=eq['E12'][0], P_random_le=float((np.array(chE) <= eq['E12'][0]).mean()), median=float(np.median(chE)))
say(f"   chance for the E12 equal-step (23,23) residual {eq['E12'][0]:.2e}: median random {np.median(chE):.2e}, P(random <= this) = {(np.array(chE) <= eq['E12'][0]).mean():.2f} (N=120)")

# prediction of the down quarks from lepton scans (same perm, same steps, same t): guide
say("\n   predictions for the down quarks (d,s,b) from each stretch's best lepton solution: same assignment, same t, same whole steps")
yD1, sD1 = lnratio(QD, 's', 'd'); yD2, sD2 = lnratio(QD, 'b', 's')
pred = {}
for sn, L in STR.items():
    s = scan[sn]; perm = s['perm']; t = np.array([s['t']])
    a1, a2 = curve(t, perm)
    r1 = math.exp(a1[0] + s['n1'] * L); r2 = math.exp(a2[0] + s['n2'] * L)
    pred[sn] = dict(s_over_d=r1, b_over_s=r2, measured=[math.exp(yD1), math.exp(yD2)])
    say(f"   {sn:7s} predicts s/d={r1:.4g}, b/s={r2:.4g}  (PDG-quoted: {math.exp(yD1):.4g}, {math.exp(yD2):.4g})")
RES['down_prediction_from_leptons'] = pred
say("   up quarks (0,s1,s2): u is exactly 0 in this reading (measured u/c = %.2e, u/d = %.2f); c/t has one free ratio of s: no test" % (QU['u'][0] / QU['c'][0], QU['u'][0] / QD['d'][0]))

# down quark own scan (what steps would a separate fit need?)
say("\n   down quarks fitted on their own (own t, whole steps): best per stretch")
dscan = {}
for sn, L in STR.items():
    bb = None
    for perm in PERMS:
        r = best_fit(yD1, yD2, L, perm, TG)
        if bb is None or r[0] < bb[0][0]: bb = (r, perm)
    dscan[sn] = dict(rho=bb[0][0], t=bb[0][1], n1=bb[0][2], n2=bb[0][3], perm=bb[1])
    say(f"   {sn:7s} rho={bb[0][0]:.3e} t={bb[0][1]:.4f} steps=({bb[0][2]},{bb[0][3]}) perm s{bb[1]}  (steps differ from the leptons' ({scan[sn]['n1']},{scan[sn]['n2']}))")
RES['down_own_scan'] = dscan

# =============== 1c. the electron root's worldline (run 1821): T(k), |z|^2(k)
w = json.load(open(ROOT + '/run1821/results.json'))['electron_worldline']
Tk = np.array([r[3] for r in w], dtype=float); Zk = np.array([r[1] for r in w], dtype=float)
say("\n=== 2c. worldline of the electron root under the twelve-turn (run 1821): masses as T(k) or |z|^2(k) or |z|, k = turns")
wl = {}
def triple_search(Q, y1, y2):
    ks = [k for k in range(1, len(Q)) if Q[k] > 0]
    best = (9e9, None)
    lq = np.log(Q)
    for a in ks:
        for b in ks:
            if b <= a: continue
            for c in ks:
                if c <= b: continue
                r = math.hypot(lq[b] - lq[a] - y1, lq[c] - lq[b] - y2)
                if r < best[0]: best = (r, (a, b, c))
    return best
for name, Q in (('T', Tk), ('|z|', np.sqrt(Zk)), ('|z|^2', Zk)):
    b = triple_search(Q, yL1, yL2)
    ch = []
    for _ in range(150):
        ch.append(triple_search(Q, yL1 + rng.uniform(-1, 1), yL2 + rng.uniform(-0.7, 0.7))[0])
    p = float((np.array(ch) <= b[0]).mean())
    wl[name] = dict(rho=b[0], k=b[1], chance_p=p, chance_median=float(np.median(ch)))
    say(f"   {name:6s} best triple (k_e,k_mu,k_tau)={b[1]} residual {b[0]:.3e} in ln; random targets: median {np.median(ch):.2e}, P(random <= this)={p:.2f}")
RES['worldline_triples'] = wl
say("   T(k) = " + str([int(v) for v in Tk[:16]]) + "...; ratios T(k+1)/T(k) -> lambda_12 = 1.2612: the steps between k's are unequal only by the transient")

# =============== 3. see-saw on the real 5 x 10 structure (E8 bracket, run 1830's construction)
say("\n=== 3. see-saw: the 5 x 10 ring matrix (E8 bracket) with a heavy mass on two ring places")
sys.path.insert(0, ROOT + '/batch7'); sys.path.insert(0, '<local-path>')
import lib_hinge as lh
FR = json.load(open(ROOT + '/run1826/frames.json'))['project']
LAB = FR['labels']
RT = [tuple(l['root']) for l in LAB]; IDX = {r: i for i, r in enumerate(RT)}
for l in LAB:
    l['tlp'] = ast.literal_eval(l['tl']) if l['tl'] != 'None' else None
    for k in ('Y', 'T3', 'Q'): l[k] = F(l[k])
def sel(kind, Q): return [i for i in range(240) if LAB[i]['kind'] == kind and LAB[i]['Q'] == Q]
HM = [i for i in range(240) if LAB[i]['kind'] == 'L' and LAB[i]['Q'] == 0]
Se = sel('L', F(-1)); Te = sel('ebar', F(-1))
def Nij(h, m):
    s = lh.e8.add(RT[h], RT[m])
    if s not in lh.ROOT_SET: return 0, None
    return lh.bracket_N(RT[h], RT[m]), IDX[s]
def block(Hset, S, T, coef):
    Sx = {i: n for n, i in enumerate(S)}; Tx = {i: n for n, i in enumerate(T)}
    M = np.zeros((len(T), len(S)), dtype=complex)
    for hn, h in enumerate(Hset):
        for m in S:
            n, t = Nij(h, m)
            if n != 0 and t in Tx: M[Tx[t], Sx[m]] += coef[hn] * n
    return M
obj_row = [LAB[i]['tlp'] for i in Te]; obj_col = [LAB[i]['tlp'] for i in Se]
RES['seesaw_row_labels'] = [str(x) for x in obj_row]
say("   rows (ebar partners) tlp:", obj_row)
M_u = block(HM, Se, Te, np.ones(len(HM)))
sv_u = np.linalg.svd(M_u, compute_uv=False)
say("   uniform background singular values:", np.round(sv_u, 5), " squares:", np.round(sv_u ** 2, 4))
RES['uniform_sv'] = [float(x) for x in sv_u]
def objnum(t):       # ring object of a row: ('1', a)
    return t[1]
rows_obj = [objnum(t) for t in obj_row]
say("   row objects:", rows_obj)
def ext_spectrum(M, S_rows, Mbig):
    """symmetric 15 x 15 [[Dm, M],[M^T, 0]], Dm = Mbig on rows in S_rows. |eigenvalues|."""
    nR, nL = M.shape
    A = np.zeros((nR + nL, nR + nL), dtype=complex)
    A[:nR, nR:] = M; A[nR:, :nR] = M.T
    for r in S_rows: A[r, r] = Mbig
    # complex symmetric: Takagi values = singular values of A
    return np.sort(np.linalg.svd(A, compute_uv=False))[::-1]
def dirac_ext(M, S_rows, Mbig):
    nR, nL = M.shape
    B = np.zeros((nR, nL + len(S_rows)), dtype=complex); B[:, :nL] = M
    for j, r in enumerate(S_rows): B[r, nL + j] = Mbig
    return np.sort(np.linalg.svd(B, compute_uv=False))[::-1]
ss = {}
for lab, S_rows in (('adjacent objects 0,1', [rows_obj.index(0), rows_obj.index(1)]), ('distance-2 objects 0,2', [rows_obj.index(0), rows_obj.index(2)])):
    d = {}
    for Mbig in (1e1, 1e2, 1e3, 1e4):
        sp_ = ext_spectrum(M_u, S_rows, Mbig); dd = dirac_ext(M_u, S_rows, Mbig)
        d[str(Mbig)] = dict(symmetric15=[float(x) for x in sp_], dirac5x12=[float(x) for x in dd])
        say(f"   [{lab}] M={Mbig:g}: symmetric 15x15 singular values (nonzero): {np.round(sp_[sp_>1e-9],6)}")
        say(f"        Dirac 5x12 (heavy partner states appended) singular values: {np.round(dd,6)}")
    # minor of the 3 light rows
    light = [r for r in range(5) if r not in S_rows]
    sv_minor = np.linalg.svd(M_u[light, :], compute_uv=False)
    d['minor_3x10_uniform_sv'] = [float(x) for x in sv_minor]
    say(f"   [{lab}] the 3x10 minor (rows not heavy), uniform: {np.round(sv_minor,5)}")
    ss[lab] = d
RES['seesaw_uniform'] = ss
# generic backgrounds: do the two suppressed masses scale as 1/M, and what ratios appear
gen = []
for _ in range(400):
    c = rng.normal(size=10) + 1j * rng.normal(size=10) if rng.random() < 0.5 else rng.normal(size=10)
    c = c * np.exp(rng.normal(size=10) * rng.choice([0.0, 0.5, 1.5]))
    M = block(HM, Se, Te, c)
    S_rows = [rows_obj.index(0), rows_obj.index(1)]
    s1 = ext_spectrum(M, S_rows, 1e3); s2 = ext_spectrum(M, S_rows, 1e4)
    # singular values of the complex symmetric A: eigen-doubling is absent; take the 15 values, sort
    gen.append((s1, s2))
def split(s):
    s = np.sort(s)[::-1]
    return s
sup_ratio = []; sc = []; hier = []
for s1, s2 in gen:
    a = np.sort(s1)[::-1]; b = np.sort(s2)[::-1]
    # smallest two nonzero ones: indices by magnitude; identify 'suppressed' as those that drop ~ 10x when M goes 10x up
    drop = (a / np.maximum(b, 1e-30))
    sup = [i for i in range(15) if 5 < drop[i] < 20 and a[i] > 1e-12]
    sc.append(len(sup))
    if len(sup) >= 2: sup_ratio.append(float(a[sup[0]] / a[sup[1]]))
    light = a[(a < 1e2) & (a > 1e-9)]
    if len(light) >= 3: hier.append(float(light.max() / light.min()))
RES['seesaw_generic'] = dict(n_with_two_suppressed=int(sum(1 for x in sc if x >= 2)), n=len(sc),
                              suppressed_ratio_quantiles=[float(x) for x in np.quantile(sup_ratio, [0, 0.1, 0.5, 0.9, 1])] if sup_ratio else None,
                              light_max_over_min_quantiles=[float(x) for x in np.quantile(hier, [0, 0.1, 0.5, 0.9, 1])] if hier else None)
say("   generic backgrounds (400, real/complex, log-spread coefficients), heavy mass on objects 0,1:", RES['seesaw_generic'])

# =============== 4. the walk's nonlinearity: mass = tan(kappa s)
say("\n=== 4. tan reading: m_k = |tan(kappa * s_k)|, (s0,s1,s2)=(sqrt(1+t^2),1,t), solve kappa,t from the two lepton ratios (2 unknowns, 2 facts)")
tsols = []
def eqs(p, perm):
    kap, t = p
    S = [math.sqrt(1 + t * t), 1.0, t]
    th = [kap * S[perm[k]] for k in range(3)]
    m = [abs(math.tan(x)) for x in th]
    if min(m) < 1e-300: return [1e3, 1e3]
    return [math.log(m[1] / m[0]) - yL1, math.log(m[2] / m[1]) - yL2]
for perm in PERMS:
    found = []
    for kap0 in np.linspace(0.05, 12, 120):
        for t0 in (0.05, 0.15, 0.3, 0.5, 0.7, 0.9):
            try:
                sol, info, ier, msg = fsolve(eqs, [kap0, t0], args=(perm,), full_output=True, xtol=1e-13)
            except Exception: continue
            if ier != 1: continue
            kap, t = sol
            if not (1e-6 < t <= 1 and 0 < kap < 40): continue
            if np.hypot(*eqs(sol, perm)) > 1e-9: continue
            if any(abs(kap - k2) < 1e-7 and abs(t - t2) < 1e-7 for k2, t2 in found): continue
            found.append((float(kap), float(t)))
    for kap, t in sorted(found):
        S = [math.sqrt(1 + t * t), 1.0, t]
        smax = max(kap * x for x in S)
        tsols.append(dict(perm=perm, kappa=kap, t=t, kappa_s0=kap * S[0], branch=int(kap * S[0] // (math.pi / 2)) , angles=[kap * S[perm[k]] for k in range(3)]))
tsols.sort(key=lambda d: d['kappa'])
RES['tan_solutions'] = tsols
say(f"   {len(tsols)} solutions with kappa < 40; the first (smallest kappa):")
for d in tsols[:10]:
    say(f"   perm s{d['perm']}  kappa={d['kappa']:.6f}  t={d['t']:.6f}  angles(e,mu,tau)={[round(x,5) for x in d['angles']]}  = in units of pi/2: {[round(x/(math.pi/2),5) for x in d['angles']]}")
first_branch = [d for d in tsols if max(d['angles']) < math.pi / 2]
say(f"   solutions with every angle below pi/2 (principal branch): {len(first_branch)}")
for d in first_branch: say(f"      perm s{d['perm']} kappa={d['kappa']:.6f} t={d['t']:.6f} angle(max)/(pi/2)={max(d['angles'])/(math.pi/2):.6f}; 1 - that = {1-max(d['angles'])/(math.pi/2):.2e}")
natural = {'pi/2': math.pi / 2, 'pi/(2 sqrt2)': math.pi / (2 * math.sqrt(2)), 'pi/4': math.pi / 4, '2/9': 2 / 9, '1': 1.0, 'pi/(2 sqrt3)': math.pi / (2 * math.sqrt(3)), '30*(2/9)/30=2/9; 2pi/30': 2 * math.pi / 30}
RES['tan_natural_values'] = natural
if first_branch:
    for d in first_branch:
        say("      kappa vs natural values:", {k: round(d['kappa'] / v, 4) for k, v in natural.items()})
# a day of 30 ticks: kappa' = 30 kappa solves the same equations: kappa = kappa'/30
say("   a day-fold accumulation tan(30 m): same equations with kappa' = 30 kappa; the solution list above holds with kappa = kappa'/30; so m_0 = kappa'/30 for the first %d solutions:" % min(6, len(tsols)))
for d in tsols[:6]: say(f"      kappa'={d['kappa']:.5f} -> m scale kappa={d['kappa']/30:.6f} (2/9 = {2/9:.6f}; ratio {d['kappa']/30/(2/9):.4f})")
# sensitivity of the principal solution
say("   density of solutions: count by kappa range [0,10),[10,20),[20,30),[30,40):", [sum(1 for d in tsols if a <= d['kappa'] < a + 10) for a in (0, 10, 20, 30)])

# =============== 5. iteration of the matrix: m ~ s^N
say("\n=== 5. iteration: masses s^N. (a) uniform background (sqrt10, sqrt7, sqrt3); (b) the relation s0^2=s1^2+s2^2 with s = m^(1/N)")
Nlist = [1, 2, 3, 5, 6, 10, 15, 30]
yt, st_ = lnratio(LEP, 'tau', 'mu'); ym, sm_ = lnratio(LEP, 'mu', 'e'); yte, ste = lnratio(LEP, 'tau', 'e')
uni = {}
for N in Nlist:
    r = dict(tau_mu=(10 / 7) ** (N / 2), mu_e=(7 / 3) ** (N / 2), tau_e=(10 / 3) ** (N / 2))
    uni[N] = r
    say(f"   N={N:2d}: (10/7)^(N/2)={r['tau_mu']:.5g}  (7/3)^(N/2)={r['mu_e']:.5g}  (10/3)^(N/2)={r['tau_e']:.5g}   [targets tau/mu={math.exp(yt):.5g}, mu/e={math.exp(ym):.5g}, tau/e={math.exp(yte):.5g}]")
RES['iter_uniform'] = {str(k): v for k, v in uni.items()}
Nneed = dict(tau_mu_from_10_7=2 * yt / math.log(10 / 7), mu_e_from_7_3=2 * ym / math.log(7 / 3), tau_e_from_10_3=2 * yte / math.log(10 / 3),
             mu_e_from_10_7=2 * ym / math.log(10 / 7), tau_mu_from_7_3=2 * yt / math.log(7 / 3))
RES['iter_uniform_N_needed'] = Nneed
say("   real N that would give each measured ratio from each uniform-background ratio:", {k: round(v, 4) for k, v in Nneed.items()})
say("   (10/7)^15 = %.4f vs mu/e = %.4f (%.2f%%); no single N fits both tau/mu from sqrt(10/7) and mu/e from sqrt(7/3)" % ((10 / 7) ** 15, math.exp(ym), 100 * ((10 / 7) ** 15 / math.exp(ym) - 1)))

def relation_defect(D, names, N):
    (mlo, slo), (mmid, smid), (mhi, shi) = D[names[0]], D[names[1]], D[names[2]]
    pred = (mlo ** (2 / N) + mmid ** (2 / N)) ** (N / 2)
    return pred, mhi
iterate = {}
for secname in ('lepton', 'down'):
    D, names = SECT[secname]
    rows = {}
    f = lambda N: D[names[2]][0] ** (2 / N) - D[names[1]][0] ** (2 / N) - D[names[0]][0] ** (2 / N)
    Ns = np.linspace(1.01, 200, 40000); fv = [f(N) for N in Ns]
    roots = [brentq(f, Ns[i], Ns[i + 1]) for i in range(len(Ns) - 1) if fv[i] * fv[i + 1] < 0]
    # error on N*: Monte Carlo on the masses
    mcN = []
    for _ in range(400):
        mv = {k: rng.normal(D[k][0], D[k][1]) for k in names}
        g = lambda N: mv[names[2]] ** (2 / N) - mv[names[1]] ** (2 / N) - mv[names[0]] ** (2 / N)
        try: mcN.append(brentq(g, 1.01, 200))
        except Exception: pass
    rows['N_star'] = roots; rows['N_star_mc_mean_std'] = [float(np.mean(mcN)), float(np.std(mcN))] if mcN else None
    say(f"   {secname}: real N* with m_hi^(2/N) = m_mid^(2/N) + m_lo^(2/N): {[round(r,4) for r in roots]}; Monte Carlo over the quoted errors: {rows['N_star_mc_mean_std']}")
    for N in [1, 2, 3, 4, 5, 6, 8, 10, 12, 14, 14.5, 15, 20, 30]:
        pred, meas = relation_defect(D, names, N)
        sig = D[names[2]][1]
        rows[str(N)] = dict(pred_hi=pred, meas_hi=meas, rel=pred / meas - 1, sigma_units=(pred - meas) / sig)
        say(f"      N={N:4g}: m_{names[2]} predicted from the other two = {pred:.6g} MeV vs {meas:.6g}: {100*(pred/meas-1):+.3f} %  ({(pred-meas)/sig:+.3g} sigma of the quoted error)")
    if secname == 'down':
        mc10 = []
        for _ in range(400):
            mv = {k: D[k][0] * math.exp(rng.normal(0, 0.1)) for k in names}
            g = lambda N: mv[names[2]] ** (2 / N) - mv[names[1]] ** (2 / N) - mv[names[0]] ** (2 / N)
            try: mc10.append(brentq(g, 1.01, 200))
            except Exception: pass
        rows['N_star_mc_10pct_each_mass'] = [float(np.mean(mc10)), float(np.std(mc10))]
        say(f"      with a 10 % scale uncertainty on each quark mass N* = {np.mean(mc10):.2f} +- {np.std(mc10):.2f} (guide)")
    if roots:
        Ns_ = roots[0]; rows['t_at_Nstar'] = (D[names[0]][0] / D[names[1]][0]) ** (1 / Ns_)
        say(f"      at N*: s_lo/s_mid = (m_lo/m_mid)^(1/N*) = {rows['t_at_Nstar']:.5f} (uniform background: sqrt(3/7) = {math.sqrt(3/7):.5f})")
    iterate[secname] = rows
RES['iteration_relation'] = iterate
say("   up quarks: (0,s1,s1,s2,s2): u stays 0 under any power; c/t = (s1/s2)^N is free: no relation to test.")

# minor relation check
say("   does the 3x10 minor keep a relation s_a^2 = s_b^2 + s_c^2? (random real backgrounds, heavy rows objects 0,1)")
viol = []; rat = []
for _ in range(300):
    c = rng.normal(size=10); M = block(HM, Se, Te, c)
    light = [r for r in range(5) if r not in [rows_obj.index(0), rows_obj.index(1)]]
    q = np.sort(np.linalg.svd(M[light, :], compute_uv=False) ** 2)[::-1]
    viol.append(abs(q[0] - q[1] - q[2]) / q[0]); rat.append((q[0] / q[2]) ** 0.5)
RES['minor_relation'] = dict(median_violation=float(np.median(viol)), min_violation=float(np.min(viol)), ratio_max_over_min_quantiles=[float(x) for x in np.quantile(rat, [0, .1, .5, .9, 1])])
say("   ", RES['minor_relation'])
# =============== 6. marks, multiplicities, norm growth
say("\n=== 6. other multipliers above E8 (computed where cheap)")
marks = (2, 3, 4, 6, 5, 4, 3, 2, 1)
RES['marks_sq_sum'] = sum(m * m for m in marks)
say("   marks", marks, "squares sum", RES['marks_sq_sum'])
cands = {'marks {1..6}': [1, 2, 3, 4, 5, 6], 'mark squares {1,4,9,16,25,36}': [1, 4, 9, 16, 25, 36], 'multiplicities (run 1818) {1,8,44}': [1, 8, 44],
         'norm 2+tau^2 along the worldline {2,4,12,20,36,72}': [2, 4, 12, 20, 36, 72]}
mk = {}
for name, vals in cands.items():
    best = None
    for tr in itertools.permutations(vals, 3):
        a, b, c = tr
        if not (a != b and b != c and a != c): continue
        l1, l2 = math.log(b / a), math.log(c / b)
        if l1 == 0 or l2 == 0: continue
        p1, p2 = yL1 / l1, yL2 / l2
        if p1 <= 0 or p2 <= 0: continue
        sp = abs(p1 - p2) / ((p1 + p2) / 2)
        if best is None or sp < best[0]: best = (sp, tr, p1, p2)
    mk[name] = best
    if best: say(f"   {name}: best ordered triple {best[1]} with a common power: needs p={best[2]:.3f} (mu/e) vs p={best[3]:.3f} (tau/mu); spread {100*best[0]:.1f}%")
def marks_chance(vals, y1, y2):
    best = 9
    for a, b, c in itertools.permutations(vals, 3):
        l1, l2 = math.log(b / a), math.log(c / b)
        if l1 <= 0 or l2 <= 0: continue
        p1, p2 = y1 / l1, y2 / l2
        best = min(best, abs(p1 - p2) / ((p1 + p2) / 2))
    return best
for name in ('marks {1..6}', 'norm 2+tau^2 along the worldline {2,4,12,20,36,72}'):
    ch = [marks_chance(cands[name], yL1 + rng.uniform(-1, 1), yL2 + rng.uniform(-0.7, 0.7)) for _ in range(300)]
    mk[name] = mk[name] + (float((np.array(ch) <= mk[name][0]).mean()),)
    say(f"   chance for {name}: P(random target gives spread <= {100*mk[name][0]:.1f}%) = {mk[name][4]:.2f}")
RES['marks_multiplicity'] = {k: (None if v is None else dict(spread=v[0], triple=v[1], p1=v[2], p2=v[3], chance=(v[4] if len(v) > 4 else None))) for k, v in mk.items()}
# multiplicity weighted: mass^2 ~ multiplicity ratio to a power: p needed for tau/e
for name, vals in (('multiplicity 1->8->44', [1, 8, 44]),):
    say(f"   {name}: ln(mu/e)/ln 8 = {yL1/math.log(8):.4f}, ln(tau/mu)/ln(44/8) = {yL2/math.log(5.5):.4f}, ln(tau/e)/ln 44 = {(yL1+yL2)/math.log(44):.4f}")
say("   the day's drift: after 30 ticks an off-link-1 sector grows from |z|^2=2 to 44 (run batch 8 TickAsMotion): ratio 22, not a lepton ratio; and 22^p: p for mu/e = %.3f, for tau/mu = %.3f" % (yL1 / math.log(22), yL2 / math.log(22)))

json.dump(RES, open(HERE + '/results.json', 'w'), indent=1, default=lambda o: float(o) if hasattr(o, '__float__') else str(o))
open(HERE + '/out.txt', 'w').write("\n".join(OUT))
