#!/usr/bin/env python3
"""Run 1913: the remainder R_3 (run 1911, CRY-1467; old labels) as a hinge height: do equal steps carry the masses?
Machine side: the table of R (whole counts, spaced by one). Observer side: masses = READINGS; every comparison is a GUIDE.
Measured masses: cached PDG values (sims/run1884/pdg/*.json), no network. Writes only inside sims/run1913."""
import sys, os, json, itertools, math
sys.dont_write_bytecode = True
import numpy as np
D = os.path.dirname(os.path.abspath(__file__))
PDG = os.path.join(os.path.dirname(D), 'run1884', 'pdg')
OUT = []; RES = {}
def say(*a):
    s = " ".join(str(x) for x in a); print(s, flush=True); OUT.append(s)
rng = np.random.default_rng(1913)

# ---------- 1. data (MeV)
def get(n):
    j = json.load(open(os.path.join(PDG, n + '.json')))
    v = j['pdg_values'][0]; f = 1000.0 if v['unit'] == 'GeV' else 1.0
    return v['value'] * f, 0.5 * (v['error_positive'] + v['error_negative']) * f, j['description'] + ' [' + v['type'] + ', ' + v['unit'] + ']'
FAM = {'lepton': ['S003M', 'S004M', 'S035M'], 'up': ['Q002M', 'Q004M', 'Q007TP'], 'down': ['Q001M', 'Q003M', 'Q005M']}
M = {}; E = {}
say("== 1. data (guide side; PDG service values cached by run 1884; MeV; quark masses: MS-bar 2 GeV for u,d,s; m_c(m_c), m_b(m_b); t direct: scheme-dependent)")
for k, ns in FAM.items():
    vals = [get(n) for n in ns]; M[k] = np.array([v[0] for v in vals]); E[k] = np.array([v[1] for v in vals])
    for n, v in zip(ns, vals): say(f"  {k:6s} {v[2]:48s} {v[0]:.10g} +- {v[1]:.3g} MeV")
    L1 = math.log(M[k][1] / M[k][0]); L2 = math.log(M[k][2] / M[k][1])
    say(f"    m2/m1 = {M[k][1]/M[k][0]:.5g}, m3/m2 = {M[k][2]/M[k][1]:.5g}; ln: {L1:.4f}, {L2:.4f}")
say("  neutrino mass-squared differences: NOT on file as a cached value; not used.")

# ---------- 2. equal steps
say("\n== 2. equal steps: m = exp(c R + h0) with R spaced by one gives ln(m2/m1) = ln(m3/m2). Ratio rho = ln(m2/m1)/ln(m3/m2) (1 = equal). GUIDE")
def logratio_mc(fam, n=200000):
    m = M[fam][None, :] + E[fam][None, :] * rng.standard_normal((n, 3))
    m = np.abs(m); L1 = np.log(m[:, 1] / m[:, 0]); L2 = np.log(m[:, 2] / m[:, 1]); return L1 / L2
RHO = {}
for k in FAM:
    r0 = math.log(M[k][1] / M[k][0]) / math.log(M[k][2] / M[k][1]); s = logratio_mc(k)
    RHO[k] = (r0, float(np.std(s)))
    say(f"  {k:6s} rho = {r0:.4f} +- {np.std(s):.4f}   (equal steps need 1: off by factor {r0:.3f})")
RES['rho'] = {k: v for k, v in RHO.items()}

# ---------- 3. which three of four; null
say("\n== 3. steps (1,1), (1,2) or (2,1): rho near 1, 2 or 1/2? distance d = min_t |ln(rho/t)|, t in {1/2,1,2}")
def dist(r): return min(abs(math.log(r / t)) for t in (0.5, 1, 2))
for k in FAM:
    r0, sd = RHO[k]; nearest = min((0.5, 1, 2), key=lambda t: abs(math.log(r0 / t)))
    say(f"  {k:6s} rho = {r0:.4f}; nearest {nearest}; d = {dist(r0):.4f} (relative {abs(r0/nearest-1)*100:.1f} per cent; 1 sigma of rho = {sd:.4f})")
N = 400000
def null_A():  # three points uniform in ln m over span 8, gaps
    x = np.sort(rng.uniform(0, 8, (N, 3)), axis=1); return (x[:, 1] - x[:, 0]) / (x[:, 2] - x[:, 1])
def null_B():  # gaps independent uniform in [1.5, 6.5]
    return rng.uniform(1.5, 6.5, N) / rng.uniform(1.5, 6.5, N)
def null_C():  # gaps independent log-uniform in [1, 8]
    return np.exp(rng.uniform(0, math.log(8), N)) / np.exp(rng.uniform(0, math.log(8), N))
def dist_arr(r): return np.min(np.abs(np.log(r[:, None] / np.array([0.5, 1, 2])[None, :])), axis=1)
NUL = {}
for nm, f in (('A: 3 points uniform in ln m', null_A), ('B: gaps uniform [1.5,6.5]', null_B), ('C: gaps log-uniform [1,8]', null_C)):
    d = dist_arr(f()); NUL[nm] = {k: float(np.mean(d <= dist(RHO[k][0]))) for k in FAM}
    say(f"  null {nm}: P(d <= observed) = " + ", ".join(f"{k} {NUL[nm][k]:.3f}" for k in FAM) + "  (leptons: chance of this closeness to one of 3 targets)")
RES['null3'] = NUL

# ---------- table of R (run 1911, old labels)
R = {'d': [-2.5, -1.5, -0.5, 0.5], 'u': [-2.5, -1.5, -0.5, 0.5], 'dc': [-1, 0, 1, 2], 'uc': [0, 1, 2, 3],
     'e': [1.5, 2.5, 3.5, 4.5], 'nu': [1.5, 2.5, 3.5, 4.5], 'ec': [-5, -4, -3, -2], 'nuc': [-4, -3, -2, -1]}
# reading of which R a mass sees: L (the doublet's), c (the conjugate singlet's), S (sum of the two: a mass term couples both chiralities)
READ = {'L': {'lepton': R['e'], 'up': R['u'], 'down': R['d']},
        'c': {'lepton': R['ec'], 'up': R['uc'], 'down': R['dc']},
        'S': {'lepton': [a + b for a, b in zip(R['e'], R['ec'])], 'up': [a + b for a, b in zip(R['u'], R['uc'])], 'down': [a + b for a, b in zip(R['d'], R['dc'])]}}
say("\n== table (machine side, whole counts; run 1911): " + json.dumps(R))
say("  reading L: doublet's R; c: conjugate's R; S: sum of the two (mass term couples both).  S offsets: " + json.dumps({k: READ['S'][k][0] for k in FAM}))

# ---------- 4. maps
def gd(h): return np.arcsin(np.tanh(h))
MAPS = {'exp': np.exp, 'sinh': np.sinh, 'cosh': np.cosh, 'tanh': np.tanh, 'sech': lambda h: 1 / np.cosh(h),
        'lambda=atan(e^h)': lambda h: np.arctan(np.exp(h)), 'theta=gd(h)': gd}
CG = np.linspace(-6, 6, 4801)      # c grid
HG = np.linspace(-3, 3, 61)        # h0 grid (h0 variants only)
def fit(fams, readings, k_omit, orient, g, pw, free_h0, Ashared):
    """returns best (rms, c, h0) of ln m residual; masses m = A g(h)^pw, h = c R + h0; A per family (or one shared); orient +1/-1: gens map to copies ascending/descending."""
    best = (9e9, None, None)
    h0s = HG if free_h0 else [0.0]
    cs = CG[:, None]
    for h0 in h0s:
        tot = 0; resid = []
        lnA = []; lnm_all = []; lng_all = []
        for f in fams:
            Rr = np.array([x for i, x in enumerate(readings[f]) if i != k_omit])
            if orient < 0: Rr = Rr[::-1]
            h = cs * Rr[None, :] + h0
            with np.errstate(all='ignore'):
                gv = np.abs(g(h)) ** pw
            lng = np.log(np.where(gv > 1e-300, gv, np.nan))
            lng_all.append(lng); lnm_all.append(np.log(M[f])[None, :])
        if Ashared:
            r = np.concatenate([a - b for a, b in zip(lnm_all, lng_all)], axis=1)  # ln A estimates
            a = r.mean(axis=1, keepdims=True); res = r - a
        else:
            res = np.concatenate([(a - b) - (a - b).mean(axis=1, keepdims=True) for a, b in zip(lnm_all, lng_all)], axis=1)
        rms = np.sqrt((res ** 2).mean(axis=1)); rms = np.where(np.isnan(rms), 9e9, rms)
        i = int(np.argmin(rms))
        if rms[i] < best[0]: best = (float(rms[i]), float(CG[i]), float(h0))
    return best
say("\n== 4. one hinge map per run: m = A g(h)^p, h = c R + h0. Residual = RMS of ln m (0.1 = 10 per cent). Free constants listed. GUIDE only")
say("   exp with h0 = 0 (A, c): 2 constants for 3 leptons (1 degree of freedom); h0 variants add one constant (and are degenerate with A for exp).")
LEP = {}
for rd in ('L', 'c', 'S'):
    for nm, g in MAPS.items():
        for pw in (1, 2):
            for h0f in (False, True):
                if nm == 'exp' and h0f: continue
                best = None
                for k in range(4):
                    for o in (1, -1):
                        b = fit(['lepton'], READ[rd], k, o, g, pw, h0f, False)
                        if best is None or b[0] < best[0]: best = b + (k, o)
                LEP[(rd, nm, pw, h0f)] = best
rows = sorted(LEP.items(), key=lambda kv: kv[1][0])
say("   leptons alone, best 14 of %d fits (reading, map, p, h0 free; rms ln m; c; h0; omitted copy; orientation):" % len(rows))
for kk, v in rows[:14]:
    say(f"     {kk[0]} {kk[1]:17s} p={kk[2]} h0free={int(kk[3])}  rms {v[0]:.4f}  c {v[1]:.3f}  h0 {v[2]:.2f}  omit {v[3]} orient {v[4]}   constants {3 if kk[3] else 2} vs 3 data")
RES['lep_best'] = [[list(map(str, kk)), v[0], v[1], v[2], v[3], v[4]] for kk, v in rows[:14]]
# exp map with whole steps explicitly (reading L: steps are the R differences)
say("   exp map, reading L, leptons, the three gap patterns (steps 1,1 / 1,2 / 2,1), c fitted on ln m, per-pattern rms:")
Lm = np.log(M['lepton'])
for name, st in (('1,1', (1, 1)), ('1,2', (1, 2)), ('2,1', (2, 1))):
    x = np.array([0, st[0], st[0] + st[1]], float); A = np.vstack([x, np.ones(3)]).T
    sol, rs, *_ = np.linalg.lstsq(A, Lm, rcond=None); res = Lm - A @ sol
    say(f"     steps {name}: c = {sol[0]:.4f} per step, rms {np.sqrt((res**2).mean()):.4f}; implied m2/m1 {math.exp(sol[0]*st[0]):.1f} (meas {M['lepton'][1]/M['lepton'][0]:.1f}), m3/m2 {math.exp(sol[0]*st[1]):.2f} (meas {M['lepton'][2]/M['lepton'][1]:.2f})")
    RES['steps_' + name] = [float(sol[0]), float(np.sqrt((res ** 2).mean()))]
for fam in ('up', 'down'):
    Lm2 = np.log(M[fam])
    for name, st in (('1,1', (1, 1)), ('1,2', (1, 2)), ('2,1', (2, 1))):
        x = np.array([0, st[0], st[0] + st[1]], float); A = np.vstack([x, np.ones(3)]).T
        sol, *_ = np.linalg.lstsq(A, Lm2, rcond=None); res = Lm2 - A @ sol
        say(f"     {fam} steps {name}: c = {sol[0]:.4f}, rms {np.sqrt((res**2).mean()):.4f}")
        RES[f'steps_{fam}_{name}'] = [float(sol[0]), float(np.sqrt((res ** 2).mean()))]
say("   all three families, SAME c, a scale per family (shared omitted copy), best per reading and map:")
ALL = {}
for rd in ('L', 'c', 'S'):
    for nm, g in MAPS.items():
        for pw in (1, 2):
            best = None
            for k in range(4):
                for o in (1, -1):
                    b = fit(['lepton', 'up', 'down'], READ[rd], k, o, g, pw, False, False)
                    if best is None or b[0] < best[0]: best = b + (k, o)
            ALL[(rd, nm, pw)] = best
rows = sorted(ALL.items(), key=lambda kv: kv[1][0])
for kk, v in rows[:8]:
    say(f"     {kk[0]} {kk[1]:17s} p={kk[2]}  rms {v[0]:.4f}  c {v[1]:.3f}  omit {v[2+1]} orient {v[4]}   constants: c + 3 scales = 4 vs 9 data")
RES['all_samec'] = [[list(map(str, kk)), v[0], v[1], v[3], v[4]] for kk, v in rows[:8]]
say("   all three families, ONE c and ONE scale A (the offsets alone separate the kinds), 2 constants vs 9 data:")
ONE = {}
for rd in ('L', 'c', 'S'):
    for nm, g in MAPS.items():
        for pw in (1, 2):
            best = None
            for k in range(4):
                for o in (1, -1):
                    b = fit(['lepton', 'up', 'down'], READ[rd], k, o, g, pw, False, True)
                    if best is None or b[0] < best[0]: best = b + (k, o)
            ONE[(rd, nm, pw)] = best
rows = sorted(ONE.items(), key=lambda kv: kv[1][0])
for kk, v in rows[:8]:
    say(f"     {kk[0]} {kk[1]:17s} p={kk[2]}  rms {v[0]:.4f} (factor {math.exp(v[0]):.2f}) c {v[1]:.3f} omit {v[3]} orient {v[4]}")
RES['all_onec'] = [[list(map(str, kk)), v[0], v[1], v[3], v[4]] for kk, v in rows[:8]]

# ---- Koide as a hinge map in thirds of a turn
say("\n== 4b. Koide's form as angles: sqrt m_k = A(1 + sqrt2 cos(delta + 2 pi R_k/3)), delta = 0 (the table's offsets alone), three of four copies")
def koide(delta, n=3):
    k = np.arange(3); return 1 + math.sqrt(2) * np.cos(delta + 2 * math.pi * k / 3)
KO = {}
for rd in ('L', 'c', 'S'):
    for fam in FAM:
        for om in (0, 3, 1):
            Rr = [x for i, x in enumerate(READ[rd][fam]) if i != om]
            ang = [2 * math.pi * x / 3 for x in Rr]
            s = np.array([1 + math.sqrt(2) * math.cos(a) for a in ang]); m = np.sort(s ** 2)
            KO[(rd, fam, om)] = m.tolist()
            if rd == 'L' and fam == 'lepton' or rd == 'S' and fam == 'lepton': say(f"   reading {rd} {fam} omit copy {om}: R = {Rr}, angles/pi = {[round(a/math.pi,4) for a in ang]}, (1+sqrt2 cos)^2 sorted = {[round(float(x),5) for x in m]}")
say("   Every R is a multiple of 1/2, so 2 pi R/3 is a multiple of pi/3: two of the three values coincide or one vanishes (degenerate masses) for EVERY kind and reading. Offsets give delta in (pi/3)Z.")
dmin = min(abs(math.fmod(2 * math.pi * x / 3, math.pi / 3)) for rd in READ for f in FAM for x in READ[rd][f])
say(f"   largest distance of any table angle from a multiple of pi/3: {dmin:.1e}. So the observed 2/9 = 0.2222 rad (= 12.73 deg) is an extra phase delta0 NOT supplied by R: needs (2/9)/(pi/3) = {(2/9)/(math.pi/3):.4f} of a sixth-turn.")
# fit delta with r=sqrt2 to each family's m2/m1, predict m3/m2 (guide)
from math import sqrt
def kfit(fam):
    out = []
    dd = np.linspace(0, math.pi / 3, 600001)
    for mode in range(2):
        s = np.stack([1 + sqrt(2) * np.cos(dd + 2 * math.pi * j / 3) for j in range(3)], axis=1)
        s = np.abs(s) ** 2; ss = np.sort(s, axis=1)
        with np.errstate(all='ignore'):
            r1 = ss[:, 1] / ss[:, 0]; r2 = ss[:, 2] / ss[:, 1]
        t1 = M[fam][1] / M[fam][0]
        i = int(np.nanargmin(np.abs(np.log(r1 / t1))))
        return float(dd[i]), float(r2[i]), float(r1[i])
    return None
for fam in FAM:
    d, p2, p1 = kfit(fam)
    say(f"   {fam:6s}: with r = sqrt2, delta0 fitted to m2/m1 in [0, pi/3]: {d:.5f} rad (2/9 = 0.22222); predicts m3/m2 = {p2:.4g} vs measured {M[fam][2]/M[fam][1]:.4g}  (guide; one constant for one ratio, one ratio left)")
    RES['koide3_' + fam] = [d, p2, M[fam][2] / M[fam][1]]

# ---------- 5. four equally spaced angles (quarter turn)
say("\n== 5. quarter-turn form: s_k = sqrt m = A(1 + r cos(delta + pi k/2)), the three leptons at positions 0,1,2 (any other omitted copy is the same up to delta -> delta + k pi/2), 4th at k = 3")
def quarter(s):
    x = np.array([0, 1, 2]) * math.pi / 2
    Mx = np.stack([np.ones(3), np.cos(x), -np.sin(x)], axis=1)
    A, B, C = np.linalg.solve(Mx, s)
    r = math.hypot(B, C) / A; d = math.atan2(C, B)
    s4 = A + B * math.cos(3 * math.pi / 2) - C * math.sin(3 * math.pi / 2)
    return A, r, d % (2 * math.pi), s4
SPEC_R = {'1': 1, 'sqrt2': sqrt(2), '2': 2, 'sqrt3': sqrt(3), '1/sqrt2': 1 / sqrt(2), '3/2': 1.5}
def specials(r, d):
    nr = min(SPEC_R.items(), key=lambda kv: abs(abs(r) - kv[1])); 
    cand = {f"{p}pi/{q}": p * math.pi / q for q in (2, 3, 4, 6, 8, 12) for p in range(0, 2 * q)}
    cand['2/9'] = 2 / 9
    nd = min(cand.items(), key=lambda kv: min(abs(((d - kv[1]) + math.pi) % (2 * math.pi) - math.pi), 1e9))
    return nr, nd, abs(abs(r) - nr[1]) / nr[1], abs(((d - nd[1]) + math.pi) % (2 * math.pi) - math.pi)
SQ = []
ml = M['lepton']; sl = np.sqrt(ml)
for perm in itertools.permutations(range(3)):
    for sg in ((1, 1, 1), (1, 1, -1), (1, -1, 1), (-1, 1, 1)):
        s = np.array([sl[perm[i]] * sg[i] for i in range(3)])
        A, r, d, s4 = quarter(s)
        SQ.append((perm, sg, r, d, A, s4 ** 2, s4))
say("   perm = which lepton sits at position 0,1,2 (0 = e, 1 = mu, 2 = tau); signs of sqrt m; r; delta; fourth mass (MeV; A positive or not):")
for perm, sg, r, d, A, m4, s4 in SQ:
    nr, nd, er, ed = specials(r, d)
    say(f"     {perm} {sg}: r = {abs(r):.4f} (nearest {nr[0]}, {er*100:.1f}%), delta = {d:.4f} (nearest {nd[0]}, off {ed:.3f}), m4 = {m4/1000:.4g} GeV")
RES['quarter'] = [[list(p), list(sg), abs(r), d, m4] for p, sg, r, d, A, m4, s4 in SQ]
close = [(p, sg, abs(r), d, m4) for p, sg, r, d, A, m4, s4 in SQ if abs(abs(r) - sqrt(2)) / sqrt(2) < 0.03 or abs(abs(r) - 1) < 0.03 or abs(abs(r) - 2) / 2 < 0.03]
say(f"   solutions with r within 3% of 1, sqrt2 or 2: {len(close)} of {len(SQ)}")
# null: random hierarchical lepton-like triples; fraction of triples with any solution having r within 1 per cent of 1, sqrt2 or 2 AND delta within 0.02 of a multiple of pi/8
def null5(n=20000):
    hits = 0; hitsr = 0
    for _ in range(n):
        lm = np.sort(rng.uniform(0, 8.5, 3)) ; sl_ = np.exp(lm / 2)
        okr = okd = False
        for perm in itertools.permutations(range(3)):
            for sg in ((1, 1, 1), (1, 1, -1), (1, -1, 1), (-1, 1, 1)):
                s = np.array([sl_[perm[i]] * sg[i] for i in range(3)])
                try: A, r, d, s4 = quarter(s)
                except Exception: continue
                rr = abs(r); gr = any(abs(rr - t) / t < 0.01 for t in (1, sqrt(2), 2))
                gd_ = abs(((d / (math.pi / 8)) + 0.5) % 1 - 0.5) * (math.pi / 8) < 0.02
                okr |= gr
                if gr and gd_: okd = True
        hits += okd; hitsr += okr
    return hitsr / n, hits / n
nr_, nrd = null5(6000)
say(f"   null (6000 random triples, ln m uniform over span 8.5): chance that some solution has r within 1% of {{1, sqrt2, 2}}: {nr_:.3f}; r AND delta within 0.02 of a multiple of pi/8: {nrd:.4f}")
RES['null5'] = [nr_, nrd]
say("   bound for a fourth charged lepton: about 100 GeV (LEP direct searches), FROM MEMORY, not fetched.")

# ---------- 6. offsets between kinds, exp map
say("\n== 6. offsets between kinds: exp map, c from the leptons' best exp fit under each reading, ratios between kinds at equal generation (same copies), A common. GUIDE")
for rd in ('L', 'c', 'S'):
    b = LEP[(rd, 'exp', 1, False)]; c = b[1]; k = b[3]; o = b[4]
    def Rk(f):
        Rr = [x for i, x in enumerate(READ[rd][f]) if i != k]
        return np.array(Rr[::-1] if o < 0 else Rr)
    dl = Rk('lepton')
    say(f"   reading {rd}: c = {c:.3f}, omit {k}, orient {o}")
    for f, nm in (('down', 'm_lepton/m_down (tau/b, mu/s, e/d)'), ('up', 'm_lepton/m_up (tau/t, mu/c, e/u)')):
        pred = np.exp(c * (dl - Rk(f))); meas = M['lepton'] / M[f]
        say(f"     {nm}: predicted " + ", ".join(f"{x:.3g}" for x in pred[::-1]) + " ; measured " + ", ".join(f"{x:.3g}" for x in meas[::-1]))
    pu = np.exp(c * (Rk('up') - Rk('down'))); mu_ = M['up'] / M['down']
    say("     m_up/m_down (t/b, c/s, u/d): predicted " + ", ".join(f"{x:.3g}" for x in pu[::-1]) + " ; measured " + ", ".join(f"{x:.3g}" for x in mu_[::-1]))
    RES['six_' + rd] = {'c': c}

open(os.path.join(D, 'out.txt'), 'w').write("\n".join(OUT) + "\n")
def clean(o):
    if isinstance(o, dict): return {str(k): clean(v) for k, v in o.items()}
    if isinstance(o, (list, tuple)): return [clean(v) for v in o]
    if isinstance(o, (np.floating,)): return float(o)
    if isinstance(o, (np.integer,)): return int(o)
    return o
json.dump(clean(RES), open(os.path.join(D, 'results.json'), 'w'), indent=1)
