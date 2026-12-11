#!/usr/bin/env python3
"""Run 1926: sqrt(m_k) = A (1 + r cos(delta + 2 pi k/3)) for leptons, up, down quarks, neutrinos.
Every comparison with measured values is a GUIDE. Masses from the PDG service (cached in pdg/ by a plain GET).
Writes only inside sims/run1926."""
import sys, os, json, math
sys.dont_write_bytecode = True
import numpy as np
from scipy.integrate import solve_ivp
D = os.path.dirname(os.path.abspath(__file__))
OUT = []; RES = {}
def say(*a):
    s = " ".join(str(x) for x in a); print(s, flush=True); OUT.append(s)
rng = np.random.default_rng(1926)
NMC = 100000

def pv(node, pid, nth=0):
    j = json.load(open(os.path.join(D, 'pdg', node + '.json')))
    for p in j['summaries']['properties']:
        if p['pdgid'] == pid:
            v = p['pdg_values'][nth]
            f = 1000.0 if v.get('unit') == 'GeV' else 1.0
            return v['value'] * f, 0.5 * (v['error_positive'] + v['error_negative']) * f
    raise KeyError(pid)
MQ = {'e': pv('S003', 'S003M'), 'mu': pv('S004', 'S004M'), 'tau': pv('S035', 'S035M'),
      'u': pv('Q002', 'Q002M'), 'd': pv('Q001', 'Q001M'), 's': pv('Q003', 'Q003M'),
      'c': pv('Q004', 'Q004M'), 'b': pv('Q005', 'Q005M'),
      't_direct': pv('Q007', 'Q007TP'), 't_xsec': pv('Q007', 'Q007TP2')}
SCHEME = {'e': 'pole', 'mu': 'pole', 'tau': 'pole', 'u': 'MS-bar 2 GeV', 'd': 'MS-bar 2 GeV', 's': 'MS-bar 2 GeV',
          'c': 'MS-bar m_c(m_c)', 'b': 'MS-bar m_b(m_b)', 't_direct': 'direct measurements (pole-like), PDG Q007TP',
          't_xsec': 'from cross-section (PDG Q007TP2; read as MS-bar-like m_t(m_t), asymmetric error symmetrised)'}
say("== 1. masses (MeV) from the PDG service (plain GET, cached in pdg/), GUIDE")
for k, (v, e) in MQ.items(): say(f"  {k:9s} {v:.10g} +- {e:.3g}   [{SCHEME[k]}]")

# ---------- running (QCD only), stated exactly
# a = alpha_s/pi, d a/d ln mu^2 = -a^2 (b0 + b1 a); d m/d ln mu^2 = -m a (g0 + g1 a)
# b0 = (11 - 2nf/3)/4, b1 = (102 - 38nf/3)/16, g0 = 1, g1 = (202/3 - 20nf/9)/16. thresholds at mu = m_c(m_c) 1.27, m_b(m_b) 4.18 GeV (continuous alpha_s, no matching terms).
# alpha_s(M_Z) = 0.1180 +- 0.0009 (put in as a stated input, from memory of the PDG average; not fetched).
MZ = 91.1876; MC_T, MB_T = 1.27, 4.18
def nf_at(mu): return 3 if mu < MC_T else (4 if mu < MB_T else 5)
def run(m0, mu0, mu1, aMZ, loops):
    """run mass m0 (GeV) from mu0 to mu1 with alpha_s(MZ)=aMZ; piecewise in nf (nf from the segment midpoint)."""
    def seg(a, m, x, y, nf):
        b0 = (11 - 2 * nf / 3) / 4; b1 = (102 - 38 * nf / 3) / 16 if loops == 2 else 0
        g0 = 1.0; g1 = (202 / 3 - 20 * nf / 9) / 16 if loops == 2 else 0
        f = lambda t, yv: [-yv[0] ** 2 * (b0 + b1 * yv[0]), -yv[1] * yv[0] * (g0 + g1 * yv[0])]
        s_ = solve_ivp(f, [2 * math.log(x), 2 * math.log(y)], [a, m], rtol=1e-10, atol=1e-13); return s_.y[0, -1], s_.y[1, -1]
    def path(x, y):
        ed = [MC_T, MB_T]
        mids = [e for e in ed if min(x, y) < e < max(x, y)]
        mids = sorted(mids) if y > x else sorted(mids, reverse=True)
        return [x] + mids + [y]
    a = aMZ / math.pi; m = m0
    p = path(MZ, mu0)
    for x, y in zip(p[:-1], p[1:]): a, _ = seg(a, 1.0, x, y, nf_at(math.sqrt(x * y)))
    p = path(mu0, mu1)
    for x, y in zip(p[:-1], p[1:]): a, m = seg(a, m, x, y, nf_at(math.sqrt(x * y)))
    return m
# test: m_b(m_b)=4.18 -> M_Z, expect ~2.9 GeV; m_c(m_c)=1.27 -> M_Z ~ 0.62 GeV
say("\n== 2. running (QCD only; stated above): sanity factors m(M_Z)/m(mu0)")
for loops in (1, 2):
    say(f"  {loops}-loop, alpha_s(MZ)=0.118: m_b(m_b)->MZ {run(4.186,4.186,MZ,0.118,loops)/4.186:.4f}, m_c(m_c)->MZ {run(1.2729,1.2729,MZ,0.118,loops)/1.2729:.4f}, "
        f"m(2GeV)->MZ {run(1.0,2.0,MZ,0.118,loops):.4f}, m_t(162.5)->MZ {run(162.5,162.5,MZ,0.118,loops)/162.5:.4f}")

# ---------- exact inversion
W = np.exp(-2j * np.pi * np.arange(3) / 3)
def invert(m3, signs=(1, 1, 1)):
    """m3 = three masses ordered (k=0 heaviest, k=1 lightest, k=2 middle) as in the lepton convention.
    returns r^2, delta (rad, (-pi, pi]) with sqrt(m_k) = A(1 + r cos(delta + 2 pi k/3)); signed square roots."""
    s = np.sqrt(np.asarray(m3, float)) * np.asarray(signs, float)
    A = s.sum() / 3; z = (s * W).sum()          # (3/2) A r e^{i delta}
    r = (2 / 3) * abs(z) / abs(A); d = np.angle(z * np.sign(A))
    return r ** 2, d
def sortk(m):                                    # heaviest, lightest, middle
    o = np.sort(np.asarray(m, float)); return np.array([o[2], o[0], o[1]])
def Qk(m): m = np.asarray(m, float); return m.sum() / np.sqrt(m).sum() ** 2

def mc_invert(mean, err, n=NMC, signs=(1, 1, 1), extra=None):
    x = mean[None, :] + err[None, :] * rng.standard_normal((n, 3))
    if extra is not None: x = extra(x)
    x = np.abs(x); o = np.sort(x, axis=1); m3 = np.stack([o[:, 2], o[:, 0], o[:, 1]], 1)
    s = np.sqrt(m3) * np.array(signs)[None, :]; A = s.sum(1) / 3; z = (s * W[None, :]).sum(1)
    r2 = ((2 / 3) * np.abs(z) / np.abs(A)) ** 2; d = np.angle(z * np.sign(A)); Q = m3.sum(1) / np.sqrt(m3).sum(1) ** 2
    return r2, d, Q, m3

# ---------- data sets: variants
def build(variant):
    """return dict kind -> (means, errs) in MeV, in the stated scheme/scale convention of the variant."""
    mq = {k: np.array(v) for k, v in MQ.items()}
    out = {'lepton': (np.array([MQ['e'][0], MQ['mu'][0], MQ['tau'][0]]), np.array([MQ['e'][1], MQ['mu'][1], MQ['tau'][1]]))}
    if variant == 'A_asquoted_pole_top':
        out['down'] = (np.array([MQ['d'][0], MQ['s'][0], MQ['b'][0]]), np.array([MQ['d'][1], MQ['s'][1], MQ['b'][1]]))
        out['up'] = (np.array([MQ['u'][0], MQ['c'][0], MQ['t_direct'][0]]), np.array([MQ['u'][1], MQ['c'][1], MQ['t_direct'][1]]))
    elif variant == 'A2_asquoted_msbar_top':
        out['down'] = (np.array([MQ['d'][0], MQ['s'][0], MQ['b'][0]]), np.array([MQ['d'][1], MQ['s'][1], MQ['b'][1]]))
        out['up'] = (np.array([MQ['u'][0], MQ['c'][0], MQ['t_xsec'][0]]), np.array([MQ['u'][1], MQ['c'][1], MQ['t_xsec'][1]]))
    else:
        loops = 1 if variant.startswith('MZ1') else 2
        top = 't_xsec' if 'msbar' in variant else 't_direct'
        def f(k, mu0):
            # factor to run to M_Z; value at central alpha_s; relative errors kept (alpha_s variation added separately in mc)
            return run(1.0, mu0, MZ, 0.118, loops) if mu0 != 'x' else 1
        fd = run(1.0, 2.0, MZ, 0.118, loops)
        fs = fd
        fc = run(1.0, 1.2729, MZ, 0.118, loops) if False else run(1.2729, 1.2729, MZ, 0.118, loops) / 1.2729
        fb = run(4.186, 4.186, MZ, 0.118, loops) / 4.186
        ft = run(162.5, 162.5, MZ, 0.118, loops) / 162.5 if 'msbar' in variant else 1.0
        fu = fd
        fac_d = np.array([fd, fs, fb]); fac_u = np.array([fu, fc, ft])
        out['down'] = (np.array([MQ['d'][0], MQ['s'][0], MQ['b'][0]]) * fac_d, np.array([MQ['d'][1], MQ['s'][1], MQ['b'][1]]) * fac_d)
        tv = MQ[top]
        out['up'] = (np.array([MQ['u'][0], MQ['c'][0], tv[0]]) * fac_u, np.array([MQ['u'][1], MQ['c'][1], tv[1]]) * fac_u)
        out['_fac'] = (fac_d, fac_u)
    return out
VARIANTS = ['A_asquoted_pole_top', 'A2_asquoted_msbar_top', 'MZ1_pole_top', 'MZ1_msbar_top', 'MZ2_pole_top', 'MZ2_msbar_top']
VDESC = {'A_asquoted_pole_top': 'as quoted (mixed scales), top direct/pole', 'A2_asquoted_msbar_top': 'as quoted, top 162.5 (PDG cross-section value)',
         'MZ1_pole_top': 'all run to M_Z, 1-loop, top 172.6 left as is', 'MZ1_msbar_top': 'all run to M_Z, 1-loop, top 162.5 run from m_t',
         'MZ2_pole_top': 'all run to M_Z, 2-loop, top 172.6 left as is', 'MZ2_msbar_top': 'all run to M_Z, 2-loop, top 162.5 run from m_t'}
say("\n== 3. exact inversion: (r^2, delta, Q) for each kind, with Monte Carlo errors over the quoted masses (100000 draws; all-positive square roots)")
def summarize(x): return float(np.mean(x)), float(np.std(x))
RES['inversion'] = {}
for v in VARIANTS:
    S = build(v); say(f"\n -- variant {v}: {VDESC[v]}")
    if '_fac' in S: say(f"    running factors m(MZ)/m(mu0): down-type (d,s,b) {np.round(S['_fac'][0],4)}, up-type (u,c,t) {np.round(S['_fac'][1],4)}")
    RES['inversion'][v] = {}
    for kind in ('lepton', 'down', 'up'):
        mean, err = S[kind]
        r2c, dc = invert(sortk(mean)); Qc = Qk(mean)
        # alpha_s variation: the running factors move with alpha_s; add as a 0.9 per cent common relative error on quark masses for MZ variants? use actual recompute at +-1 sigma
        r2, d, Q, m3 = mc_invert(mean, err)
        a = summarize(r2); b = summarize(d); q = summarize(Q)
        say(f"    {kind:6s} masses (MeV) {np.round(mean,5)}  Q = {Qc:.6f} +- {q[1]:.2g};  r^2 = {r2c:.5f} +- {a[1]:.2g};  delta = {dc:.6f} +- {b[1]:.2g}")
        RES['inversion'][v][kind] = dict(Q=Qc, Qerr=q[1], r2=r2c, r2err=a[1], delta=dc, deltaerr=b[1])
# alpha_s sensitivity of the MZ variants (shift alpha_s by +-0.0009)
say("\n -- alpha_s(MZ) sensitivity of the M_Z variants (2-loop, top run): r^2 and delta of down and up at alpha_s = 0.1171, 0.1180, 0.1189")
for aMZ in (0.1171, 0.1180, 0.1189):
    fd = run(1.0, 2.0, MZ, aMZ, 2); fc = run(1.2729, 1.2729, MZ, aMZ, 2) / 1.2729; fb = run(4.186, 4.186, MZ, aMZ, 2) / 4.186; ft = run(162.5, 162.5, MZ, aMZ, 2) / 162.5
    dn = np.array([MQ['d'][0], MQ['s'][0], MQ['b'][0]]) * np.array([fd, fd, fb]); up = np.array([MQ['u'][0], MQ['c'][0], MQ['t_xsec'][0]]) * np.array([fd, fc, ft])
    rd, dd = invert(sortk(dn)); ru, du = invert(sortk(up))
    say(f"    alpha_s = {aMZ}: down r^2 = {rd:.4f} delta = {dd:.4f} ; up r^2 = {ru:.4f} delta = {du:.4f}")

# ---------- all sign patterns (central, variant A and MZ2_msbar)
say("\n== 4. other sign patterns of the square roots (central values; a sqrt(m) may be negative in the form): r^2, delta")
import itertools
for v in ('A_asquoted_pole_top', 'MZ2_msbar_top'):
    S = build(v)
    for kind in ('lepton', 'down', 'up'):
        row = []
        for sg in [(1, 1, 1), (-1, 1, 1), (1, -1, 1), (1, 1, -1)]:
            r2, d = invert(sortk(S[kind][0]), sg); row.append(f"{sg}: r2={r2:.3f}, d={d:.4f}")
        say(f"  {v:22s} {kind:6s} " + " | ".join(row))

# ---------- candidates
DEL = {'2/9': 2 / 9, '2/27': 2 / 27, '4/27': 4 / 27, '2/81': 2 / 81, '8/81': 8 / 81, '56/225': 56 / 225, '6/25': 6 / 25, '1/4': 1 / 4, '4/25': 4 / 25}
R2 = {'2': 2.0, '6': 6.0, '2/3': 2 / 3, '4/3': 4 / 3, '2/9': 2 / 9, '8/9': 8 / 9}
def masses_form(r2, d):
    r = math.sqrt(r2); s = 1 + r * np.cos(d + 2 * np.pi * np.arange(3) / 3); return s ** 2
def lnratios(m): o = np.sort(np.asarray(m, float)); return np.array([math.log(o[1] / o[0]), math.log(o[2] / o[1])])
say("\n== 5. pre-named candidates (r^2, delta): predicted ln(m2/m1), ln(m3/m2) against data; chi = sqrt(sum over the two ratios of ((pred-data)/sigma)^2) with sigma from the MC covariance of the log ratios.")
say("   (54 pairs per kind: expect a 2-sigma chi (2 dof: chi < 2.45 = 95%) in about 3 of them by chance only if the data are generic; the log ratios differ by 10 in size so chance hits are rare for hierarchical data.)")
RES['cand'] = {}
for v in ('A_asquoted_pole_top', 'MZ2_msbar_top'):
    S = build(v); RES['cand'][v] = {}
    for kind in ('lepton', 'down', 'up'):
        mean, err = S[kind]
        x = mean[None, :] + err[None, :] * rng.standard_normal((NMC, 3)); x = np.abs(x); x.sort(axis=1)
        L = np.stack([np.log(x[:, 1] / x[:, 0]), np.log(x[:, 2] / x[:, 1])], 1); mu = L.mean(0); C = np.cov(L.T); Ci = np.linalg.inv(C)
        L0 = lnratios(mean); rows = []
        for rn, r2 in R2.items():
            for dn, dl in DEL.items():
                p = lnratios(masses_form(r2, dl)); dv = p - L0; chi = math.sqrt(float(dv @ Ci @ dv))
                # also rotate: allow other assignment (cyclic shift/reflection of delta covers all permutations): scan the three equivalent deltas incl. sign
                best = chi
                for d2 in (dl, -dl, dl + 2 * np.pi / 3, -dl + 2 * np.pi / 3, dl + 4 * np.pi / 3, -dl + 4 * np.pi / 3):
                    pp = lnratios(masses_form(r2, d2)); dd2 = pp - L0; best = min(best, math.sqrt(float(dd2 @ Ci @ dd2)))
                rows.append((best, rn, dn))
        rows.sort(); RES['cand'][v][kind] = rows[:5]
        say(f"  {v:22s} {kind:6s} best 5 of 54 pairs (chi in sigma, r^2, delta): " + "; ".join(f"{c:.3g} ({a}, {b})" for c, a, b in rows[:5]))
        # the specific lepton claim and the per-kind candidate with r^2 = 2
        for dn in ('2/9', '2/27', '4/27', '2/81', '8/81'):
            r = [t for t in rows if t[1] == '2' and t[2] == dn][0]
            say(f"       r^2=2, delta={dn}: chi = {r[0]:.3g} sigma")

# ---------- r^2=2 forced, delta scanned
say("\n== 6. r = sqrt2 forced for every kind (after the fact): scan delta over [0, 2 pi); best delta and the miss of the two ratios (sigma). Local minima list.")
dg = np.linspace(0, 2 * np.pi, 200001)
sk = 1 + math.sqrt(2) * np.cos(dg[:, None] + 2 * np.pi * np.arange(3)[None, :] / 3); mm = np.sort(sk ** 2, axis=1)
with np.errstate(divide='ignore', invalid='ignore'):
    LL = np.stack([np.log(mm[:, 1] / mm[:, 0]), np.log(mm[:, 2] / mm[:, 1])], 1)
RES['r2fixed'] = {}
for v in ('A_asquoted_pole_top', 'MZ2_msbar_top'):
    S = build(v)
    for kind in ('lepton', 'down', 'up'):
        mean, err = S[kind]
        x = mean[None, :] + err[None, :] * rng.standard_normal((NMC, 3)); x = np.abs(x); x.sort(axis=1)
        Ls = np.stack([np.log(x[:, 1] / x[:, 0]), np.log(x[:, 2] / x[:, 1])], 1); Ci = np.linalg.inv(np.cov(Ls.T)); L0 = lnratios(mean)
        dv = LL - L0[None, :]; chi = np.sqrt(np.einsum('ni,ij,nj->n', np.nan_to_num(dv, nan=1e9, posinf=1e9), Ci, np.nan_to_num(dv, nan=1e9, posinf=1e9)))
        i = int(np.argmin(chi)); cmin = [(dg[j], chi[j]) for j in range(1, len(dg) - 1) if chi[j] < chi[j - 1] and chi[j] < chi[j + 1] and chi[j] < 1e4]
        from scipy.optimize import minimize_scalar
        def chif(dd):
            sv = 1 + math.sqrt(2) * np.cos(dd + 2 * np.pi * np.arange(3) / 3); dv_ = lnratios(sv ** 2) - L0; return math.sqrt(float(dv_ @ Ci @ dv_))
        cmin = [(minimize_scalar(chif, bounds=(a_ - 3e-5, a_ + 3e-5), method='bounded', options={'xatol': 1e-13}).x, 0) for a_, _ in cmin]
        cmin = [(a_, chif(a_)) for a_, _ in cmin]
        cmin.sort(key=lambda t: t[1])
        RES['r2fixed'][f'{v}/{kind}'] = [(float(a), float(b)) for a, b in cmin[:3]]
        say(f"  {v:22s} {kind:6s} best local minima (delta, chi in sigma): " + "; ".join(f"({a:.5f}, {b:.3g})" for a, b in cmin[:3]) + f"  (delta mod 2pi/3 = {cmin[0][0]%(2*np.pi/3):.5f})")

# ---------- neutrinos
say("\n== 7. neutrinos: normal ordering; r = sqrt2; m_k = A^2 s_k^2; the ratio R = dm21^2/dm32^2 is the one prediction; A^2 from dm32^2 (guide)")
d21, e21 = pv('S067', 'S067DM3'); d32, e32 = pv('S067', 'S067DM1', 1)   # eV^2 (PDG: normal-ordering entry of dm32^2)
Rm = d21 / d32; Re = Rm * math.sqrt((e21 / d21) ** 2 + (e32 / d32) ** 2)
say(f"  PDG (S067, NuFIT-like average, normal-ordering dm32^2 entry): dm21^2 = {d21:.4e} +- {e21:.2e} eV^2; dm32^2 = {d32:.5e} +- {e32:.2e} eV^2; R = {Rm:.5f} +- {Re:.5f}")
def nu_pred(r2, dl):
    s = 1 + math.sqrt(r2) * np.cos(dl + 2 * np.pi * np.arange(3) / 3); m = np.sort(s ** 2)   # relative masses
    sq = m ** 2; R = (sq[1] - sq[0]) / (sq[2] - sq[1]) if sq[2] != sq[1] else float('inf')
    return m, R
RES['nu'] = {}
for dn, dl in DEL.items():
    m, R = nu_pred(2.0, dl); A2 = math.sqrt(d32 / (m[2] ** 2 - m[1] ** 2)); mm_ = m * A2
    sig = (R - Rm) / Re
    RES['nu'][dn] = dict(R=R, sigma=sig, m=mm_.tolist(), sum=float(mm_.sum()))
    say(f"  delta = {dn:7s}: R_pred = {R:.5f} (measured {Rm:.5f}; {sig:+.3g} sigma); masses (eV) {mm_[0]:.4g}, {mm_[1]:.4g}, {mm_[2]:.4g}; sum = {mm_.sum():.4g} eV")
# after the fact: which delta (r = sqrt2) gives R = Rm
sols = []
for j in range(1, len(dg) - 1):
    m, R = nu_pred(2.0, dg[j]); m2, R2_ = nu_pred(2.0, dg[j + 1])
    if (R - Rm) * (R2_ - Rm) < 0 and np.isfinite(R) and np.isfinite(R2_): sols.append(dg[j])
say("  after the fact: delta (r = sqrt2) giving R = measured: " + ", ".join(f"{d:.5f}" for d in sols[:12]) + f"  ({len(sols)} crossings over [0, 2pi))")
for d in sols[:6]:
    m, R = nu_pred(2.0, d); A2 = math.sqrt(d32 / (m[2] ** 2 - m[1] ** 2)); mm_ = m * A2
    say(f"     delta = {d:.5f}: masses (eV) {mm_[0]:.4g}, {mm_[1]:.4g}, {mm_[2]:.4g}; sum = {mm_.sum():.4g} eV")
say("  guide: normal ordering needs sum >= 0.0587 eV (from the measured dm^2 alone); cosmological bound ~0.12 eV (Planck+BAO, from memory), tighter (~0.07) in some recent analyses (from memory).")
# lepton delta for the neutrino sector via the mass-ordering in the form: also exact (r, delta) from the two dm^2 with free lightest mass
say("  free lightest mass m1: for each m1 the three masses are fixed; (r^2, delta) from exact inversion (a line in the plane); where r^2 = 2:")
rows = []
for m1 in np.logspace(-4, -0.8, 4000):
    m = np.array([m1, math.sqrt(m1 ** 2 + d21), 0]); m[2] = math.sqrt(m[1] ** 2 + d32)
    r2, d = invert(sortk(m)); rows.append((m1, r2, d))
rows = np.array(rows)
for j in range(len(rows) - 1):
    if (rows[j, 1] - 2) * (rows[j + 1, 1] - 2) < 0:
        say(f"     r^2 = 2 at m1 = {rows[j,0]:.4g} eV: delta = {rows[j,2]:.4f} rad; sum = {rows[j,0]+math.sqrt(rows[j,0]**2+d21)+math.sqrt(rows[j,0]**2+d21+d32):.4g} eV")
for m1 in (0.0, 0.001, 0.01, 0.03):
    m = np.array([m1, math.sqrt(m1 ** 2 + d21), 0]); m[2] = math.sqrt(m[1] ** 2 + d32); r2, d = invert(sortk(m))
    say(f"     m1 = {m1:g} eV: masses {np.round(m,5)}, Q = {Qk(m):.4f}, r^2 = {r2:.3f}, delta = {d:.4f}")

# ---------- 5b: fitted values against the pre-named values, statistical (MC) and scheme spread
say("\n== 5b. exact-inversion values against the pre-named values (r^2 list, delta list): sigma from the MC errors alone; and the SPREAD over the six variants (the scheme/running systematic, which is far larger)")
for kind in ('down', 'up'):
    r2s = [RES['inversion'][v][kind]['r2'] for v in VARIANTS]; ds = [RES['inversion'][v][kind]['delta'] for v in VARIANTS]; qs = [RES['inversion'][v][kind]['Q'] for v in VARIANTS]
    say(f"  {kind}: r^2 over variants {min(r2s):.3f} .. {max(r2s):.3f}; delta {min(ds):.4f} .. {max(ds):.4f}; Q {min(qs):.4f} .. {max(qs):.4f} (MC errors are 1e-4 to 1e-3)")
    for v in ('A_asquoted_pole_top', 'MZ2_msbar_top'):
        q = RES['inversion'][v][kind]
        nr = min(R2.items(), key=lambda t: abs(t[1] - q['r2'])); nd = min(DEL.items(), key=lambda t: abs(t[1] - q['delta']))
        say(f"     {v:22s} r^2 = {q['r2']:.4f}+-{q['r2err']:.4f}; nearest named r^2 = {nr[0]} ({(q['r2']-nr[1])/q['r2err']:+.0f} sigma, {100*(q['r2']/nr[1]-1):+.0f} per cent); delta = {q['delta']:.5f}+-{q['deltaerr']:.5f}; nearest named delta = {nd[0]} = {nd[1]:.5f} ({(q['delta']-nd[1])/q['deltaerr']:+.1f} sigma)")
# which of the 54 pairs is nearest in (r^2, delta) normalised by 10 per cent each (to see if ANY pair is near)
say("  distance of the fitted (r^2, delta) to the nearest of the 54 named pairs, in per cent of the fitted values (r^2 and delta each):")
for kind in ('down', 'up'):
    for v in ('A_asquoted_pole_top', 'MZ2_msbar_top'):
        q = RES['inversion'][v][kind]; best = min(((abs(r / q['r2'] - 1) ** 2 + abs(d / q['delta'] - 1) ** 2) ** 0.5, rn, dn) for rn, r in R2.items() for dn, d in DEL.items())
        say(f"     {kind} {v:22s}: nearest pair (r^2 = {best[1]}, delta = {best[2]}), {100*best[0]:.0f} per cent away in the combined relative distance")
# neutrino: sigma of the fitted delta (r=sqrt2) from R's error; and the free-m1 line with the sign pattern (+,-,+) (the lightest root negative)
say("\n== 7b. neutrinos, r = sqrt2 with the lightest square root negative (the form allows a negative sqrt(m): Koide's Q = 2/3 holds for the SIGNED roots only)")
dsol = sols[0]
dd_ = []
for _ in range(2000):
    Rt = Rm + Re * rng.standard_normal(); lo, hi = dsol - 0.05, dsol + 0.05
    f = lambda x: nu_pred(2.0, x)[1] - Rt
    if f(lo) * f(hi) < 0:
        for _i in range(60):
            mid = 0.5 * (lo + hi)
            if f(lo) * f(mid) <= 0: hi = mid
            else: lo = mid
        dd_.append(0.5 * (lo + hi))
say(f"  fitted delta_nu = {dsol:.5f} (+- {np.std(dd_):.5f} from R's error), i.e. {dsol/ (2/9):.3f} x 2/9; nearest named delta: " + ", ".join(f"{k}: {(dsol-v)/np.std(dd_):+.0f} sigma" for k, v in DEL.items() if abs(dsol - v) < 0.1))
rows = []
for m1 in np.logspace(-5, -1.5, 6000):
    m = np.array([m1, math.sqrt(m1 ** 2 + d21), 0]); m[2] = math.sqrt(m[1] ** 2 + d32)
    r2, d = invert(sortk(m), (1, -1, 1)); rows.append((m1, r2, d))
rows = np.array(rows)
for j in range(len(rows) - 1):
    if (rows[j, 1] - 2) * (rows[j + 1, 1] - 2) < 0:
        m1 = rows[j, 0]; m2_ = math.sqrt(m1 ** 2 + d21); m3_ = math.sqrt(m2_ ** 2 + d32)
        say(f"  sign (+,-,+) (k=1 lightest negative), r^2 = 2 at m1 = {m1:.4g} eV: delta = {rows[j,2]:.4f}; masses {m1:.4g}, {m2_:.4g}, {m3_:.4g} eV; sum = {m1+m2_+m3_:.4g} eV")
say("  all-positive roots: r^2 <= 1.51 for every m1 (Koide Q <= 0.585) so r = sqrt2 needs the negative root.")

say("\n== 5c. the best named pair per kind in plain per cent: predicted against measured mass ratios (m2/m1, m3/m2)")
for v in ('A_asquoted_pole_top', 'MZ2_msbar_top'):
    S = build(v)
    for kind in ('down', 'up'):
        mean = S[kind][0]; L0 = lnratios(mean); best = None
        for rn, r2 in R2.items():
            for dn, dl in DEL.items():
                for d2 in (dl, -dl, dl + 2 * np.pi / 3, -dl + 2 * np.pi / 3, dl + 4 * np.pi / 3, -dl + 4 * np.pi / 3):
                    p = lnratios(masses_form(r2, d2)); e = np.abs(p - L0).max()
                    if best is None or e < best[0]: best = (e, rn, dn, p)
        say(f"  {v:22s} {kind:5s} best named pair by log miss: r^2 = {best[1]}, delta = {best[2]}: ratios predicted {np.exp(best[3][0]):.4g}, {np.exp(best[3][1]):.4g}; measured {math.exp(L0[0]):.4g}, {math.exp(L0[1]):.4g}")
# ---------- fourth copy
say("\n== 8. a fourth copy at the centre (cos term absent): sqrt(m_4) = A, m_4 = A^2 = (sum sqrt m / 3)^2")
S = build('A_asquoted_pole_top'); S2 = build('MZ2_msbar_top'); RES['m4'] = {}
for nm, SS in (('as quoted', S), ('M_Z 2-loop, top run', S2)):
    for kind in ('lepton', 'down', 'up'):
        mean, err = SS[kind]; x = mean[None, :] + err[None, :] * rng.standard_normal((NMC, 3)); A2 = (np.sqrt(np.abs(x)).sum(1) / 3) ** 2
        v = (np.sqrt(mean).sum() / 3) ** 2; RES['m4'][f'{nm}/{kind}'] = (float(v), float(A2.std()))
        say(f"  {nm:20s} {kind:6s} m_4 = A^2 = {v:.5g} +- {A2.std():.2g} MeV")
say("  ratio A^2 (down)/A^2 (lepton), A^2 (up)/A^2 (down) as quoted: " + f"{RES['m4']['as quoted/down'][0]/RES['m4']['as quoted/lepton'][0]:.3f}, {RES['m4']['as quoted/up'][0]/RES['m4']['as quoted/down'][0]:.3f}")

json.dump(RES, open(os.path.join(D, 'results.json'), 'w'), indent=1, default=float)
open(os.path.join(D, 'out.txt'), 'w').write("\n".join(OUT) + "\n")
