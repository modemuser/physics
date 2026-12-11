"""Run 1934 Part B (guide): the fine-structure constant as a count seen at a height; one loop.
Writes out_b.txt and results_b.json next to this file.  Every comparison with a measured value is a GUIDE, not a result for the map."""
import os, sys, json, math, itertools
sys.dont_write_bytecode = True
from fractions import Fraction as Fr
import numpy as np

HERE = os.path.dirname(os.path.abspath(__file__))
OUT = []
def p(*a):
    s = ' '.join(str(x) for x in a); print(s); OUT.append(s)

# ---------------- 5. data (guide) ----------------
def pdg(path, pid):
    d = json.load(open(path))
    for pr in d['summaries']['properties']:
        if pr['pdgid'] == pid:
            v = pr['pdg_values'][0]
            return v['value'], v.get('error_positive')
pdgdir = os.path.join(HERE, 'pdg')
MZ, eMZ = pdg(os.path.join(pdgdir, 'S044.json'), 'S044M')          # GeV, from the PDG service
S2EFF, eS2EFF = pdg(os.path.join(pdgdir, 'S044.json'), 'S044SEF')   # effective (leptonic-like) sin^2, from the service
MW, eMW = pdg(os.path.join(pdgdir, 'S043.json'), 'S043M')
A_MZ, eA = 127.951, 0.02          # alpha_em^-1(M_Z), repo (CRY-402 / batch 3; 'from memory, to be checked' there); sigma from batch 3 B2
S2, eS2 = 0.23122, 0.00004        # sin^2 theta_W(M_Z) MS-bar, repo, same status
AS, eAS = 0.1180, 0.0009          # alpha_s(M_Z), repo, same status
A0 = 137.035999                   # alpha_em^-1(0), the number to compare with (CODATA, from memory: a guide)
p('5. Data (guide). From the PDG service (plain GET, cached in pdg/): M_Z = %.5f +- %.5f GeV; sin^2 theta_eff = %.5f +- %.5f; M_W = %.4f +- %.4f GeV.' % (MZ, eMZ, S2EFF, eS2EFF, MW, eMW))
p('   From the repo (the service had no node for them; status "from memory, to be checked" in batch 3): alpha_em^-1(M_Z) = %.3f +- %.2f, sin^2 theta_W(M_Z) MS-bar = %.5f +- %.5f, alpha_s(M_Z) = %.4f +- %.4f; alpha_em^-1(0) = %.6f (the target for the run down).' % (A_MZ, eA, S2, eS2, AS, eAS, A0))
p('   scheme caution: the service value of sin^2 theta_eff (%.5f) differs from the MS-bar value (%.5f) by %.5f: a scheme difference, not an error.' % (S2EFF, S2, S2EFF - S2))
LNPL = math.log(1.22e19 / MZ)   # ln(M_Planck/M_Z): a guide for 'M_U above the Planck mass'
LN_X = 2 * math.pi

# ---------------- 6. contents and one-loop betas ----------------
# multiplets (colour dim, weak dim, Y) with Q = T3 + Y, left-handed Weyl: kind -> (c, w, Y)
KIND = {'Q': (3, 2, Fr(1, 6)), 'u': (3, 1, Fr(-2, 3)), 'd': (3, 1, Fr(1, 3)), 'L': (1, 2, Fr(-1, 2)), 'e': (1, 1, Fr(1)), 'X': (3, 2, Fr(-5, 6))}
def b_of(n, nH=1, nHs=0.0):
    """n: dict kind -> number of Weyl multiplets; nH: complex scalar doublets Y=1/2 (Higgs-like); returns exact (b1, b2, b3), SU(5) normalised."""
    b1 = Fr(0); b2 = Fr(-22, 3); b3 = Fr(-11)
    for k, m in n.items():
        c, w, Y = KIND[k]
        b1 += Fr(2, 3) * Fr(3, 5) * m * c * w * Y * Y
        b2 += Fr(2, 3) * m * c * (Fr(1, 2) if w == 2 else 0)
        b3 += Fr(2, 3) * m * w * (Fr(1, 2) if c == 3 else 0)
    # scalar doublets: (1/3) T each
    b1 += Fr(1, 3) * Fr(3, 5) * nH * 2 * Fr(1, 4)
    b2 += Fr(1, 3) * nH * Fr(1, 2)
    return b1, b2, b3
def gens(g, dd=0, ll=0, X=0, llscalar=False):
    n = {'Q': g, 'u': g, 'd': g + dd, 'L': g + (0 if llscalar else ll), 'e': g}
    if X: n['X'] = X
    return n
SM3 = b_of(gens(3))
assert SM3 == (Fr(41, 10), Fr(-19, 6), Fr(-7)), SM3
named = {
    'SM3 (3 gen + 1 Higgs doublet)': b_of(gens(3), 1),
    'SM4 (4 gen + 1 Higgs doublet)': b_of(gens(4), 1),
    'F5ring (Q,u^c,e^c x5; d^c x5; L x5; 1 Higgs)': b_of(gens(5), 1),
    'F5all (Q5,u^c5,d^c10,L10,e^c5,X1 all light; 1 Higgs)': b_of(gens(5, 5, 5, 1), 1),
    'F3+ (3 gen + 5 extra d^c + 5 extra L light, no X; 1 Higgs)': b_of(gens(3, 5, 5, 0), 1),
}
p('\n6. Content. Counted among the 240 roots by the tick-frame labels (src/python/physics/labels.py), one walker per root pair {e,-e}, a multiplet = dim roots:')
p('   Q (3,2,1/6): 30 roots = 5 multiplets; u^c (3b,1,-2/3): 15 = 5; d^c (3b,1,1/3): 30 = 10; L (1,2,-1/2): 20 = 10 doublets; e^c (1,1,1): 5; X (3,2,-5/6): 6 = 1 multiplet (the leptoquark pair);')
p('   gluons 6 roots (3 pairs), W 2 roots (1 pair), singlets 20 roots = 10 (no gauge charge). Opposites (Qbar, ubar, dbar, Lbar, ebar: 30, 15, 30, 20, 5 roots) are the same walkers, not extra fields.')
p('   Which of these are LIGHT (below M_U, running in the loop) is NOT known; nor whether the extra L-type doublets are fermions or the Higgs-shaped scalars (same quantum numbers); nor whether X is a fermion or a vector (only the fermion is modelled).')
p('   conventions: alpha_i^-1(M_Z) = a + b_i t, t = ln(M_U/M_Z)/(2 pi), a = 1/alpha_U; b = gauge(0,-22/3,-11) + (2/3) sum_Weyl T + (1/3) sum_scalars T; hypercharge Y with Q = T3 + Y, b_1 uses (3/5) Y^2;')
p('   alpha_1^-1 = (3/5)(1-s) A, alpha_2^-1 = s A, alpha_3^-1 = 1/alpha_s, A = alpha_em^-1 = (5/3) alpha_1^-1 + alpha_2^-1 = (8/3) a + ((5/3) b_1 + b_2) t. Tree level: sin^2 = 3/8 at the top gives alpha_em = (3/8) alpha_U.')
p('   b per Weyl multiplet: Q (1/15, 1, 2/3); u^c (8/15, 0, 1/3); d^c (2/15, 0, 1/3); L (1/5, 1/3, 0)?? computed by code: see table.')
for k, (c, w, Y) in KIND.items():
    bb = b_of({k: 1}, 0)
    # remove gauge
    p(f'     one {k}: db = ({bb[0]}, {bb[1] + Fr(22,3)}, {bb[2] + 11})')
p('   1 Higgs doublet: db = (1/10, 1/6, 0).  One full generation (Q,u,d,L,e): (4/3, 4/3, 4/3).')
p('   %-62s %s' % ('content', 'b = (b1, b2, b3)'))
for nme, b in named.items():
    p('   %-62s (%s, %s, %s) = (%.4f, %.4f, %.4f)' % (nme, b[0], b[1], b[2], *map(float, b)))

def bf(b): return tuple(float(x) for x in b)

def pair_solutions(b, A=A_MZ, s=S2, a3=AS):
    """the three ways to use two numbers and predict the third. Returns dict."""
    b1, b2, b3 = bf(b)
    bem = 5 / 3 * b1 + b2
    out = {}
    # M1: (A, alpha_s) -> (a, t), predict s
    M = np.array([[8 / 3, bem], [1, b3]]); rhs = np.array([A, 1 / a3])
    a, t = np.linalg.solve(M, rhs)
    A1, A2 = a + b1 * t, a + b2 * t
    Ap = 5 / 3 * A1 + A2; sp = A2 / Ap
    out['M1 (A, a_s) -> s'] = dict(a=a, t=t, A=Ap, s=sp, a3=1 / (a + b3 * t))
    # M2: (A, s) -> (a, t), predict alpha_s
    A1m, A2m = 3 / 5 * (1 - s) * A, s * A
    t = (A2m - A1m) / (b2 - b1); a = A1m - b1 * t
    out['M2 (A, s) -> a_s'] = dict(a=a, t=t, A=A, s=s, a3=1 / (a + b3 * t))
    # M3: (s, alpha_s) -> (a, t, A), predict A
    M = np.array([[1, b1, -3 / 5 * (1 - s)], [1, b2, -s], [1, b3, 0]]); rhs = np.array([0, 0, 1 / a3])
    a, t, Ap = np.linalg.solve(M, rhs)
    out['M3 (s, a_s) -> A'] = dict(a=a, t=t, A=Ap, s=s, a3=a3)
    # least squares on the three alpha_i^-1 (unweighted)
    Y = np.array([A1m, A2m, 1 / a3]); X = np.array([[1, b1], [1, b2], [1, b3]])
    (a, t), *_ = np.linalg.lstsq(X, Y, rcond=None)
    A1, A2 = a + b1 * t, a + b2 * t
    out['LS3'] = dict(a=a, t=t, A=5 / 3 * A1 + A2, s=A2 / (5 / 3 * A1 + A2), a3=1 / (a + b3 * t))
    return out

p('\n7. THE INVERSE: the alpha_U^-1 each content needs (a = 1/alpha_U), from each two of the three numbers; the third is then predicted (one check).')
p('   %-52s %-20s %8s %9s %10s %10s %10s' % ('content', 'pair used', 'a=1/aU', 'M_U/GeV', 'A predicted', 's predicted', 'a_s predicted'))
inv = {}
for nme, b in named.items():
    sol = pair_solutions(b)
    inv[nme] = sol
    for k, v in sol.items():
        lg = (math.log10(MZ) + 2 * math.pi * v['t'] / math.log(10))
        p('   %-52s %-20s %8.2f %9s %10.3f %10.5f %10.4f' % (nme[:52], k, v['a'], '1e%.1f' % lg, v['A'], v['s'], v['a3']))
    avals = [sol[k]['a'] for k in sol if k != 'LS3']
    p('   %-52s spread of a over the three pairs: %.2f to %.2f (%.0f per cent of the mean)' % ('', min(avals), max(avals), 100 * (max(avals) - min(avals)) / np.mean(avals)))

# ---------------- candidates ----------------
cands = [('1/30 (one dot in a day)', 30.0), ('1/60', 60.0), ('1/120 (one dot in a frame)', 120.0), ('1/15 (step of u)', 15.0),
         ('(1/30)/4pi', 4 * math.pi * 30), ('(1/60)/4pi', 4 * math.pi * 60), ('(1/120)/4pi', 4 * math.pi * 120), ('(1/15)/4pi', 4 * math.pi * 15),
         ('(2/9)/4pi', 4 * math.pi / (2 / 9)), ('(19/40)/4pi', 4 * math.pi / (19 / 40)), ('(1/2)/4pi (mean sq. dot)', 4 * math.pi * 2),
         ('2/9', 9 / 2), ('19/40', 40 / 19)]
def run_candidate(b, a):
    b1, b2, b3 = bf(b); bem = 5 / 3 * b1 + b2
    res = {}
    # fit alpha_s
    t = (1 / AS - a) / b3
    A1, A2 = a + b1 * t, a + b2 * t; A = 5 / 3 * A1 + A2
    res['fit_as'] = dict(t=t, lnR=2 * math.pi * t, A=A, s=A2 / A, a3=AS)
    # fit alpha_em
    t = (A_MZ - 8 / 3 * a) / bem
    A1, A2 = a + b1 * t, a + b2 * t; A = 5 / 3 * A1 + A2
    res['fit_A'] = dict(t=t, lnR=2 * math.pi * t, A=A_MZ, s=A2 / A, a3=1 / (a + b3 * t) if a + b3 * t > 0 else float('nan'))
    return res
def dev(x, ref, sig): return (x - ref) / ref * 100, (x - ref) / sig
p('\n6b. TABLE (candidate alpha_U^-1 x content). Fit ln(M_U/M_Z) to alpha_s (columns a-d) and to alpha_em(M_Z) (columns e-h); the other two are predicted. GUIDE: measured A=%.3f, s=%.5f, alpha_s=%.4f; sigma from the repo values (so sigma counts are huge).' % (A_MZ, S2, AS))
p('   lnR = ln(M_U/M_Z) (Planck mass is lnR = %.1f); a negative or > %.0f lnR is marked.' % (LNPL, LNPL))
tabs = {}
for cname, a in cands:
    for nme in list(named)[:4]:
        b = named[nme]
        r = run_candidate(b, a)
        f = r['fit_as']; g = r['fit_A']
        dA = dev(f['A'], A_MZ, eA); dS = dev(f['s'], S2, eS2)
        dS2 = dev(g['s'], S2, eS2)
        a3 = g['a3']
        dAS = dev(a3, AS, eAS) if a3 == a3 else (float('nan'), float('nan'))
        flag = ''
        if f['lnR'] < 0 or g['lnR'] < 0: flag += ' [t<0]'
        if f['lnR'] > LNPL: flag += ' [fit_as: M_U > M_Planck]'
        if g['lnR'] > LNPL: flag += ' [fit_A: M_U > M_Planck]'
        tabs[(cname, nme)] = dict(a=a, fit_as=f, fit_A=g, flag=flag)
        p('   1/aU=%-7.1f %-28s %-6s fit a_s: lnR=%6.2f -> 1/aem=%8.2f (%+6.1f%%) s=%.4f (%+6.1f%%) | fit aem: lnR=%6.2f -> s=%.4f (%+6.1f%%) a_s=%s%s' % (
            a, cname[:28], nme.split()[0], f['lnR'], f['A'], dA[0], f['s'], dS[0], g['lnR'], g['s'], dS2[0], ('%.4f (%+.0f%%)' % (a3, dAS[0])) if a3 == a3 else 'pole', flag))
p('   Reading: a pairing that works would show all of 1/aem, s, a_s within a few per cent of the measured values at one lnR. None is expected: see the verdict.')

# ---------------- 6c: scan of the content ----------------
p('\n6c. SENSITIVITY: the content scan. g = number of (Q,u^c,e^c) multiplets (3,4,5), d^c = g + dd, L-type doublets = g + ll (as fermions, or as scalar doublets in the loop), X as a Weyl fermion 0 or 1, one Higgs doublet always.')
scan = []
for g in (3, 4, 5):
    for dd in range(0, 6):
        for ll in range(0, 6):
            for mode in ('f', 's'):
                for X in (0, 1):
                    if mode == 's' and ll == 0: continue
                    n = gens(g, dd, ll, X, llscalar=(mode == 's'))
                    b = b_of(n, nH=1 + (ll if mode == 's' else 0))
                    sol = pair_solutions(b)
                    av = [sol[k]['a'] for k in ('M1 (A, a_s) -> s', 'M2 (A, s) -> a_s', 'M3 (s, a_s) -> A')]
                    scan.append(dict(g=g, dd=dd, ll=ll, mode=mode, X=X, b=bf(b), a=av, LS=sol['LS3']['a'],
                                     s_M1=sol['M1 (A, a_s) -> s']['s'], a3_M2=sol['M2 (A, s) -> a_s']['a3'], A_M3=sol['M3 (s, a_s) -> A']['A'],
                                     t=[sol[k]['t'] for k in ('M1 (A, a_s) -> s', 'M2 (A, s) -> a_s', 'M3 (s, a_s) -> A')]))
p('   %d variants. Required 1/alpha_U: over pair M1 (A, a_s): min %.2f max %.2f; M2 (A, s): min %.2f max %.2f; M3 (s, a_s): min %.2f max %.2f' % (
    len(scan), *[f(x['a'][i] for x in scan) for i in range(3) for f in (min, max)]))
def valid(x): return all(v > 0 and t > 0 for v, t in zip(x['a'], x['t']))
vs = [x for x in scan if valid(x)]
p('   %d variants with every pair giving positive 1/alpha_U and ln(M_U/M_Z) > 0.' % len(vs))
cons = [x for x in vs if (max(x['a']) - min(x['a'])) / np.mean(x['a']) < 0.10]
p('   consistent (the three pairs agree within 10 per cent of their mean, i.e. the one check is passed): %d of %d.' % (len(cons), len(vs)))
for x in sorted(cons, key=lambda x: np.mean(x['a']))[:12]:
    p('     g=%d dd=%d ll=%d(%s) X=%d b=(%.3f,%.3f,%.3f) 1/aU = %.2f / %.2f / %.2f  lnR = %.1f / %.1f / %.1f  s(M1)=%.4f a_s(M2)=%.4f A(M3)=%.2f' % (x['g'], x['dd'], x['ll'], x['mode'], x['X'], *x['b'], *x['a'], *[2 * math.pi * t for t in x['t']], x['s_M1'], x['a3_M2'], x['A_M3']))
near = {}
for T in (15, 30, 60, 120):
    for tol in (0.10,):
        hit = [x for x in vs if all(abs(v - T) / T < tol for v in x['a'])]
        anyhit = [x for x in vs if any(abs(v - T) / T < tol for v in x['a'])]
        near[T] = (len(hit), len(anyhit))
        p('   1/alpha_U = %3d within %.0f%%: all three pairs: %d variants; at least one pair: %d variants' % (T, 100 * tol, len(hit), len(anyhit)))
        for x in hit[:6]:
            p('        g=%d dd=%d ll=%d(%s) X=%d: 1/aU %.1f/%.1f/%.1f; lnR %.1f/%.1f/%.1f; s=%.4f a_s=%.4f A=%.1f' % (x['g'], x['dd'], x['ll'], x['mode'], x['X'], *x['a'], *[2 * math.pi * t for t in x['t']], x['s_M1'], x['a3_M2'], x['A_M3']))
# integers near any content
ints = sorted(set(round(np.mean(x['a'])) for x in cons))
p('   whole numbers nearest the mean of the three pairs for the consistent variants:', ints)
sp = [(np.mean(x['a']), x) for x in vs]
p('   range of the mean required 1/alpha_U over valid variants: %.1f to %.1f' % (min(v for v, _ in sp), max(v for v, _ in sp)))
# also: the plain best a for the three named contents with the least-squares fit (done above); and the scan's 'framework all-light' entry
for x in scan:
    if (x['g'], x['dd'], x['ll'], x['mode'], x['X']) == (5, 5, 5, 'f', 1):
        p('   framework all light (g=5, dd=5, ll=5 fermions, X=1): b=(%.3f, %.3f, %.3f); 1/aU = %.2f / %.2f / %.2f; t = %.3f / %.3f / %.3f' % (*x['b'], *x['a'], *x['t']))


# ---------------- 6e: look-elsewhere: is 30 singled out by the best content? ----------------
p('\n6e. LOOK-ELSEWHERE. For a fixed 1/alpha_U = a, choose ln(M_U/M_Z) on a fine grid to minimise the largest relative miss of (1/aem(M_Z), s, alpha_s) and take the best of the %d contents. If 30 were singled out the best miss would dip there and not at its neighbours.' % len(scan))
grid_t = np.linspace(0.05, 10, 2000)
def miss(b, a):
    b1, b2, b3 = bf(b)
    A1 = a + b1 * grid_t; A2 = a + b2 * grid_t; A3 = a + b3 * grid_t
    ok = (A3 > 0) & (A1 + A2 > 0)
    Aem = 5 / 3 * A1 + A2; sx = A2 / Aem
    with np.errstate(all='ignore'):
        m = np.maximum.reduce([np.abs(Aem / A_MZ - 1), np.abs(sx / S2 - 1), np.abs((1 / A3) / AS - 1)])
    m = np.where(ok, m, np.inf)
    i = int(np.argmin(m)); return m[i], grid_t[i]
allb = [(x, b_of(gens(x['g'], x['dd'], x['ll'], x['X'], llscalar=(x['mode'] == 's')), nH=1 + (x['ll'] if x['mode'] == 's' else 0))) for x in scan]
best_by_a = {}
for a in list(range(10, 71)) + [90, 120]:
    bm = (9, None)
    for x, b in allb:
        m, t = miss(b, float(a))
        if m < bm[0]: bm = (m, (x['g'], x['dd'], x['ll'], x['mode'], x['X'], t))
    best_by_a[a] = bm
p('   a=1/aU : best max-miss (per cent)  [content g,dd,ll,mode,X; lnR]')
for a in sorted(best_by_a):
    if a in (10, 12, 15, 18, 20, 22, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 38, 40, 42, 45, 50, 60, 70, 90, 120):
        m, c = best_by_a[a]
        p('   %4d : %6.2f   %s lnR=%.1f' % (a, 100 * m, c[:5], 2 * math.pi * c[5]))
mm = sorted((m, a) for a, (m, c) in best_by_a.items())
p('   the smallest best-miss over all a is %.2f per cent at a = %d; at a = 30 it is %.2f per cent; at a = 60: %.2f; at 120: %.2f.' % (100 * mm[0][0], mm[0][1], 100 * best_by_a[30][0], 100 * best_by_a[60][0], 100 * best_by_a[120][0]))
rank30 = 1 + sum(1 for a, (m, c) in best_by_a.items() if a <= 45 and a >= 15 and m < best_by_a[30][0])
p('   rank of a = 30 among the integers 15..45 by best miss: %d of 31 (1 = best). Integers 15..45 doing better than 5 per cent: %s' % (rank30, [a for a in range(15, 46) if best_by_a[a][0] < 0.05]))

for a in (30, 33, 26):
    m, c = best_by_a[a]
    g_, dd_, ll_, md_, X_, t_ = c
    b = b_of(gens(g_, dd_, ll_, X_, llscalar=(md_ == 's')), nH=1 + (ll_ if md_ == 's' else 0))
    b1, b2, b3 = bf(b)
    A1, A2, A3 = a + b1 * t_, a + b2 * t_, a + b3 * t_
    Aem = 5 / 3 * A1 + A2
    p('   best content at a=%d: g=%d (Q,u^c,e^c), d^c=%d, L=%d (%s), X=%d: b=(%.3f,%.3f,%.3f), lnR=%.2f (M_U = 1e%.1f GeV): 1/aem(M_Z)=%.2f (%+.2f%%), s=%.5f (%+.2f%%), a_s=%.4f (%+.2f%%)  [guide]' % (
        a, g_, g_ + dd_, g_ + ll_, md_, X_, b1, b2, b3, 2 * math.pi * t_, math.log10(MZ) + 2 * math.pi * t_ / math.log(10), Aem, 100 * (Aem / A_MZ - 1), A2 / Aem, 100 * (A2 / Aem / S2 - 1), 1 / A3, 100 * (1 / A3 / AS - 1)))
p('   the contents that fit 30 are not the natural ones: they need extra light d^c and L-type multiplets beyond the standard model, in numbers the machine has not been shown to supply; and 26, 33, 36 fit as well (0.8, 0.55, 0.61 per cent).')

# ---------------- run alpha_em down to zero energy ----------------
p('\n6d. alpha_em run from M_Z down to zero with thresholds (leading log, one loop): 1/aem(0) = 1/aem(M_Z) + (2/3pi) sum_f N_c Q_f^2 ln(M_Z/m_f) (m_f < M_Z). Leptons from the PDG service cache (run 1926); c and b MS-bar masses from the cache; u, d, s at an effective 0.3 GeV (a GUIDE: the hadronic part is not perturbative).')
def mass(path, pid):
    d = json.load(open(path))
    for pr in d['summaries']['properties']:
        if pr['pdgid'] == pid: return pr['pdg_values'][0]['value'] / 1000.0
me = mass('<local-path>', 'S003M'); mmu = mass('<local-path>', 'S004M'); mtau = mass('<local-path>', 'S035M')
def qmass(f):
    d = json.load(open(f))
    for pr in d['summaries']['properties']:
        if 'MASS' in pr['description'] and pr.get('pdg_values'):
            v = pr['pdg_values'][0]
            if v.get('unit') in ('MeV', 'GeV'): return v['value'] / (1000.0 if v['unit'] == 'MeV' else 1.0), pr['description']
try:
    mc, dc = qmass('<local-path>'); mb, db = qmass('<local-path>')
except Exception as e:
    mc, mb, dc, db = 1.27, 4.18, 'fallback', 'fallback'
p('   masses (GeV): e %.6f, mu %.5f, tau %.4f, c %.3f (%s), b %.3f (%s)' % (me, mmu, mtau, mc, dc[:30], mb, db[:30]))
fer = [('e', me, 1, 1), ('mu', mmu, 1, 1), ('tau', mtau, 1, 1), ('u', 0.3, 3, 4 / 9), ('d', 0.3, 3, 1 / 9), ('s', 0.3, 3, 1 / 9), ('c', mc, 3, 4 / 9), ('b', mb, 3, 1 / 9)]
def run0(Az):
    d = sum((2 / (3 * math.pi)) * Nc * q2 * math.log(MZ / m) for _, m, Nc, q2 in fer if m < MZ)
    return Az + d, d
A0m, dm = run0(A_MZ)
p('   from the measured 1/aem(M_Z) = %.3f: 1/aem(0) = %.3f (shift %.3f), against %.3f: %+.2f%%  [routine test; PB3 predicted within 1 per cent]' % (A_MZ, A0m, dm, A0, 100 * (A0m - A0) / A0))
p('   leptons only: shift %.3f; quarks (hadronic, crude): %.3f' % (sum((2 / (3 * math.pi)) * q2 * math.log(MZ / m) for _, m, Nc, q2 in fer[:3]), sum((2 / (3 * math.pi)) * Nc * q2 * math.log(MZ / m) for _, m, Nc, q2 in fer[3:])))
zero = []
for cname, a in cands:
    nme = list(named)[0]
    r = run_candidate(named[nme], a)
    f = r['fit_as']
    A0p, _ = run0(f['A'])
    zero.append((cname, f['A'], A0p))
    p('   %-26s SM3, fit a_s: 1/aem(M_Z) = %8.2f -> 1/aem(0) = %8.2f (%+.0f%% against 137.036)' % (cname, f['A'], A0p, 100 * (A0p - A0) / A0))
for nme in list(named)[1:4]:
    r = run_candidate(named[nme], 30.0); f = r['fit_as']; A0p, _ = run0(f['A'])
    p('   %-26s %-6s fit a_s: 1/aem(M_Z) = %8.2f -> 1/aem(0) = %8.2f (%+.0f%% against 137.036)' % ('1/30', nme.split()[0], f['A'], A0p, 100 * (A0p - A0) / A0))

json.dump(dict(named={k: [str(x) for x in v] for k, v in named.items()}, inverse={k: v for k, v in inv.items()}, table={f'{a}|{b}': v for (a, b), v in tabs.items()},
               best_by_a={str(a):[float(m), list(map(str,c))] for a,(m,c) in best_by_a.items()}, scan_summary=dict(n=len(scan), valid=len(vs), consistent=len(cons), near={str(k): v for k, v in near.items()}), a0=dict(A0_from_measured=A0m)),
          open(os.path.join(HERE, 'results_b.json'), 'w'), indent=1, default=float)
open(os.path.join(HERE, 'out_b.txt'), 'w').write('\n'.join(OUT))
