"""run 2158: the binding formula of src/python/physics/nucleus.py against the IAEA ground states, with a referee's eye.

    PYTHONPATH=. .venv/bin/python sims/run2158/run.py > sims/run2158/out.txt

Reads src/python/physics/nucleus.py and registry/data/iaea_ground_states.csv; changes nothing outside this folder (the formula's
module is changed in memory only, for the scans, and put back). Floats: a comparison with measurement, as a guide.
"""
import sys
sys.dont_write_bytecode = True
import csv, json, math, os

import numpy as np

ROOT = os.path.dirname(os.path.dirname(os.path.dirname(os.path.abspath(__file__))))
sys.path.insert(0, os.path.join(ROOT, 'holodeck'))
from physics import nucleus as nu  # noqa: E402

CSV = os.path.join(ROOT, 'registry', 'data', 'iaea_ground_states.csv')
rng = np.random.default_rng(2158)
OUT = {}


def head(s):
    print('\n' + '=' * 110 + '\n' + s + '\n' + '=' * 110)


# ------------------------------------------------------------------------------------------------ the table
rows = list(csv.DictReader(open(CSV)))
M, MEXACT, ERR = {}, {}, {}
for r in rows:
    try:
        Z, N = int(r['z']), int(r['n'])
    except ValueError:
        continue
    if Z < 2 or N < 2 or not r['binding'].strip() or r['me_systematics'].strip() == 'Y':
        continue
    A = Z + N
    M[(Z, N)] = round(float(r['binding']) / 1000, 3) * A          # as test_nucleus.py loads it (1 keV a nucleon)
    MEXACT[(Z, N)] = float(r['binding']) / 1000 * A               # as the file has it
    ERR[(Z, N)] = float(r['unc_ba'] or 'nan') / 1000 * A
KS = sorted(M)
Zs = np.array([k[0] for k in KS]); Ns = np.array([k[1] for k in KS]); As = Zs + Ns
Y = np.array([M[k] for k in KS])
FITSEL = (As >= 16) & (Zs >= 8) & (Ns >= 8)                       # the 2457 the two numbers were read from

head('0. THE TABLE')
print(f'rows in file {len(rows)}; Extraction_date values {sorted(set(r["Extraction_date"] for r in rows))}')
print(f'measured bindings used (Z >= 2, N >= 2, me_systematics != Y): {len(M)}; of them A >= 16, Z, N >= 8: {int(FITSEL.sum())}')
print(f'largest N {Ns.max()}, largest Z {Zs.max()}, largest A {As.max()}; with N > 126: {int((Ns > 126).sum())}')
e = np.array([ERR[k] for k in KS])
print(f'error of the binding of a nucleus (unc_ba x A), MeV: median {np.nanmedian(e):.4f}, mean {np.nanmean(e):.4f}, max {np.nanmax(e):.3f}; '
      f'over 0.1 MeV: {int((e > 0.1).sum())}, over 0.5 MeV: {int((e > 0.5).sum())}')
rd = np.array([M[k] - MEXACT[k] for k in KS])
print(f"the loader's rounding to 1 keV a nucleon, MeV: mean size {np.abs(rd).mean():.4f}, max {np.abs(rd).max():.3f}")
OUT['table'] = dict(n=len(M), n_fit=int(FITSEL.sum()), maxN=int(Ns.max()), maxZ=int(Zs.max()), n_past126=int((Ns > 126).sum()),
                    err_median=float(np.nanmedian(e)), err_max=float(np.nanmax(e)), rounding_max=float(np.abs(rd).max()))


# ------------------------------------------------------------------------------------------------ ours, and how to refit it
def ours_all():
    nu._held.clear()
    return np.array([nu.binding(*k) for k in KS])


def columns(Z, N):
    u = (Z + N) / 4
    c = lambda z, n: nu.push(z, n) + nu.LAYER * (nu.layers(z, n) + nu.inner(z, n)) + nu.odd(z, n)
    return u * nu.HE4 - nu.BIT * nu.kind_bits(Z, N), nu.pairs(u) - 1.0, -(c(Z, N) - u * c(2, 2))


def refit_ours():
    """PAIR and UNIT by least squares on the 2457, as test_nucleus.refit does; sets them in the module."""
    R = np.array([columns(*k) for k, s in zip(KS, FITSEL) if s])
    c = np.linalg.lstsq(R[:, 1:], Y[FITSEL] - R[:, 0], rcond=None)[0]
    nu.PAIR, nu.UNIT = float(c[0]), float(c[1])
    return c


def stats(pred, sel=None):
    d = pred - Y
    if sel is not None:
        d = d[sel]
    return float(np.abs(d).mean()), float(np.sqrt((d ** 2).mean())), float(d.mean()), int(d.size)


PAIR0, UNIT0, CLOS0 = nu.PAIR, nu.UNIT, list(nu.CLOSURES)
OURS = ours_all()

head('1. REPRODUCTION (nucleus.py as it is)')
ma, rms, sg, n = stats(OURS)
print(f'whole table: mean miss {ma:.3f} MeV, rms {rms:.3f}, signed {sg:+.3f}, n = {n}      [write-up: 1.69 over 2540]')
OUT['ours'] = dict(mean=ma, rms=rms, signed=sg)
print('the wave by size, signed (+ = ours holds too much)                        [write-up: -0.10, +1.09, -1.30, -0.70, +1.90]')
BINS = [(4, 15), (16, 59), (60, 99), (100, 149), (150, 208), (209, 400)]
OUT['wave'] = {}
for lo, hi in BINS:
    s = (As >= lo) & (As <= hi)
    a, r_, g, n = stats(OURS, s)
    OUT['wave'][f'{lo}-{hi}'] = dict(signed=g, mean=a, n=n)
    print(f'   A {lo:3d}-{hi:3d}: signed {g:+.2f}  mean miss {a:.2f}  rms {r_:.2f}  n = {n}')
c = refit_ours()
print(f'PAIR, UNIT read again by least squares on the {int(FITSEL.sum())}: {c[0]:.4f}, {c[1]:.4f}    [module: {PAIR0}, {UNIT0}]')
nu.PAIR, nu.UNIT = PAIR0, UNIT0
nu._held.clear()


def gaps(B, kind='n', even_only=False):
    """{(Z, N): 2B(N) - B(N-2) - B(N+2)} for every measured triple; B a function of (Z, N)."""
    out = {}
    for (Z, N) in KS:
        ks = [(Z, N - 2), (Z, N), (Z, N + 2)] if kind == 'n' else [(Z - 2, N), (Z, N), (Z + 2, N)]
        if all(k in M for k in ks) and not (even_only and (Z % 2 or N % 2)) and (even_only or Z + N >= AMIN_GAP):
            out[(Z, N)] = 2 * B(*ks[1]) - B(*ks[0]) - B(*ks[2])
    return out


Bm = lambda z, n: M[(z, n)]
print('\nneutron shell gaps 2B(N) - B(N-2) - B(N+2)        [write-up: 2047 gaps, correlation 0.78, mean miss 0.58]')
AMIN_GAP = 4
g_all_m, g_all_o = gaps(Bm), gaps(nu.binding)
_k = sorted(g_all_m)
print(f'every measured triple, no lower size: n = {len(_k)}, correlation {np.corrcoef([g_all_m[k] for k in _k], [g_all_o[k] for k in _k])[0, 1]:.3f}, '
      f'mean miss {np.mean([abs(g_all_m[k] - g_all_o[k]) for k in _k]):.3f}')
AMIN_GAP = 16                                                     # the write-up's 2047 are the triples centred on 16 nucleons and more
gm = gaps(Bm)
gk = sorted(gm)
gmv = np.array([gm[k] for k in gk])


def gap_report(name, B):
    g = gaps(B)
    v = np.array([g[k] for k in gk])
    cor = float(np.corrcoef(gmv, v)[0, 1])
    miss = float(np.abs(v - gmv).mean())
    line = f'{name:34s} n = {len(gk)}  correlation {cor:.3f}  mean miss {miss:.3f} MeV |'
    per = {}
    for a in (8, 14, 20, 28, 50, 82, 126):
        s = np.array([k[1] == a for k in gk])
        per[a] = float(v[s].mean())
        line += f' {a}: {v[s].mean():.1f}'
    s = np.array([k[1] not in (8, 14, 20, 28, 50, 82, 126) for k in gk])
    line += f' elsewhere: {v[s].mean():.1f}'
    print(line)
    return dict(n=len(gk), cor=cor, miss=miss, at=per, elsewhere=float(v[s].mean()))


OUT['gaps'] = {'measured': gap_report('measured', Bm), 'ours': gap_report('ours', nu.binding)}
print('   [write-up, measured / ours: 8: 8.6/9.7  14: 5.2/7.7  20: 4.4/7.0  28: 5.2/6.1  50: 4.7/2.6  82: 4.5/2.4  126: 3.6/3.3  elsewhere 0.9/1.1]')
# what a formula with no closures at all scores on the same measure comes in section 3.


# ------------------------------------------------------------------------------------------------ 3. the yardstick
head('3. THE YARDSTICK: the textbook semi-empirical mass formula on the same table')
MAGIC = [2, 8, 20, 28, 50, 82, 126, 184]                           # the textbook's list (from memory; the standard one)


def semf_cols(Z, N, coul='Z(Z-1)'):
    A = Z + N
    pz = 1.0 if coul == 'Z(Z-1)' else 0.0
    d = (1 if (Z % 2 == 0 and N % 2 == 0) else -1 if (Z % 2 and N % 2) else 0) / math.sqrt(A)
    return [A, -A ** (2 / 3), -Z * (Z - pz) / A ** (1 / 3), -(N - Z) ** 2 / A, d]


def valence(n):
    return min(abs(n - m) for m in MAGIC)


def shell_cols_valence(Z, N):
    F = valence(Z) + valence(N)
    return [F, F * F]


def shell_cols_ourlayers(Z, N):
    return [-(nu.layers(Z, N) + nu.inner(Z, N))]


def shell_cols_ourlayers_plain(Z, N):
    return [-nu.layers(Z, N)]


def fit(colfun, fitsel):
    X = np.array([colfun(*k) for k in KS], float)
    c = np.linalg.lstsq(X[fitsel], Y[fitsel], rcond=None)[0]
    return c, X @ c


ALL = np.ones(len(KS), bool)
MODELS = {}
names5 = ['volume', 'surface', 'Coulomb', 'asymmetry', 'pairing']
for coul in ('Z(Z-1)', 'Z^2'):
    for label, sel in (('fitted on all 2540', ALL), ('fitted on the 2457', FITSEL)):
        c, p = fit(lambda Z, N: semf_cols(Z, N, coul), sel)
        nm = f'textbook, five terms, Coulomb {coul}, {label}'
        MODELS[nm] = (p, 5, c)
        print(f'{nm}:')
        print('    ' + ', '.join(f'{n_} {v:.4f}' for n_, v in zip(names5, c)) + '   MeV')
c, p = fit(lambda Z, N: semf_cols(Z, N) + shell_cols_valence(Z, N), ALL)
MODELS['textbook + shell (valence counts F, F^2 to nearest of 2,8,20,28,50,82,126,184), all 2540'] = (p, 7, c)
print('five terms + a1 F + a2 F^2, F = nucleons to the nearest closure, both kinds: ' + ', '.join(f'{v:.4f}' for v in c))
c, p = fit(lambda Z, N: semf_cols(Z, N) + shell_cols_valence(Z, N), FITSEL)
MODELS['textbook + shell (valence counts), fitted on the 2457'] = (p, 7, c)
c, p = fit(lambda Z, N: semf_cols(Z, N) + shell_cols_ourlayers(Z, N), ALL)
MODELS["textbook + OUR open-layer count (layers + inner, our closures), one weight, all 2540"] = (p, 6, c)
print("five terms + w x our (layers + inner): " + ', '.join(f'{v:.4f}' for v in c) + f'     [our own weight: UNIT/4 = {UNIT0 / 4:.4f}]')
c, p = fit(lambda Z, N: semf_cols(Z, N) + shell_cols_ourlayers_plain(Z, N), ALL)
MODELS["textbook + OUR open-layer count without inner, one weight, all 2540"] = (p, 6, c)
c, p = fit(lambda Z, N: semf_cols(Z, N) + shell_cols_ourlayers(Z, N) + [-3 * nu.rim(Z + N) * ((Z % 2) + (N % 2))], ALL)
MODELS["textbook + our layers + our odd term, all 2540"] = (p, 7, c)

SEMF5 = MODELS['textbook, five terms, Coulomb Z(Z-1), fitted on all 2540'][0]
SEMF7 = MODELS['textbook + shell (valence counts F, F^2 to nearest of 2,8,20,28,50,82,126,184), all 2540'][0]
SEMF6 = MODELS["textbook + OUR open-layer count (layers + inner, our closures), one weight, all 2540"][0]

print(f'\n{"model":92s} fitted   mean   rms   A>=16')
print(f'{"OURS (nucleus.py): 2 fitted on the 2457, see the ledger for what else":92s} {2:4d}   {stats(OURS)[0]:.3f}  {stats(OURS)[1]:.3f}  {stats(OURS, As >= 16)[0]:.3f}')
OUT['yardstick'] = {'ours': dict(fitted=2, mean=stats(OURS)[0], rms=stats(OURS)[1], mean16=stats(OURS, As >= 16)[0])}
for nm, (p, k, c) in MODELS.items():
    print(f'{nm:92s} {k:4d}   {stats(p)[0]:.3f}  {stats(p)[1]:.3f}  {stats(p, As >= 16)[0]:.3f}')
    OUT['yardstick'][nm] = dict(fitted=k, mean=stats(p)[0], rms=stats(p)[1], mean16=stats(p, As >= 16)[0], coef=[float(x) for x in c])

# raw formula (without the rule of no loss), for a like-for-like look
RAW = np.array([nu.payout_less_cost(*k) for k in KS])
print(f'\nours without the rule that no nucleon is held at a loss: mean {stats(RAW)[0]:.3f}; A >= 16: {stats(RAW, As >= 16)[0]:.3f}')

print('\nwhere each wins: mean miss, MeV (ours | five terms | five + valence shell (7) | five + our layers (6))')
near = lambda arr, m: np.abs(arr - m) <= 1
REG = {
    'A 4-15': (As <= 15), 'A 16-39': (As >= 16) & (As <= 39), 'A 40-99': (As >= 40) & (As <= 99), 'A 100-149': (As >= 100) & (As <= 149),
    'A 150-208': (As >= 150) & (As <= 208), 'A 209 up': (As >= 209), 'N > 126': Ns > 126,
    'N or Z within 1 of 8, 20': near(Ns, 8) | near(Ns, 20) | near(Zs, 8) | near(Zs, 20),
    'N or Z within 1 of 28': near(Ns, 28) | near(Zs, 28),
    'N or Z within 1 of 50': near(Ns, 50) | near(Zs, 50), 'N or Z within 1 of 82': near(Ns, 82) | near(Zs, 82),
    'N within 1 of 126': near(Ns, 126),
    'far from every closure (4 or more, both kinds), A >= 40': (As >= 40) & np.array([valence(z) >= 4 and valence(n_) >= 4 for z, n_ in zip(Zs, Ns)]),
    'N = Z, A >= 16': (Ns == Zs) & (As >= 16),
}
OUT['regions'] = {}
for nm, s in REG.items():
    v = [stats(q, s)[0] for q in (OURS, SEMF5, SEMF7, SEMF6)]
    w = ['ours', 'five', 'five+valence', 'five+our layers'][int(np.argmin(v))]
    OUT['regions'][nm] = dict(n=int(s.sum()), ours=v[0], five=v[1], seven=v[2], six=v[3])
    print(f'   {nm:58s} n = {int(s.sum()):4d}   {v[0]:.2f} | {v[1]:.2f} | {v[2]:.2f} | {v[3]:.2f}    best: {w}')
print('\nby name, formula - measured, MeV (ours | five | five + valence | five + our layers):')
for name, Z, N in (('helium-4', 2, 2), ('beryllium-8', 4, 4), ('carbon-12', 6, 6), ('oxygen-16', 8, 8), ('calcium-40', 20, 20), ('calcium-48', 20, 28),
                   ('nickel-56', 28, 28), ('iron-56', 26, 30), ('nickel-62', 28, 34), ('nickel-78', 28, 50), ('tin-100', 50, 50), ('tin-132', 50, 82),
                   ('lead-208', 82, 126), ('uranium-238', 92, 146)):
    if (Z, N) in M:
        i = KS.index((Z, N))
        print(f'   {name:12s} measured {Y[i]:9.2f}   {OURS[i] - Y[i]:+7.2f} | {SEMF5[i] - Y[i]:+7.2f} | {SEMF7[i] - Y[i]:+7.2f} | {SEMF6[i] - Y[i]:+7.2f}')
    else:
        print(f'   {name:12s} not a measured binding in the file')

print('\nthe same shell-gap measure for the yardsticks:')
idx = {k: i for i, k in enumerate(KS)}
OUT['gaps']['five'] = gap_report('five terms (no closures at all)', lambda z, n: SEMF5[idx[(z, n)]])
OUT['gaps']['seven'] = gap_report('five + valence shell', lambda z, n: SEMF7[idx[(z, n)]])
OUT['gaps']['six'] = gap_report('five + our layers', lambda z, n: SEMF6[idx[(z, n)]])
g5 = gaps(lambda z, n: SEMF5[idx[(z, n)]]); go = gaps(nu.binding); g7 = gaps(lambda z, n: SEMF7[idx[(z, n)]])
v5 = np.array([g5[k] for k in gk]); vo = np.array([go[k] for k in gk]); v7 = np.array([g7[k] for k in gk])
print(f'with the smooth part (the five terms\' own gap) taken off both: correlation of measured with ours {np.corrcoef(gmv - v5, vo - v5)[0, 1]:.3f}, '
      f'with five + valence {np.corrcoef(gmv - v5, v7 - v5)[0, 1]:.3f}')
at_cl = np.array([k[1] in (8, 14, 20, 28, 50, 82, 126) for k in gk])
print(f'at the seven closures only (n = {int(at_cl.sum())}): correlation measured with ours {np.corrcoef(gmv[at_cl], vo[at_cl])[0, 1]:.3f}, mean miss {np.abs(gmv - vo)[at_cl].mean():.2f}; '
      f'away from them (n = {int((~at_cl).sum())}): {np.corrcoef(gmv[~at_cl], vo[~at_cl])[0, 1]:.3f}, {np.abs(gmv - vo)[~at_cl].mean():.2f}; five terms away from them: {np.corrcoef(gmv[~at_cl], v5[~at_cl])[0, 1]:.3f}, {np.abs(gmv - v5)[~at_cl].mean():.2f}')
OUT['gaps']['residual_cor_ours'] = float(np.corrcoef(gmv - v5, vo - v5)[0, 1]); OUT['gaps']['residual_cor_seven'] = float(np.corrcoef(gmv - v5, v7 - v5)[0, 1])

# ------------------------------------------------------------------------------------------------ 2. the ledger: tests of how adjusted it is
head('2. THE LEDGER: what the table would take if the put-in numbers were free')
# Linear form before the rule: B = u HE4 + a (P(u)) + b + c1 push' + c2 layers' + c3 inner' + c4 odd' - c5 kind_bits      (' = less helium-4's own for each unit)


def pieces(Z, N):
    u = (Z + N) / 4
    f = lambda g: g(Z, N) - u * g(2, 2)
    return [nu.pairs(u), 1.0, -f(nu.push), -f(nu.layers), -f(nu.inner), -f(nu.odd), -nu.kind_bits(Z, N)]


Pc = np.array([pieces(*k) for k in KS])
base = As / 4 * nu.HE4
asis = np.array([PAIR0, -PAIR0, UNIT0, UNIT0 / 4, UNIT0 / 4, UNIT0, nu.BIT])
lab = ['pair', 'constant (pair x -1)', 'push', 'layers', 'inner', 'odd', 'bit of kind']
d0 = base + Pc @ asis - Y
print(f'as it is, before the rule, on the 2457: mean miss {np.abs(d0[FITSEL]).mean():.3f}')
cfree = np.linalg.lstsq(Pc[FITSEL], (Y - base)[FITSEL], rcond=None)[0]
d1 = base + Pc @ cfree - Y
print(f'all seven weights free (least squares on the 2457): mean miss {np.abs(d1[FITSEL]).mean():.3f}')
for l, a, b in zip(lab, asis, cfree):
    print(f'   {l:22s} as it is {a:9.4f}   free {b:9.4f}   ratio {b / a:6.3f}')
OUT['ledger_free'] = dict(asis=float(np.abs(d0[FITSEL]).mean()), free7=float(np.abs(d1[FITSEL]).mean()), weights=dict(zip(lab, map(float, cfree))))
print('one at a time (the other put-ins kept; PAIR and UNIT read again), mean miss on the 2457 before the rule:')
OUT['ledger_one'] = {}
for j, l in ((1, 'pairs left out'), (3, 'layers'), (4, 'inner'), (5, 'odd'), (6, 'bit of kind')):
    # free column j; tie pair/constant unless j == 1; tie push/layers/inner/odd to UNIT ratios otherwise
    ucol = Pc[:, 2] + Pc[:, 3] / 4 + Pc[:, 4] / 4 + Pc[:, 5]
    fixed = base + Pc[:, 6] * nu.BIT
    cols = [Pc[:, 0] - 1.0, ucol]
    if j == 1:
        cols = [Pc[:, 0], ucol, np.ones(len(KS))]
    elif j == 6:
        fixed = base
        cols.append(Pc[:, 6])
    else:
        cols.append(Pc[:, j])
    X = np.stack(cols, 1)
    cc = np.linalg.lstsq(X[FITSEL], (Y - fixed)[FITSEL], rcond=None)[0]
    dd = fixed + X @ cc - Y
    if j == 1:
        val, said = -cc[2] / cc[0], 'pairs left out (put in: 1)'
    elif j == 6:
        val, said = cc[2], f'MeV a bit (put in: {nu.BIT:.3f})'
    elif j == 5:
        val, said = 1 + cc[2] / cc[1], 'counts (put in: 1)'
    else:
        val, said = 0.25 + cc[2] / cc[1], 'counts a seat (put in: 1/4)'
    OUT['ledger_one'][l] = dict(value=float(val), mean=float(np.abs(dd[FITSEL]).mean()))
    print(f'   {l:16s} free: {val:8.4f} {said:32s} mean miss {np.abs(dd[FITSEL]).mean():.3f}')

# inner's range: which upper end does the table take?
print("inner's range (a kind between 8 and X pays double), PAIR and UNIT read again, whole table with the rule:")
import types
inner0 = nu.inner
OUT['inner_range'] = {}
for lo, hi in ((8, 8), (8, 20), (8, 28), (8, 50), (2, 28), (0, 28), (8, 82), (0, 400)):
    def inner_x(Z, N, lo=lo, hi=hi):
        t = 0.0
        for n in (Z, N):
            if lo < n < hi:
                s, f = nu._seats(n)
                t += 4 * f * (s - f) / s
        return t
    nu.inner = inner_x
    refit_ours()
    p = ours_all()
    OUT['inner_range'][f'{lo}-{hi}'] = stats(p)[0]
    print(f'   between {lo:2d} and {hi:3d}: mean miss {stats(p)[0]:.3f}   (PAIR {nu.PAIR:.3f}, UNIT {nu.UNIT:.4f})' + ('   <- no inner at all' if lo == hi else '') + ('   <- nucleus.py' if (lo, hi) == (8, 28) else ''))
nu.inner = inner0
nu.PAIR, nu.UNIT = PAIR0, UNIT0
nu._held.clear()

# the closures: which of the put-in ones does the table need?
print('closures taken out one at a time (PAIR, UNIT read again; whole table with the rule):')
OUT['closure_out'] = {}
for cl in (None, 6, 8, 14, 20, 28, 50, 82, 126):
    nu.CLOSURES = [x for x in CLOS0 if x != cl]
    refit_ours()
    p = ours_all()
    OUT['closure_out'][str(cl)] = stats(p)[0]
    print(f'   without {str(cl):5s}: mean miss {stats(p)[0]:.3f}')
print('other lists (PAIR, UNIT read again):')
for nm, L in (("the textbook's list 2, 8, 20, 28, 50, 82, 126, 184", [0, 2, 8, 20, 28, 50, 82, 126, 184, 258]),
              ('the series alone 2, 6, 14, 28, 50, 82, 126, 184 (no 8, no 20)', [0, 2, 6, 14, 28, 50, 82, 126, 184, 258]),
              ('doubled tetrahedra alone 2, 8, 20, 40, 70, 112, 168', [0, 2, 8, 20, 40, 70, 112, 168, 240]),
              ('no closures at all', [0, 10 ** 9])):
    nu.CLOSURES = L
    refit_ours()
    p = ours_all()
    OUT['closure_out'][nm] = stats(p)[0]
    print(f'   {nm:64s}: mean miss {stats(p)[0]:.3f}')
nu.CLOSURES = list(CLOS0)
nu.PAIR, nu.UNIT = PAIR0, UNIT0
nu._held.clear()

# out of sample: the two fitted numbers read from one half
print('the two fitted numbers read from a part, scored on the rest (before the rule):')
for nm, s in (('both counts even', (Zs % 2 == 0) & (Ns % 2 == 0)), ('A < 100', As < 100), ('A >= 100', As >= 100), ('random half', rng.random(len(KS)) < 0.5)):
    R = np.array([columns(*k) for k in KS])
    tr = s & FITSEL
    te = (~s) & FITSEL
    cc = np.linalg.lstsq(R[tr][:, 1:], (Y - R[:, 0])[tr], rcond=None)[0]
    dd = R[:, 0] + R[:, 1:] @ cc - Y
    print(f'   read from {nm:18s} (n = {int(tr.sum())}): PAIR {cc[0]:.3f}, UNIT {cc[1]:.4f}; mean miss there {np.abs(dd[tr]).mean():.3f}, on the rest {np.abs(dd[te]).mean():.3f}')

# ------------------------------------------------------------------------------------------------ 4. fit-free tests
head("4. WHAT IS OURS: fit-free tests against the measured table")
c5 = MODELS['textbook, five terms, Coulomb Z(Z-1), fitted on all 2540'][2]
c5b = MODELS['textbook, five terms, Coulomb Z(Z-1), fitted on the 2457'][2]
print(f'(a) the size of the (N - Z)^2 / A term. Ours, to second order: BIT (N-Z)^2 / (2 ln 2 A) = 10 B(d) (N-Z)^2 / A = {10 * nu.DEUTERON:.2f} MeV.')
print(f'    The textbook fit reads {c5[3]:.2f} (all 2540), {c5b[3]:.2f} (the 2457); Z^2 Coulomb: '
      f"{MODELS['textbook, five terms, Coulomb Z^2, fitted on all 2540'][2][3]:.2f}. Ratio ours / fitted: {10 * nu.DEUTERON / c5[3]:.3f}")
# with a surface part of the asymmetry the fitted volume coefficient moves a lot; show it, as the limit of this test
cs, ps = fit(lambda Z, N: semf_cols(Z, N) + [(N - Z) ** 2 / (Z + N) ** (4 / 3)], ALL)
print(f'    Limit of the test: with a surface part (N-Z)^2 / A^(4/3) added, the fitted coefficient becomes {cs[3]:.2f} (surface part {cs[5]:.2f}); mean miss {stats(ps)[0]:.3f}')
OUT['asym'] = dict(ours=10 * nu.DEUTERON, semf_all=float(c5[3]), semf_2457=float(c5b[3]), with_surface=float(cs[3]))
# the unshared square
cu, pu = fit(lambda Z, N: semf_cols(Z, N) + [-(N - Z) ** 2 / 2], ALL)
print(f"(a') the unshared square c (N-Z)^2 / 2 beside the textbook's five: c = {cu[5]:+.5f} MeV, mean miss {stats(pu)[0]:.3f} (five alone {stats(SEMF5)[0]:.3f}). "
      f'[write-up, beside ours: c = 0.0026, 1.73]')
OUT['unshared'] = dict(c=float(cu[5]), mean=stats(pu)[0])

print('\n(b) nickel-56 as the limit: the measured line N = Z, both even (whole fours)')
line = [(z, z) for z in range(2, 60, 2) if (z, z) in M]
print('    u   nucleus   B/A      B - u B(He-4)   last four worth less its unit   P(u)-1   ours: B - measured')
prev = None
best = max(line, key=lambda k: M[k] / (2 * k[0]))
OUT['nz_line'] = []
for (z, n_) in line:
    u = z // 2
    b = M[(z, n_)]
    ex = b - u * nu.HE4
    step = '' if prev is None else f'{ex - prev:8.2f}'
    pm1 = nu.pairs(u) - 1
    OUT['nz_line'].append(dict(u=u, Z=z, BA=b / (2 * z), excess=ex, pairs_less_one=pm1))
    print(f'   {u:3d}   Z = N = {z:2d}  {b / (2 * z):.4f}   {ex:9.2f}        {step:>8s}                   {pm1:6.1f}   {nu.binding(z, n_) - b:+6.2f}' + ('   <- top of B/A on the line' if (z, n_) == best else ''))
    prev = ex
print('    last four worth less its unit, u = 12..18: measured ' + ' '.join(f'{M[(2*u, 2*u)] - M[(2*u-2, 2*u-2)] - nu.HE4:.1f}' for u in range(12, 19)))
print('                                              ours     ' + ' '.join(f'{nu.binding(2*u, 2*u) - nu.binding(2*u-2, 2*u-2) - nu.HE4:.1f}' for u in range(12, 19)))
print('                                              five     ' + ' '.join(f'{SEMF5[idx[(2*u, 2*u)]] - SEMF5[idx[(2*u-2, 2*u-2)]] - nu.HE4:.1f}' for u in range(12, 19)))
print('                                              five + valence shell ' + ' '.join(f'{SEMF7[idx[(2*u, 2*u)]] - SEMF7[idx[(2*u-2, 2*u-2)]] - nu.HE4:.1f}' for u in range(12, 19)))
print(f'    top of B/A on N = Z: Z = {best[0]} (u = {best[0] // 2}); the measured line ends at Z = {line[-1][0]} in this file')
bestall = max(KS, key=lambda k: M[k] / (k[0] + k[1]))
print(f'    top of B/A on the whole table: Z = {bestall[0]}, N = {bestall[1]}: {M[bestall] / sum(bestall):.4f}; ours puts it at ', end='')
bo = max(KS, key=lambda k: nu.binding(*k) / (k[0] + k[1]))
print(f'Z = {bo[0]}, N = {bo[1]}: {nu.binding(*bo) / sum(bo):.4f}; five terms at ', end='')
b5 = KS[int(np.argmax(SEMF5 / As))]
print(f'Z = {b5[0]}, N = {b5[1]}: {SEMF5[idx[b5]] / sum(b5):.4f}')
OUT['top'] = dict(measured=list(map(int, bestall)), ours=list(map(int, bo)), five=list(map(int, b5)), nz_top=int(best[0]))
# excess against P(u) - 1, fit-free in shape: ratio and correlation
ex = np.array([d['excess'] for d in OUT['nz_line']]); pp = np.array([d['pairs_less_one'] for d in OUT['nz_line']]); uu = np.array([d['u'] for d in OUT['nz_line']])
for nm, x in (('P(u) - 1', pp), ('P(u)', pp + 1), ('u - 1', uu - 1.0), ('u (u-1) / 2', uu * (uu - 1) / 2)):
    s = (uu >= 2) & (uu <= 14)
    k = float((x[s] @ ex[s]) / (x[s] @ x[s]))
    res = ex[s] - k * x[s]
    print(f'    measured excess B - u B(He-4) for u = 2..14 as k x {nm:12s}: k = {k:6.3f} MeV, rms left {np.sqrt((res ** 2).mean()):6.2f} MeV')
print(f'    beryllium-8: measured B - 2 B(He-4) = {M[(4, 4)] - 2 * nu.HE4:+.3f} MeV (file value {MEXACT[(4, 4)] - 2 * nu.HE4:+.4f}); ours {nu.binding(4, 4) - 2 * nu.HE4:+.3f}')

print('\n(c) which neutron and proton numbers show a gap in the measured table (mean of 2B(n) - B(n-2) - B(n+2), both counts even)')
for kind in ('n', 'p'):
    g = gaps(Bm, kind, even_only=True)
    by = {}
    for (Z, N), v in g.items():
        by.setdefault(N if kind == 'n' else Z, []).append(v)
    top = sorted(((np.mean(v), a, len(v)) for a, v in by.items() if a <= 40 and len(v) >= 2), reverse=True)
    print(f'    {"neutrons" if kind == "n" else "protons "} up to 40, largest first: ' + '  '.join(f'{a}: {m:.1f} ({n})' for m, a, n in top[:9]))
    line_ = '      in order: ' + ' '.join(f'{a}:{np.mean(by[a]):.1f}' for a in sorted(by) if a <= 40)
    print(line_)
    OUT[f'gaps_light_{kind}'] = {int(a): float(np.mean(by[a])) for a in sorted(by) if a <= 40}
    big = sorted(((np.mean(v), a, len(v)) for a, v in by.items() if a > 40 and len(v) >= 3), reverse=True)
    print('      above 40, largest first: ' + '  '.join(f'{a}: {m:.1f} ({n})' for m, a, n in big[:8]))

print('\n(d) the series: 2 [C(m,3) + m - 1] for m = 2..10 = ' + ', '.join(str(2 * (math.comb(m, 3) + m - 1)) for m in range(2, 11)))
print('    (n^3 + 5n)/3 for n = 1..9                 = ' + ', '.join(str((n ** 3 + 5 * n) // 3) for n in range(1, 10)) + '   (identical with m = n + 1)')
print('    doubled tetrahedral numbers n(n+1)(n+2)/3  = ' + ', '.join(str(n * (n + 1) * (n + 2) // 3) for n in range(1, 9)))
print('    closure(n) = doubled tetrahedron(n-1) + 2n: ' + ', '.join(f'{(n - 1) * n * (n + 1) // 3}+{2 * n}' for n in range(1, 9)))

# ------------------------------------------------------------------------------------------------ 5. 184
head('5. THE LAYER AFTER 126: what the measured nuclei past 126 neutrons say')
P126 = Ns > 126
print(f'measured nuclei with N > 126: {int(P126.sum())}; N from {Ns[P126].min()} to {Ns[P126].max()}, Z from {Zs[P126].min()} to {Zs[P126].max()}; '
      f'median error of their bindings {np.nanmedian(e[P126]):.3f} MeV, max {np.nanmax(e[P126]):.3f}')
print('N of the heaviest measured: ' + ', '.join(f'N {n_}: {int((Ns == n_).sum())}' for n_ in range(150, Ns.max() + 1)))
RES = {}
ends = [150, 160, 164, 168, 172, 176, 180, 184, 188, 192, 196, 200, 210, 220, 240, 258, 300, 400, 10 ** 9]
print(f'\nend of the neutron layer after 126 (the proton layer after 82 kept ending at 126), PAIR and UNIT read again each time:')
print('   end      all: mean   past 126: mean  signed   rms    N 127-140  141-150  151-160 (mean miss)   PAIR    UNIT')


def neutron_end(E):
    """Only the NEUTRON layer after 126 ends at E; protons keep nucleus.py's list."""
    seats0 = nu._seats

    def layers_x(Z, N):
        (sz, fz) = seats0(Z)
        if N > 126:
            sn, fn = E - 126, N - 126
        else:
            sn, fn = seats0(N)
        xz = 4 * fz * (sz - fz) / sz ** 2
        xn = 4 * fn * (sn - fn) / sn ** 2
        return sz * xz + sn * xn - (sz + sn) / 2 * xz * xn
    return layers_x


layers0 = nu.layers
for E in ends:
    if E <= Ns.max():
        continue
    nu.layers = neutron_end(E)
    refit_ours()
    p = ours_all()
    RES[E] = p
    a, r_, g, _ = stats(p, P126)
    sub = [stats(p, (Ns >= lo) & (Ns <= hi))[0] for lo, hi in ((127, 140), (141, 150), (151, 160))]
    tag = '  <- nucleus.py' if E == 184 else '  <- next of the series' if E == 258 else '  <- no end' if E == 10 ** 9 else ''
    print(f'   {("none" if E == 10 ** 9 else str(E)):>5s}   {stats(p)[0]:.3f}       {a:.3f}       {g:+.3f}   {r_:.3f}     {sub[0]:.2f}     {sub[1]:.2f}     {sub[2]:.2f}                {nu.PAIR:.3f}  {nu.UNIT:.4f}{tag}')
OUT['end_scan'] = {str(E): dict(all=stats(p)[0], past126=stats(p, P126)[0], signed=stats(p, P126)[2]) for E, p in RES.items()}
nu.layers = layers0
nu.PAIR, nu.UNIT = PAIR0, UNIT0
nu._held.clear()

# the write-up's numbers were made with the list changed for both kinds; redo that way as a check
print('\nthe same with the list itself changed, as the write-up did (the proton layer after 126 does not come into play: Z <= 110):')
for nm, L in (('184', CLOS0), ('258', [x for x in CLOS0 if x != 184]), ('none', [x for x in CLOS0 if x < 184] + [10 ** 9])):
    nu.CLOSURES = L
    refit_ours()
    p = ours_all()
    print(f'   end {nm:5s}: all {stats(p)[0]:.3f}, past 126 neutrons {stats(p, P126)[0]:.3f}      [write-up: 1.686/2.45, 1.711/2.89, 2.073/4.49]')
nu.CLOSURES = list(CLOS0)
nu.PAIR, nu.UNIT = PAIR0, UNIT0
nu._held.clear()

# errors by bootstrap over the nuclei past 126 (paired)
print('\npaired bootstrap over the nuclei past 126 neutrons (4000 draws): difference of mean miss')
ii = np.where(P126)[0]
OUT['bootstrap'] = {}
for a_, b_ in ((258, 184), (10 ** 9, 184), (200, 184), (220, 184), (172, 184), (10 ** 9, 258)):
    if a_ not in RES or b_ not in RES:
        continue
    da = np.abs(RES[a_][ii] - Y[ii]) - np.abs(RES[b_][ii] - Y[ii])
    bs = np.array([da[rng.integers(0, len(ii), len(ii))].mean() for _ in range(4000)])
    # nuclei are not independent: block by element as a harder test
    zz = Zs[ii]; uz = np.unique(zz)
    bz = []
    for _ in range(2000):
        pick = rng.choice(uz, len(uz))
        bz.append(np.concatenate([da[zz == z] for z in pick]).mean())
    na = 'none' if a_ == 10 ** 9 else a_
    OUT['bootstrap'][f'{na}-{b_}'] = dict(diff=float(da.mean()), se=float(bs.std()), se_by_element=float(np.std(bz)))
    print(f'   end {na} less end {b_}: {da.mean():+.3f} MeV, standard error {bs.std():.3f} (nuclei drawn singly), {np.std(bz):.3f} (whole elements drawn)')

# is it a closure or a curvature? free the neutron layer's cost past 126: s x  ->  w1 f + w2 f^2
print('\nclosure or curvature? the neutron layer past 126 as a free parabola in f = N - 126 (cost = a f - b f^2; a closure at E is a/b = E - 126):')
nu.layers = neutron_end(184)
R = np.array([columns(*k) for k in KS])
nu.layers = layers0
f = np.where(Ns > 126, Ns - 126.0, 0.0)
# take the neutron layer's own part out of the count column for N > 126 and put a free parabola in (the closing-together part is kept as with 184)
X = np.stack([R[:, 1], R[:, 2], -f, f * f], 1)
# remove the s x part for N>126 from column 2: s x = 4 f (58 - f)/58 ; in counts column it enters as -LAYER * that
sx = np.where(Ns > 126, 4 * f * (58 - f) / 58, 0.0)
X[:, 1] = R[:, 2] + nu.LAYER * sx
cc = np.linalg.lstsq(X[FITSEL], (Y - R[:, 0])[FITSEL], rcond=None)[0]
dd = R[:, 0] + X @ cc - Y
a_, b_ = cc[2], cc[3]
print(f'   PAIR {cc[0]:.3f}, UNIT {cc[1]:.4f}, a = {a_:.4f} MeV a neutron, b = {b_:.5f} MeV; the parabola comes back to zero at f = a/b = {a_ / b_:.1f}, that is N = {126 + a_ / b_:.1f}')
print(f'   mean miss before the rule: all (2457) {np.abs(dd[FITSEL]).mean():.3f}, past 126 {np.abs(dd[P126]).mean():.3f};  with 184 put in: {np.abs((R[:, 0] + R[:, 1] * PAIR0 + R[:, 2] * UNIT0 - Y)[P126]).mean():.3f}')
# bootstrap the zero by elements
zs_ = []
iF = np.where(FITSEL)[0]
for _ in range(1000):
    pick = rng.integers(0, len(iF), len(iF))
    c2 = np.linalg.lstsq(X[iF][pick], (Y - R[:, 0])[iF][pick], rcond=None)[0]
    zs_.append(126 + c2[2] / c2[3] if c2[3] > 0 else np.inf)
zs_ = np.array(zs_)
fin = zs_[np.isfinite(zs_)]
print(f'   bootstrap (1000 draws of the 2457): the zero lies at N = {np.median(fin):.0f}, 16th to 84th hundredth {np.percentile(fin, 16):.0f} to {np.percentile(fin, 84):.0f}, 2.5th to 97.5th {np.percentile(fin, 2.5):.0f} to {np.percentile(fin, 97.5):.0f}; no zero in {int((~np.isfinite(zs_)).sum())} draws')
OUT['parabola'] = dict(a=float(a_), b=float(b_), zero=float(126 + a_ / b_), lo16=float(np.percentile(fin, 16)), hi84=float(np.percentile(fin, 84)),
                       lo2=float(np.percentile(fin, 2.5)), hi97=float(np.percentile(fin, 97.5)))
# the same question to the textbook: five terms + valence with and without 184 in the list
for nm, L in (('with 184', [2, 8, 20, 28, 50, 82, 126, 184]), ('without 184', [2, 8, 20, 28, 50, 82, 126])):
    MAGIC[:] = L
    c, p = fit(lambda Z, N: semf_cols(Z, N) + shell_cols_valence(Z, N), ALL)
    print(f'   textbook + valence shell, list {nm:12s}: all {stats(p)[0]:.3f}, past 126 neutrons {stats(p, P126)[0]:.3f}')
    OUT.setdefault('semf_184', {})[nm] = dict(all=stats(p)[0], past126=stats(p, P126)[0])
MAGIC[:] = [2, 8, 20, 28, 50, 82, 126, 184]
print(f'   five terms alone, past 126 neutrons: {stats(SEMF5, P126)[0]:.3f}; five + our layers: {stats(SEMF6, P126)[0]:.3f}')

# what would decide it: the formula run out, both ways
print('\nwhat the two endings say where nothing is measured (formula run out; a guide to what to measure):')
print('   two-neutron gap 2B(N) - B(N-2) - B(N+2) at N = 184, and alpha energy Q = B(Z-2, N-2) + B(He-4) - B(Z, N) at N = 184 and 186')
for nm, L in (('end 184', CLOS0), ('end 258', [x for x in CLOS0 if x != 184]), ('no end', [x for x in CLOS0 if x < 184] + [10 ** 9])):
    nu.CLOSURES = L
    refit_ours()
    nu._held.clear()
    line = f'   {nm:8s}'
    for Z in (110, 114, 120):
        g184 = 2 * nu.binding(Z, 184) - nu.binding(Z, 182) - nu.binding(Z, 186)
        g176 = 2 * nu.binding(Z, 176) - nu.binding(Z, 174) - nu.binding(Z, 178)
        qa = lambda z, n: nu.binding(z - 2, n - 2) + nu.HE4 - nu.binding(z, n)
        line += f' | Z {Z}: gap(184) {g184:5.2f}, gap(176) {g176:5.2f}, Q_a(184) {qa(Z, 184):5.2f}, Q_a(186) {qa(Z, 186):5.2f}'
        OUT.setdefault('island', {}).setdefault(nm, {})[Z] = dict(gap184=g184, gap176=g176, qa184=qa(Z, 184), qa186=qa(Z, 186))
    print(line)
nu.CLOSURES = list(CLOS0)
nu.PAIR, nu.UNIT = PAIR0, UNIT0
nu._held.clear()
nu._held.clear()
print('   the measured two-neutron gaps at the closures, for scale: ' + ', '.join(f'{a}: {OUT["gaps"]["measured"]["at"][a]:.1f}' for a in (50, 82, 126)) + f'; elsewhere {OUT["gaps"]["measured"]["elsewhere"]:.1f} MeV')

# ------------------------------------------------------------------------------------------------ 5b. alpha energies past the last measured mass
head('5b. ALPHA ENERGIES IN THE FILE PAST THE LAST MEASURED MASS (column qa; N 161 and up)')
# The file gives an alpha energy for nuclides whose mass is an evaluators' estimate. Whether a given qa is measured the file does not
# say (me_systematics flags the mass). Kept here: rows with an error on qa under 0.1 MeV, as the likelier measured ones. A guide.
QA = {}
for r in rows:
    try:
        Z, N = int(r['z']), int(r['n'])
        q, uq = float(r['qa']) / 1000, float(r['unc_qa']) / 1000
    except ValueError:
        continue
    if N > 126 and Z >= 84:
        QA[(Z, N)] = (q, uq, r['me_systematics'].strip())
far = sorted(k for k, v in QA.items() if k[1] >= 161)
print(f'rows with qa and N >= 161: {len(far)}; error under 0.1 MeV: {sum(1 for k in far if QA[k][1] < 0.1)}; N up to {max(k[1] for k in far)}; '
      f'mass flagged as estimate: {sum(1 for k in far if QA[k][2] == "Y")}')
sets = {'N 127-160, mass measured (both ends)': [k for k in QA if k[1] <= 160 and k in M and (k[0] - 2, k[1] - 2) in M],
        'N 161-177, qa error < 0.1': [k for k in far if QA[k][1] < 0.1], 'N 161-177, all rows': far,
        'N 170-177, qa error < 0.1': [k for k in far if QA[k][1] < 0.1 and k[1] >= 170]}
OUT['qa'] = {}
for nm, L in (('end 184', CLOS0), ('end 258', [x for x in CLOS0 if x != 184]), ('no end', [x for x in CLOS0 if x < 184] + [10 ** 9])):
    nu.CLOSURES = L
    refit_ours()
    nu._held.clear()
    line = f'   {nm:8s}'
    for sn, ks in sets.items():
        d = np.array([nu.binding(z - 2, n - 2) + nu.HE4 - nu.binding(z, n) - QA[(z, n)][0] for z, n in ks])
        OUT['qa'].setdefault(nm, {})[sn] = dict(n=len(ks), mean=float(np.abs(d).mean()), signed=float(d.mean()))
        line += f' | {sn} (n = {len(ks)}): mean miss {np.abs(d).mean():.2f}, signed {d.mean():+.2f}'
    print(line)
    if nm == 'end 184':
        keep = {}
    for z, n in sets['N 170-177, qa error < 0.1']:
        keep.setdefault((z, n), []).append(nu.binding(z - 2, n - 2) + nu.HE4 - nu.binding(z, n))
print('   nuclide by nuclide, N 170 and up (qa in the file +- its error | ours with end 184, end 258, no end):')
for (z, n), v in sorted(keep.items()):
    print(f'      Z {z} N {n}: {QA[(z, n)][0]:6.2f} +- {QA[(z, n)][1]:.2f} | ' + '  '.join(f'{x:6.2f}' for x in v))
nu.CLOSURES = list(CLOS0)
nu.PAIR, nu.UNIT = PAIR0, UNIT0
nu._held.clear()

head('5c. THE SAME ALPHA ENERGIES: scan of the end, and the yardsticks')
T42 = sets['N 161-177, qa error < 0.1']; T20 = sets['N 170-177, qa error < 0.1']
T288 = sets['N 127-160, mass measured (both ends)']
print('   end of the neutron layer after 126 (PAIR, UNIT read again from the masses each time; the alpha energies are not fitted)')
print('   end     N 161-177 (42): mean miss  signed     N 170-177 (20): mean miss  signed     slope of the miss with N over the 42 (MeV a neutron)')
OUT['qa_scan'] = {}
for E in (178, 180, 182, 184, 186, 188, 190, 192, 196, 200, 210, 220, 258):
    nu.layers = neutron_end(E)
    refit_ours()
    nu._held.clear()
    d = {k: nu.binding(k[0] - 2, k[1] - 2) + nu.HE4 - nu.binding(*k) - QA[k][0] for k in T42}
    d42 = np.array([d[k] for k in T42]); d20 = np.array([d[k] for k in T20])
    sl = np.polyfit([k[1] for k in T42], d42, 1)[0]
    OUT['qa_scan'][str(E)] = dict(mean42=float(np.abs(d42).mean()), signed42=float(d42.mean()), mean20=float(np.abs(d20).mean()), signed20=float(d20.mean()), slope=float(sl))
    print(f'   {E:4d}        {np.abs(d42).mean():.3f}     {d42.mean():+.3f}              {np.abs(d20).mean():.3f}     {d20.mean():+.3f}             {sl:+.4f}')
nu.layers = layers0
nu.PAIR, nu.UNIT = PAIR0, UNIT0
nu._held.clear()


def model_B(c, colfun):
    return lambda Z, N: float(np.dot(colfun(Z, N), c))


print('   the yardsticks on the same alpha energies (coefficients as fitted on the 2540 masses):')
for nm, L, cf in (('five terms', None, lambda Z, N: semf_cols(Z, N)),
                  ('five + valence shell, list with 184', [2, 8, 20, 28, 50, 82, 126, 184], lambda Z, N: semf_cols(Z, N) + shell_cols_valence(Z, N)),
                  ('five + valence shell, list without 184', [2, 8, 20, 28, 50, 82, 126], lambda Z, N: semf_cols(Z, N) + shell_cols_valence(Z, N)),
                  ('five + our layers (end 184)', None, lambda Z, N: semf_cols(Z, N) + shell_cols_ourlayers(Z, N))):
    if L:
        MAGIC[:] = L
    c, _ = fit(cf, ALL)
    B = model_B(c, cf)
    line = f'      {nm:40s}'
    for tn, T in (('N 127-160', T288), ('N 161-177', T42), ('N 170-177', T20)):
        d = np.array([B(z - 2, n - 2) + nu.HE4 - B(z, n) - QA[(z, n)][0] for z, n in T])
        line += f' | {tn}: mean miss {np.abs(d).mean():.2f}, signed {d.mean():+.2f}'
        OUT.setdefault('qa_yard', {}).setdefault(nm, {})[tn] = dict(mean=float(np.abs(d).mean()), signed=float(d.mean()))
    print(line)
MAGIC[:] = [2, 8, 20, 28, 50, 82, 126, 184]
print('   the measured alpha energies along Z = 114 and 116, N 171..177, fall by ' +
      f"{(QA[(114, 171)][0] - QA[(114, 176)][0]) / 5:.3f} and {(QA[(116, 174)][0] - QA[(116, 177)][0]) / 3:.3f} MeV a neutron")

json.dump(OUT, open(os.path.join(os.path.dirname(os.path.abspath(__file__)), 'results.json'), 'w'), indent=1, default=float)
print('\ndone; results.json written')
