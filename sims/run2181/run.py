"""run2181: the measured gamma transitions (IAEA) as tables, and two readings of a nuclear gamma against them.
Part A (measured): coverage by multipolarity; first 2+ energies, B(E2; 2+_1 -> 0+_1), R42 of even-even nuclei at and
away from closures; 0+ -> 0+ rows; shares of E1, M1, E2 by A; mirror pairs; E1 strengths in N = Z nuclei.
Part B (structure, five places, exact): the occupation vector n_k = sum <a, P_k>; one-mover steps between sets of
nucleon roots, orbit by orbit, under reading I (only proton roots shed: the charge direction) and reading II (the
places' own directions: every nucleon root); pairing and the least pair-breaking step.
Labels: the tick's frame (CRY-1885), standard order, five places (20 nucleon roots).  Exact integers / Fractions on
the structure side; floats only for measured values (medians, ratios).  Nothing fitted; nothing fetched.
Objects, the group, the thresholds: run 2174's own code (its sections 0 to 3 executed unchanged, output muted).
Run: PYTHONPATH=. .venv/bin/python sims/run2181/run.py > sims/run2181/out.txt
"""
import sys, os, io, json, itertools, collections, contextlib, math, time, csv, re, statistics
sys.dont_write_bytecode = True
from fractions import Fraction as Fr
HERE = os.path.dirname(os.path.abspath(__file__)); ROOT = os.path.dirname(os.path.dirname(HERE))
sys.path.insert(0, ROOT)
T0 = time.time()
SRC = open(os.path.join(ROOT, 'sims/run2174/run.py')).read()
MARK = '# ================================================================ 4. the structure side'
assert MARK in SRC
with contextlib.redirect_stdout(io.StringIO()):
    exec(compile(SRC.split(MARK)[0], 'run2174_prefix', 'exec'))
assert not FAILS
RES = {}; FAILS = []
import numpy as np
C = collections.Counter
def check(key, cond, detail=''):
    print(('OK   ' if cond else 'FAIL ') + key + ((' | ' + str(detail)) if detail != '' else ''), flush=True)
    RES[key] = {'ok': bool(cond), 'detail': str(detail)}
    if not cond: FAILS.append(key)
def say(*a): print(*a, flush=True)
def fs(x):
    x = Fr(x); return str(x.numerator) if x.denominator == 1 else f'{x.numerator}/{x.denominator}'
def med(v): return statistics.median(v) if v else float('nan')
def qs(v):
    v = sorted(v)
    if not v: return (float('nan'),) * 3
    q = lambda p: v[min(len(v) - 1, int(p * len(v)))]
    return (q(0.25), statistics.median(v), q(0.75))
MAGIC = (2, 8, 20, 28, 50, 82, 126)

# ================================================================ A0. load
say('== A0. the files')
GAM = list(csv.DictReader(open(os.path.join(ROOT, 'registry/data/iaea_gammas.csv'))))
LEV = collections.defaultdict(list)
for row in csv.DictReader(open(os.path.join(ROOT, 'registry/data/iaea_levels.csv'))):
    LEV[(int(row['z']), int(row['n']))].append(row)
SYMB = {}
for r in GAM: SYMB[(int(r['z']), int(r['n']))] = r['symbol']
for k, v in LEV.items(): SYMB.setdefault(k, v[0]['symbol'])
def NM(k): return '%s-%d' % (SYMB.get(k, '?'), k[0] + k[1])
for r in GAM:
    r['k'] = (int(r['z']), int(r['n'])); r['A'] = r['k'][0] + r['k'][1]
gnuc = {r['k'] for r in GAM}
say('   gamma rows with no end level index: %d' % sum(1 for r in GAM if not r['end_level_idx'].strip()))
say('   gamma rows: %d, nuclides %d | levels rows: %d, nuclides %d' % (len(GAM), len(gnuc), sum(len(v) for v in LEV.values()), len(LEV)))
say('   rows with: a multipolarity %d | a mixing ratio %d | B(E2) %d | B(M1) %d | B(E1) %d | B(M2) %d (Weisskopf units; the uncertainty columns of the strengths are empty in the file)' % (
    sum(1 for r in GAM if r['multipolarity'].strip()), sum(1 for r in GAM if r['mixing_ratio'].strip()),
    *(sum(1 for r in GAM if r[c].strip()) for c in ('b_e2', 'b_m1', 'b_e1', 'b_m2'))))
check('A0 the counts the brief gives: 299,105 rows, 2,288 nuclides, 13,059 B(E2), 7,250 B(M1), 5,238 B(E1); levels 194,983 rows, 3,384 nuclides',
      len(GAM) == 299105 and len(gnuc) == 2288 and sum(1 for r in GAM if r['b_e2'].strip()) == 13059 and sum(1 for r in GAM if r['b_m1'].strip()) == 7250
      and sum(1 for r in GAM if r['b_e1'].strip()) == 5238 and sum(len(v) for v in LEV.values()) == 194983 and len(LEV) == 3384,
      (len(GAM), len(gnuc), sum(len(v) for v in LEV.values()), len(LEV)))
def EI(r): return int(r['end_level_idx']) if r['end_level_idx'].strip() else -1
def firm(s): return s.strip() != '' and '(' not in s and '[' not in s
def cleanj(s): return s.replace('(', '').replace(')', '').strip()
def single(s): return re.fullmatch(r'\d+(/2)?[+-]', cleanj(s)) is not None
# level order by J-parity inside a nuclide: among levels with no energy shift, sorted by energy
ORD = {}; ORDF = {}; LROW = {}
for k, rows in LEV.items():
    rr = sorted([r for r in rows if r['energy_shift'] == '' and fl(r['energy']) is not None], key=lambda r: fl(r['energy']))
    cl = C(); cf = C()
    for r in rr:
        i = int(r['idx']); LROW[(k, i)] = r
        if single(r['jp']):
            j = cleanj(r['jp']); cl[j] += 1; ORD[(k, i)] = (j, cl[j])          # order counting tentative assignments too
            if firm(r['jp']): cf[j] += 1; ORDF[(k, i)] = (j, cf[j])            # order among firm assignments only

# ================================================================ A1. coverage
say('\n== A1. coverage by multipolarity')
def mclass(s):
    """class of a multipolarity label, brackets removed: 'E1', 'M1', 'E2', 'M1+E2', other single, other mixture, either-or, D/Q (no character)"""
    t = re.sub(r'[()\[\]]', '', s).strip()
    if not t: return ''
    if ' ' in t: return 'either-or'
    comp = sorted(set(re.findall(r'[EM]\d|[DQO]', t)))
    if any(c in 'DQO' for c in comp): return 'D/Q only'
    if len(comp) == 1: return comp[0]
    if comp == ['E2', 'M1']: return 'M1+E2'
    if 'E0' in comp: return 'with E0'
    return 'other mixture'
for r in GAM: r['mc'] = mclass(r['multipolarity']); r['firm'] = firm(r['multipolarity'])
ABINS = [('A<=16', 1, 16), ('17..60', 17, 60), ('61..150', 61, 150), ('>150', 151, 400)]
def abin(A): return next(n for n, lo, hi in ABINS if lo <= A <= hi)
order = ['E1', 'M1', 'E2', 'M1+E2', 'E0', 'with E0', 'E3', 'M2', 'M3', 'E4', 'M4', 'E5', 'other mixture', 'either-or', 'D/Q only']
tf = C(r['mc'] for r in GAM if r['firm']); ta = C(r['mc'] for r in GAM if r['mc'])
nf = collections.defaultdict(set); na = collections.defaultdict(set)
for r in GAM:
    if r['mc']:
        na[r['mc']].add(r['k'])
        if r['firm']: nf[r['mc']].add(r['k'])
say('   class            firm: transitions  nuclides | firm or tentative: transitions  nuclides')
for c in order + sorted(set(ta) - set(order)):
    say('   %-14s  %8d  %5d   |   %8d  %5d' % (c, tf[c], len(nf[c]), ta[c], len(na[c])))
say('   all             %8d  %5d   |   %8d  %5d   (of %d rows; %d rows carry no multipolarity)' % (sum(tf.values()), len({r['k'] for r in GAM if r['firm']}), sum(ta.values()),
    len({r['k'] for r in GAM if r['mc']}), len(GAM), len(GAM) - sum(ta.values())))
say('   by A (firm labels): bin | rows | nuclides | with any label | firm | E1 M1 E2 M1+E2 (firm)')
RES['A1_by_A'] = {}
for nme, lo, hi in ABINS:
    rows = [r for r in GAM if lo <= r['A'] <= hi]; f = C(r['mc'] for r in rows if r['firm'])
    say('   %-8s %7d %5d %7d %7d | %6d %6d %6d %6d' % (nme, len(rows), len({r['k'] for r in rows}), sum(1 for r in rows if r['mc']), sum(f.values()), f['E1'], f['M1'], f['E2'], f['M1+E2']))
    RES['A1_by_A'][nme] = dict(rows=len(rows), firm=sum(f.values()), **{c: f[c] for c in ('E1', 'M1', 'E2', 'M1+E2')})
RES['A1_firm'] = dict(tf); RES['A1_all'] = dict(ta)

# even-even: first 2+, first 4+, B(E2; 2+_1 -> 0+_1)
say('\n   even-even nuclei: E(2+_1), E(4+_1), R42, B(E2; 2+_1 -> 0+_1) in Weisskopf units')
GBY = collections.defaultdict(list)
for r in GAM: GBY[(r['k'], int(r['start_level_idx']))].append(r)
EE = {}
for k, rows in LEV.items():
    Z, Nn = k
    if Z % 2 or Nn % 2 or Z == 0 or Nn == 0: continue
    rr = sorted([r for r in rows if r['energy_shift'] == '' and fl(r['energy']) is not None], key=lambda r: fl(r['energy']))
    if not rr or cleanj(rr[0]['jp']) != '0+' or fl(rr[0]['energy']) != 0: continue
    f2 = next((r for r in rr if cleanj(r['jp']) == '2+' and fl(r['energy']) > 0), None)
    f4 = next((r for r in rr if cleanj(r['jp']) == '4+' and fl(r['energy']) > 0), None)
    if f2 is None: continue
    be2 = None
    for g in GBY.get((k, int(f2['idx'])), []):
        if EI(g) == int(rr[0]['idx']) and g['b_e2'].strip(): be2 = fl(g['b_e2'])
    EE[k] = dict(e2=fl(f2['energy']), firm2=firm(f2['jp']), e4=fl(f4['energy']) if f4 else None, firm4=firm(f4['jp']) if f4 else None, be2=be2,
                 first_excited_is_2=(len(rr) > 1 and rr[1] is f2))
    EE[k]['r42'] = EE[k]['e4'] / EE[k]['e2'] if f4 else None
def dist(x): return min(abs(x - m) for m in MAGIC)
def cat(k):
    mz, mn = k[0] in MAGIC, k[1] in MAGIC
    if mz and mn: return 'doubly magic'
    if mz or mn: return 'one magic'
    if dist(k[0]) >= 4 and dist(k[1]) >= 4: return 'mid-shell (Z and N both 4 or more from a closure)'
    return 'near (neither magic, one within 2)'
say('   even-even nuclides in the levels file with a 0+ ground state and a 2+ level: %d (2+ firm: %d); with a 4+: %d; with B(E2; 2+_1 -> 0+_1): %d; the 2+ is the first excited level in %d' % (
    len(EE), sum(1 for v in EE.values() if v['firm2']), sum(1 for v in EE.values() if v['e4']), sum(1 for v in EE.values() if v['be2'] is not None), sum(1 for v in EE.values() if v['first_excited_is_2'])))
say('   class                                              | nuclides | E(2+_1) keV: quartile, median, quartile | n with B(E2) | B(E2) W.u.: q, median, q | n with 4+ | R42: q, median, q')
RES['A1_ee'] = {}
for c in ['doubly magic', 'one magic', 'near (neither magic, one within 2)', 'mid-shell (Z and N both 4 or more from a closure)']:
    ks = [k for k in EE if cat(k) == c]
    e = [EE[k]['e2'] for k in ks]; b = [EE[k]['be2'] for k in ks if EE[k]['be2'] is not None]; r = [EE[k]['r42'] for k in ks if EE[k]['r42']]
    say('   %-50s | %4d | %7.0f %7.0f %7.0f | %4d | %6.1f %6.1f %6.1f | %4d | %5.2f %5.2f %5.2f' % (c, len(ks), *qs(e), len(b), *qs(b), len(r), *qs(r)))
    RES['A1_ee'][c] = dict(n=len(ks), e2=qs(e), n_be2=len(b), be2=qs(b), n_r42=len(r), r42=qs(r))
# the pattern, counted along chains: is E(2+) at a magic N higher than at N - 2 and N + 2 (same Z), and B(E2) lower?
cnt = C()
for k in EE:
    for ax in (0, 1):
        if k[ax] not in MAGIC: continue
        for d in (-2, 2):
            k2 = (k[0] + d, k[1]) if ax == 0 else (k[0], k[1] + d)
            if k2 not in EE: continue
            cnt['E pairs'] += 1; cnt['E higher at closure'] += EE[k]['e2'] > EE[k2]['e2']
            if EE[k]['be2'] is not None and EE[k2]['be2'] is not None:
                cnt['B pairs'] += 1; cnt['B lower at closure'] += EE[k]['be2'] < EE[k2]['be2']
            if EE[k]['r42'] and EE[k2]['r42']:
                cnt['R pairs'] += 1; cnt['R42 lower at closure'] += EE[k]['r42'] < EE[k2]['r42']
say('   along a chain (same Z or same N), a magic number against its neighbour two away: E(2+_1) higher at the closure in %d of %d; B(E2) lower in %d of %d; R42 lower in %d of %d' % (
    cnt['E higher at closure'], cnt['E pairs'], cnt['B lower at closure'], cnt['B pairs'], cnt['R42 lower at closure'], cnt['R pairs']))
RES['A1_chain'] = dict(cnt)
r42 = [v['r42'] for v in EE.values() if v['r42']]
say('   R42 over all %d: below 1.6: %d | 1.6 to 2.4 (vibrator 2): %d | 2.4 to 3.0: %d | above 3.0 (rotor 10/3): %d | above 3.34: %d' % (len(r42), sum(1 for x in r42 if x < 1.6), sum(1 for x in r42 if 1.6 <= x < 2.4),
    sum(1 for x in r42 if 2.4 <= x < 3.0), sum(1 for x in r42 if x >= 3.0), sum(1 for x in r42 if x > 3.34)))
dm = sorted([k for k in EE if cat(k) == 'doubly magic'], key=lambda k: k[0] + k[1])
say('   doubly magic: ' + '; '.join('%s %.0f keV%s' % (NM(k), EE[k]['e2'], (', B(E2) %.3g' % EE[k]['be2']) if EE[k]['be2'] is not None else '') for k in dm))
top = sorted(EE, key=lambda k: -EE[k]['e2'])[:12]
say('   the twelve highest E(2+_1): ' + '; '.join('%s %.0f' % (NM(k), EE[k]['e2']) for k in top))
say('   the table over the chart (Z, N, nuclide, E(2+_1) keV [t = tentative J], E(4+_1), R42, B(E2) W.u., class):')
for k in sorted(EE):
    v = EE[k]
    say('   %3d %3d %-7s %8.1f%s %9s %5s %8s  %s' % (k[0], k[1], NM(k), v['e2'], ' ' if v['firm2'] else 't', ('%.1f' % v['e4']) if v['e4'] else '-', ('%.2f' % v['r42']) if v['r42'] else '-',
        ('%.3g' % v['be2']) if v['be2'] is not None else '-', cat(k).split(' (')[0]))
RES['A1_table'] = {NM(k): dict(Z=k[0], N=k[1], **{a: v[a] for a in ('e2', 'e4', 'r42', 'be2', 'firm2')}) for k, v in EE.items()}

# ================================================================ A2. selection facts
say('\n== A2a. 0+ -> 0+ rows')
z0f = [r for r in GAM if r['start_level_jp'].strip() == '0+' and r['end_level_jp'].strip() == '0+']
z0a = [r for r in GAM if cleanj(r['start_level_jp']) == '0+' and cleanj(r['end_level_jp']) == '0+']
say('   rows with both J-parities firm 0+: %d in %d nuclides; by multipolarity label: %s' % (len(z0f), len({r['k'] for r in z0f}), dict(C(r['multipolarity'].strip() or 'none' for r in z0f))))
say('   with tentative 0+ counted too: %d; labels: %s' % (len(z0a), dict(C(r['multipolarity'].strip() or 'none' for r in z0a))))
say('   of the firm ones: with a gamma energy %d, with a relative intensity %d, with a conversion coefficient %d, with any B value %d' % (sum(1 for r in z0f if r['energy'].strip()),
    sum(1 for r in z0f if r['relative_intensity'].strip()), sum(1 for r in z0f if r['tot_conv_coeff'].strip()), sum(1 for r in z0f if any(r[c].strip() for c in ('b_e1', 'b_e2', 'b_m1', 'b_m2')))))
notE0 = [r for r in z0f if r['multipolarity'].strip() not in ('E0', '(E0)', '')]
say('   firm 0+ -> 0+ rows whose label is not E0 and not empty: %d: %s' % (len(notE0), [(NM(r['k']), r['start_level_energy'], r['end_level_energy'], r['multipolarity']) for r in notE0][:12]))
unl = [r for r in z0f if r['multipolarity'].strip() == '' and r['relative_intensity'].strip()]
say('   firm 0+ -> 0+ rows with no label but with a gamma intensity: %d: %s' % (len(unl), [(NM(r['k']), r['start_level_energy'], r['end_level_energy'], r['energy'], r['relative_intensity']) for r in unl][:12]))
RES['A2a'] = dict(firm=len(z0f), loose=len(z0a), labels=dict(C(r['multipolarity'].strip() or 'none' for r in z0f)), not_E0=len(notE0), unlabelled_with_intensity=len(unl))
# J = 1/2 -> 1/2 cannot be E2; 0 -> J only by multipole J: count violations among firm rows as a check of the table's own consistency
def Jp(s):
    m = re.fullmatch(r'(\d+)(/2)?([+-])', s.strip())
    return (Fr(int(m.group(1)), 2 if m.group(2) else 1), m.group(3)) if m else None
viol = C(); tot = C()
for r in GAM:
    if not r['firm'] or r['mc'] not in ('E1', 'M1', 'E2'): continue
    a, b = Jp(r['start_level_jp']), Jp(r['end_level_jp'])
    if a is None or b is None: continue
    L = int(r['mc'][1]); par = (a[1] != b[1]); want = (L % 2 == 1) if r['mc'][0] == 'E' else (L % 2 == 0)
    tot[r['mc']] += 1
    if not (abs(a[0] - b[0]) <= L <= a[0] + b[0]): viol[r['mc'] + ' triangle'] += 1
    if par != want: viol[r['mc'] + ' parity'] += 1
say('   the table against the textbook rules, firm label and firm J-parity at both ends: rows %s; breaking the triangle rule |Ji - Jf| <= L <= Ji + Jf or the parity rule: %s' % (dict(tot), dict(viol)))
RES['A2a_rules'] = dict(rows=dict(tot), violations=dict(viol))

say('\n== A2b. shares of E1, M1, E2 among firm labels, by A')
RES['A2b'] = {}
for nme, lo, hi in [('A<=16', 1, 16), ('17..60', 17, 60), ('>60', 61, 400)]:
    f = C(r['mc'] for r in GAM if r['firm'] and lo <= r['A'] <= hi); n = sum(f.values()); n3 = f['E1'] + f['M1'] + f['E2']
    say('   %-7s firm labels %6d: E1 %5.1f%%  M1 %5.1f%%  E2 %5.1f%%  M1+E2 %5.1f%%  rest %5.1f%%   | among pure E1, M1, E2 only (%d): %4.1f%% %4.1f%% %4.1f%%' % (nme, n, 100 * f['E1'] / n, 100 * f['M1'] / n,
        100 * f['E2'] / n, 100 * f['M1+E2'] / n, 100 * (n - n3 - f['M1+E2']) / n, n3, 100 * f['E1'] / n3, 100 * f['M1'] / n3, 100 * f['E2'] / n3))
    RES['A2b'][nme] = dict(n=n, E1=f['E1'], M1=f['M1'], E2=f['E2'], M1E2=f['M1+E2'])

say('\n== A2c. mirror pairs (Z, N) <-> (N, Z): the same transition by (J-parity, order) at both ends; r = B(proton-rich) / B(neutron-rich), Weisskopf units')
def mirror_pairs(col, strict):
    """strict: firm J-parity at both ends in both nuclides, order counted among firm levels; else tentative counted too."""
    T = {}
    od = ORDF if strict else ORD
    for r in GAM:
        if not r[col].strip(): continue
        k = r['k']; a = od.get((k, int(r['start_level_idx']))); b = od.get((k, EI(r)))
        if a is None or b is None: continue
        v = fl(r[col])
        if v is None or v <= 0: continue
        T.setdefault((k, a, b), []).append((v, r))
    out = []
    for (k, a, b), lst in T.items():
        if k[0] <= k[1]: continue                              # k = proton-rich member
        m = T.get(((k[1], k[0]), a, b))
        if not m or len(lst) != 1 or len(m) != 1: continue
        out.append(dict(k=k, a=a, b=b, bp=lst[0][0], bn=m[0][0], ep=fl(lst[0][1]['energy']), en=fl(m[0][1]['energy']), mp=lst[0][1]['multipolarity'], mn=m[0][1]['multipolarity']))
    return sorted(out, key=lambda d: (d['k'][0] + d['k'][1], d['k'], d['a'], d['b']))
RES['A2c'] = {}
MP = {}
for col, lab in (('b_e2', 'B(E2)'), ('b_m1', 'B(M1)'), ('b_e1', 'B(E1)')):
    for strict in (True, False):
        prs = mirror_pairs(col, strict); MP[(col, strict)] = prs
        r = [p['bp'] / p['bn'] for p in prs]; lr = [abs(math.log(x)) for x in r]
        if not r: say('   %s, %s: no pairs' % (lab, 'firm' if strict else 'tentative too')); continue
        w = lambda f: sum(1 for x in lr if x <= math.log(f))
        gm = math.exp(sum(math.log(x) for x in r) / len(r))
        # same energy check: the two gammas should lie near each other if the levels are the same
        near = sum(1 for p in prs if p['ep'] and p['en'] and abs(p['ep'] - p['en']) <= 0.2 * max(p['ep'], p['en']))
        say('   %s, %s: %d pairs in %d mirror pairs of nuclides (A %d..%d) | r: quartile %.2f, median %.2f, quartile %.2f, geometric mean %.2f | within a factor 1.25: %d, 1.5: %d, 2: %d, 3: %d, 10: %d; beyond 10: %d | r > 1: %d, r < 1: %d, r = 1: %d | gamma energies within 20%%: %d' % (
            lab, 'firm J-parity' if strict else 'tentative J-parity too', len(r), len({p['k'] for p in prs}), min(sum(p['k']) for p in prs), max(sum(p['k']) for p in prs),
            *qs(r), gm, w(1.25), w(1.5), w(2), w(3), w(10), len(r) - w(10), sum(1 for x in r if x > 1), sum(1 for x in r if x < 1), sum(1 for x in r if x == 1), near))
        RES['A2c'][lab + (' firm' if strict else ' loose')] = dict(n=len(r), q=qs(r), gm=gm, w125=w(1.25), w15=w(1.5), w2=w(2), w3=w(3), w10=w(10), up=sum(1 for x in r if x > 1), down=sum(1 for x in r if x < 1), near=near)
        # the cleaner subset: energies of the two gammas within 20 % (the levels then very likely correspond)
        r2 = [p['bp'] / p['bn'] for p in prs if p['ep'] and p['en'] and abs(p['ep'] - p['en']) <= 0.2 * max(p['ep'], p['en'])]
        if r2:
            lr2 = [abs(math.log(x)) for x in r2]; w2 = lambda f: sum(1 for x in lr2 if x <= math.log(f))
            say('        of these, gamma energies within 20%%: %d pairs | r: %.2f, %.2f, %.2f | within 1.25: %d, 1.5: %d, 2: %d, 3: %d, 10: %d | r > 1: %d, r < 1: %d' % (len(r2), *qs(r2), w2(1.25), w2(1.5), w2(2), w2(3), w2(10),
                sum(1 for x in r2 if x > 1), sum(1 for x in r2 if x < 1)))
            RES['A2c'][lab + (' firm' if strict else ' loose') + ' near'] = dict(n=len(r2), q=qs(r2), w125=w2(1.25), w15=w2(1.5), w2=w2(2), w3=w2(3), w10=w2(10))
for col, lab in (('b_e2', 'B(E2)'), ('b_m1', 'B(M1)'), ('b_e1', 'B(E1)')):
    say('   all %s mirror pairs, firm J-parity: A | proton-rich  neutron-rich | Ji(order) -> Jf(order) | E_gamma keV p-rich, n-rich | B p-rich, B n-rich | r' % lab)
    for p in MP[(col, True)]:
        k = p['k']
        say('     %3d  %-6s %-6s  %s(%d) -> %s(%d)   %8s %8s   %10.4g %10.4g   %7.3f' % (sum(k), NM(k), NM((k[1], k[0])), p['a'][0], p['a'][1], p['b'][0], p['b'][1],
            '%.0f' % p['ep'] if p['ep'] else '-', '%.0f' % p['en'] if p['en'] else '-', p['bp'], p['bn'], p['bp'] / p['bn']))
# odd-A mirrors, |N - Z| = 1: one odd proton against one odd neutron: reading I bare would give r = infinity or 0 for the odd nucleon's own transition
e2 = MP[('b_e2', True)]
odd = [p for p in e2 if abs(p['k'][0] - p['k'][1]) == 1]; even = [p for p in e2 if abs(p['k'][0] - p['k'][1]) == 2]
for nme, pp in (('|N - Z| = 1 (odd A)', odd), ('|N - Z| = 2', even), ('|N - Z| >= 3', [p for p in e2 if abs(p['k'][0] - p['k'][1]) >= 3])):
    r = [p['bp'] / p['bn'] for p in pp]
    if r: say('   B(E2) firm, %s: %d pairs, r quartiles %.2f %.2f %.2f; smallest %.3g, largest %.3g' % (nme, len(r), *qs(r), min(r), max(r)))
# odd A, |N - Z| = 1: which member has the odd PROTON (A = 4n + 1: the proton-rich one; A = 4n + 3: the neutron-rich one)
ro = []
for p in odd:
    k = p['k']; r = p['bp'] / p['bn']
    ro.append(r if k[0] % 2 == 1 else 1 / r)
lro = [abs(math.log(x)) for x in ro]
say('   B(E2) firm, odd A, |N - Z| = 1, turned so that r_odd = B(member with the odd proton) / B(member with the odd neutron): %d pairs | quartiles %.2f %.2f %.2f | r_odd > 1: %d, < 1: %d | within a factor 2: %d, 3: %d | smallest %.3g, largest %.3g' % (
    len(ro), *qs(ro), sum(1 for x in ro if x > 1), sum(1 for x in ro if x < 1), sum(1 for x in lro if x <= math.log(2)), sum(1 for x in lro if x <= math.log(3)), min(ro), max(ro)))
RES['A2c_odd'] = dict(n=len(ro), q=qs(ro), up=sum(1 for x in ro if x > 1), down=sum(1 for x in ro if x < 1))
# added after the first pass (NOT in predictions.md): one kind closed.  Even-even nuclei with Z magic and N not (only neutrons outside a closure) against N magic and Z not (only protons outside)
zm = [(k, v['be2']) for k, v in EE.items() if k[0] in MAGIC and k[1] not in MAGIC and v['be2'] is not None]
nmg = [(k, v['be2']) for k, v in EE.items() if k[1] in MAGIC and k[0] not in MAGIC and v['be2'] is not None]
say('   ADDED AFTER THE FIRST PASS: B(E2; 2+_1 -> 0+_1) with only neutrons outside closures (Z magic, N not): %d nuclides, quartiles %.2f %.2f %.2f W.u. | with only protons outside (N magic, Z not): %d nuclides, quartiles %.2f %.2f %.2f W.u. | ratio of medians %.2f' % (
    len(zm), *qs([b for k, b in zm]), len(nmg), *qs([b for k, b in nmg]), med([b for k, b in zm]) / med([b for k, b in nmg])))
for Zm in (8, 20, 28, 50, 82):
    a = [b for k, b in zm if k[0] == Zm]; bb = [b for k, b in nmg if k[1] == Zm]
    if a and bb: say('        closure %d: Z = %d isotopes (neutrons open) %d, median %.2f | N = %d isotones (protons open) %d, median %.2f' % (Zm, Zm, len(a), med(a), Zm, len(bb), med(bb)))
RES['A2c_closed_kind'] = dict(neutrons_open=dict(n=len(zm), q=qs([b for k, b in zm])), protons_open=dict(n=len(nmg), q=qs([b for k, b in nmg])))
# first 2+ -> 0+ of even-even mirror pairs
say('   B(E2; 2+_1 -> 0+_1) of even-even mirror pairs: ' + ('; '.join('%s %.3g / %s %.3g = %.2f' % (NM(p['k']), p['bp'], NM((p['k'][1], p['k'][0])), p['bn'], p['bp'] / p['bn'])
    for p in e2 if p['a'] == ('2+', 1) and p['b'] == ('0+', 1)) or 'none with both measured'))

say('\n== A2d. E1 strengths in N = Z nuclei against the others (B(E1) in Weisskopf units; A <= 60, where N = Z nuclei have data)')
def grp(k):
    Z, Nn = k
    if Z == Nn: return 'N = Z even-even' if Z % 2 == 0 else 'N = Z odd-odd'
    return '|N - Z| = 1' if abs(Z - Nn) == 1 else '|N - Z| = 2' if abs(Z - Nn) == 2 else '|N - Z| >= 3'
GR = ['N = Z even-even', 'N = Z odd-odd', '|N - Z| = 1', '|N - Z| = 2', '|N - Z| >= 3']
RES['A2d'] = {}
for col, lab in (('b_e1', 'B(E1)'), ('b_e2', 'B(E2)'), ('b_m1', 'B(M1)')):
    say('   %s, A <= 60: group | transitions | nuclides | quartile, median, quartile | geometric mean' % lab)
    for Amax, tag in ((60, ''),):
        for g in GR:
            v = [fl(r[col]) for r in GAM if r[col].strip() and r['A'] <= Amax and grp(r['k']) == g and fl(r[col]) and fl(r[col]) > 0]
            ks = {r['k'] for r in GAM if r[col].strip() and r['A'] <= Amax and grp(r['k']) == g}
            if v:
                say('     %-16s %5d %4d | %9.3g %9.3g %9.3g | %9.3g' % (g, len(v), len(ks), *qs(v), math.exp(sum(math.log(x) for x in v) / len(v))))
                RES['A2d'][lab + ' ' + g] = dict(n=len(v), nuclides=len(ks), q=qs(v))
# by the isospin column of the levels, where both ends have it
say('   B(E1) by the isospin the levels file gives (both ends with T = 0 or 1 given; any A): group, (T_i -> T_f) | transitions | median')
iso = collections.defaultdict(list)
for r in GAM:
    if not r['b_e1'].strip() or not fl(r['b_e1']): continue
    a = LROW.get((r['k'], int(r['start_level_idx']))); b = LROW.get((r['k'], EI(r)))
    if a is None or b is None: continue
    ti, tf_ = a['isospin'].strip(), b['isospin'].strip()
    if r['k'][0] == r['k'][1]:
        iso[('N = Z', ti or '-', tf_ or '-')].append(fl(r['b_e1']))
for key in sorted(iso, key=lambda k: -len(iso[k])):
    if len(iso[key]) >= 3: say('     %s  T %s -> %s : %4d  median %.3g' % (key[0], key[1], key[2], len(iso[key]), med(iso[key])))
RES['A2d_iso'] = {str(k): dict(n=len(v), median=med(v)) for k, v in iso.items()}
# same A, neighbours: for each A <= 60 with both an N = Z nuclide and an |N - Z| = 1 or 2 nuclide having B(E1): compare medians
cmpA = C(); rat = []
byk = collections.defaultdict(list)
for r in GAM:
    if r['b_e1'].strip() and fl(r['b_e1']) and fl(r['b_e1']) > 0 and r['A'] <= 60: byk[r['k']].append(fl(r['b_e1']))
for k, v in byk.items():
    if k[0] != k[1]: continue
    A = 2 * k[0]
    nb = [x for kk, vv in byk.items() if kk[0] != kk[1] and abs(kk[0] + kk[1] - A) <= 1 and abs(kk[0] - kk[1]) <= 2 for x in vv]
    if not nb: continue
    cmpA['N = Z nuclides compared'] += 1; cmpA['median lower in N = Z'] += med(v) < med(nb); rat.append(med(v) / med(nb))
say('   nuclide by nuclide: median B(E1) of an N = Z nuclide against its neighbours (A within 1, |N - Z| <= 2): lower in N = Z in %d of %d; the ratio of medians: quartiles %.3g %.3g %.3g' % (
    cmpA['median lower in N = Z'], cmpA['N = Z nuclides compared'], *qs(rat)))
RES['A2d_neighbours'] = dict(cmpA, ratio_q=qs(rat))
# firm E1 labels: how many E1 transitions are listed at all in N = Z nuclei, per level
say('   firm E1 labels per nuclide with any firm label, A <= 60: ' + '; '.join('%s: %d E1 of %d firm in %d nuclides' % (g, sum(1 for r in GAM if r['firm'] and r['mc'] == 'E1' and r['A'] <= 60 and grp(r['k']) == g),
    sum(1 for r in GAM if r['firm'] and r['A'] <= 60 and grp(r['k']) == g), len({r['k'] for r in GAM if r['firm'] and r['A'] <= 60 and grp(r['k']) == g})) for g in GR))

# ================================================================ B3. the structure side
say('\n== B3. one mover on a cluster of nucleon roots (five places; exact)')
# occupation vector: n_k(C) = sum_a <a, P_k>,  P_k = h_k - s5/5
Hk = R[H5]
PK20 = np.array([[Fr(int(V20[a] @ CA @ Hk[k])) - Fr(int(V20[a] @ CA @ s5), 5) for k in range(5)] for a in range(20)], dtype=object)
check('B3 a nucleon root has <a, P_k> = 2/5 at the three places outside its slot and -3/5 at the two of its slot, the same for both kinds; <a, s5> = 3',
      all(sorted(PK20[a]) == [Fr(-3, 5)] * 2 + [Fr(2, 5)] * 3 for a in range(20)) and all(int(V20[a] @ CA @ s5) == 3 for a in range(20)))
SLOT20 = [frozenset(k for k in range(5) if PK20[a][k] < 0) for a in range(20)]
ring = lambda i, j: min((i - j) % 5, (j - i) % 5)
# mover steps: a -> a + (h_i - h_j), a root iff i in the slot of a and j not: the slot loses i and gains j
STEP = []           # (a, b, i, j)
for a in range(20):
    for i in range(5):
        for j in range(5):
            if i == j: continue
            b = idx(V20[a] + Hk[i] - Hk[j])
            if b >= 0:
                assert b in POS and (POS[b] < 10) == (a < 10)
                STEP.append((a, POS[b], i, j))
check('B3 mover steps: 6 for each nucleon root (120 in all); a + (h_i - h_j) is a root iff place i is in the slot of a and j is not; the new slot has j in place of i; the kind is kept; ring displacement 1 and 2 equally often (60, 60)',
      len(STEP) == 120 and all(i in SLOT20[a] and j not in SLOT20[a] and SLOT20[b] == (SLOT20[a] - {i}) | {j} for a, b, i, j in STEP) and C(ring(i, j) for a, b, i, j in STEP) == C({1: 60, 2: 60}))
# the ring displacement is not a label under S_5
ringgrp = [a for a in G120 if all(ring(ACT[a][i], ACT[a][j]) == ring(i, j) for i in range(5) for j in range(5))]
ringgrp2 = [a for a in G120 if len({ring(ACT[a][i], ACT[a][j]) == ring(i, j) for i in range(5) for j in range(5) if i != j}) == 1]
check('B3 the ring displacement (1 or 2 steps) of a mover is kept only by 10 of the 120 permutations of the places (the ring\'s own turns and flips); 20 keep or swap it as a whole: it is not a label of an orbit under S_5',
      len(ringgrp) == 10 and len(ringgrp2) == 20, (len(ringgrp), len(ringgrp2)))

def build(Z, Nn):
    sets = [pp + nn for pp in itertools.combinations(range(10), Z) for nn in itertools.combinations(range(10, 20), Nn)]
    X = np.zeros((len(sets), 20), dtype=np.int64)
    for k, s in enumerate(sets): X[k, list(s)] = 1
    S2 = np.einsum('ki,ij,kj->k', X, G20, X)
    GM = GM240 if Z == Nn else GM120
    can = (X @ GM.T).min(axis=1); can120 = (X @ GM120.T).min(axis=1)
    code = X @ POW
    return dict(Z=Z, N=Nn, A=Z + Nn, sets=sets, X=X, S2=S2, can=can, can120=can120, code=code)
BLD = {}
def get(Z, Nn):
    if (Z, Nn) not in BLD: BLD[(Z, Nn)] = build(Z, Nn)
    return BLD[(Z, Nn)]
def occ(X):
    """occupation vector as integers: 5 n_k = 5 c_k - 3A, c_k = members whose slot does not hold k"""
    M = np.array([[int(5 * PK20[a][k]) for k in range(5)] for a in range(20)], dtype=np.int64)
    return X @ M
# identities of the occupation vector
ok = True
for (Z, Nn) in [(1, 1), (1, 2), (2, 2), (3, 4), (4, 4), (5, 5), (2, 6), (8, 8)]:
    b = get(Z, Nn); n5 = occ(b['X']); A = Z + Nn
    ok &= (n5.sum(axis=1) == 0).all() and ((n5 ** 2).sum(axis=1) * 10 == (10 * b['S2'] - 3 * A * A - 5 * (Nn - Z) ** 2) * 25).all()
check('B3 the occupation vector: sum_k n_k = 0 and sum_k n_k^2 = |S|^2 - (3/10) A^2 - (1/2)(N - Z)^2 on every set of 8 nuclides; so the change of its squared length under a mover IS the change of |S|^2: candidates (i) and (ii) are one label', ok)

def steps(b):
    """all one-mover steps of a nuclide: arrays (from set index, to set index, a, i, j)"""
    code = b['code']; orderi = np.argsort(code); sc = code[orderi]
    fr, to, aa, ii, jj = [], [], [], [], []
    for a, bb, i, j in STEP:
        m = np.nonzero((b['X'][:, a] == 1) & (b['X'][:, bb] == 0))[0]
        if not len(m): continue
        nc = code[m] - (1 << a) + (1 << bb)
        t = orderi[np.searchsorted(sc, nc)]; assert (code[t] == nc).all()
        fr.append(m); to.append(t); aa.append(np.full(len(m), a)); ii.append(np.full(len(m), i)); jj.append(np.full(len(m), j))
    if not fr: return [np.zeros(0, dtype=np.int64)] * 5
    return [np.concatenate(x) for x in (fr, to, aa, ii, jj)]
def nuclide(Z, Nn, verbose=True):
    b = get(Z, Nn); A = Z + Nn
    fr, to, aa, ii, jj = steps(b)
    S2 = b['S2']; d = S2[to] - S2[fr]
    n5 = occ(b['X'])
    # the mover changes n by +1 at i ... check sign: the slot loses i, so the member now has product 1 with h_i: c_i up by one, c_j down by one
    okn = ((n5[to] - n5[fr])[np.arange(len(fr)), ii] == 5).all() and ((n5[to] - n5[fr])[np.arange(len(fr)), jj] == -5).all() and (np.abs(n5[to] - n5[fr]).sum(axis=1) == 10).all() if len(fr) else True
    # D|S|^2 = 2 <S - a, m> = 2 (n_i - n_j + 1) with n taken before the step
    okd = (d * 5 == 2 * (n5[fr, ii] - n5[fr, jj] + 5)).all() if len(fr) else True
    prot = aa < 10
    out = dict(Z=Z, N=Nn, A=A, nsets=len(b['sets']), levels=len(set(S2.tolist())), orbits=len(set(b['can'].tolist())), orbits120=len(set(b['can120'].tolist())), steps=len(fr), psteps=int(prot.sum()), okn=bool(okn), okd=bool(okd))
    cf, ct = b['can'][fr], b['can'][to]
    for nme, mask in (('II', np.ones(len(fr), dtype=bool)), ('I', prot)):
        pr = set(zip(cf[mask].tolist(), ct[mask].tolist()))
        unord = {tuple(sorted(p)) for p in pr if p[0] != p[1]}
        lv = {tuple(sorted(p)) for p in set(zip(S2[fr][mask].tolist(), S2[to][mask].tolist())) if p[0] != p[1]}
        down = {p for p in pr if p[0] != p[1]}
        out['orbit_pairs_' + nme] = len(unord); out['level_pairs_' + nme] = len(lv); out['same_orbit_' + nme] = len({p for p in pr if p[0] == p[1]})
        out['dS2_' + nme] = dict(sorted(C((d[mask] // 2).tolist()).items()))
    out['dS2_range'] = (int(d.min()), int(d.max())) if len(d) else (0, 0)
    out['_arr'] = (fr, to, aa, ii, jj, d)
    return out
NUCL = [((2, 2), 'He-4'), ((3, 4), 'Li-7'), ((4, 3), 'Be-7'), ((3, 5), 'Li-8'), ((4, 4), 'Be-8'), ((5, 5), 'B-10'), ((6, 6), 'C-12'), ((8, 8), 'O-16'),
        ((7, 6), 'N-13 (holes of Li-7)'), ((6, 7), 'C-13 (holes of Be-7)'), ((7, 5), 'N-12 (holes of Li-8)'), ((3, 3), 'Li-6'), ((1, 1), 'd'), ((1, 2), 't')]
ST = {}
for k, nme in NUCL: ST[k] = nuclide(*k)
check('B3 on every step of 14 nuclides: the mover h_i - h_j raises n_i by one and lowers n_j by one (nothing else), and D|S|^2 = 2 <S - a, m> = 2 (n_i - n_j + 1) with n taken before the step',
      all(v['okn'] and v['okd'] for v in ST.values()))
exact_share = [k for k, v in ST.items() if v['psteps'] * v['A'] == v['steps'] * v['Z']]
check('B3 PREDICTION FAILED (the share Z/A): a step needs the new slot to be free of a root of the same kind, so the steps open to a set are fewer than 6A and the proton share is Z/A only where N = Z; steps by proton roots summed over all sets = C(10,N) x 60 x C(8,Z-1) (a root, a neighbour slot, the rest)',
      all(v['psteps'] == math.comb(10, v['N']) * 60 * math.comb(8, v['Z'] - 1) and v['steps'] - v['psteps'] == math.comb(10, v['Z']) * 60 * math.comb(8, v['N'] - 1) for v in ST.values())
      and set(exact_share) == {k for k in ST if k[0] == k[1]}, {('%d,%d' % k): '%d/%d' % (v['psteps'], v['steps']) for k, v in ST.items() if k[0] != k[1]})
check('B3 holes: (Z, N) and (10 - Z, 10 - N) have the same numbers of sets, levels, orbits and of orbit pairs joined by one mover, under II and under I with the kinds\' roles kept (I on holes = proton holes move)',
      all(ST[a]['nsets'] == ST[b]['nsets'] and ST[a]['levels'] == ST[b]['levels'] and ST[a]['orbits'] == ST[b]['orbits'] and ST[a]['orbit_pairs_II'] == ST[b]['orbit_pairs_II'] and ST[a]['orbit_pairs_I'] == ST[b]['orbit_pairs_I']
          for a, b in (((2, 2), (8, 8)), ((4, 4), (6, 6)), ((3, 4), (7, 6)), ((4, 3), (6, 7)), ((3, 5), (7, 5)))))
check('B3 in N = Z nuclei (the kind exchange in the group) readings I and II join the same pairs of orbits and the same pairs of levels', all(ST[k]['orbit_pairs_I'] == ST[k]['orbit_pairs_II'] and ST[k]['level_pairs_I'] == ST[k]['level_pairs_II'] for k in ST if k[0] == k[1]))
# measured gammas among bound levels
def measured(k):
    m = MEAS.get(k)
    if m is None: return None
    thr = m['thr']
    g = [r for r in GAM if r['k'] == k]
    bound = [r for r in g if thr is not None and fl(r['start_level_energy']) is not None and fl(r['start_level_energy']) < thr]
    return dict(bound_levels=m['n'], gammas_all=len(g), gammas_bound=len(bound), thr=thr, firm=dict(C(r['mc'] for r in bound if r['firm'])),
                list=[(r['start_level_energy'], r['start_level_jp'], r['end_level_energy'], r['end_level_jp'], r['multipolarity']) for r in bound])
say('   nuclide | sets | levels (distinct |S|^2) | orbits | one-mover steps (all; by a proton root) | pairs of orbits joined: II, I | pairs of levels joined: II, I | steps inside one orbit II, I || MEASURED: bound levels, gammas among them, all gammas listed')
RES['B3'] = {}
for k, nme in NUCL:
    v = ST[k]; m = measured(k)
    say('   %-22s %6d %3d %5d | %8d %8d | %6d %6d | %3d %3d | %4d %4d || %s' % (nme, v['nsets'], v['levels'], v['orbits'], v['steps'], v['psteps'], v['orbit_pairs_II'], v['orbit_pairs_I'], v['level_pairs_II'], v['level_pairs_I'],
        v['same_orbit_II'], v['same_orbit_I'], ('%s, %d, %d' % (m['bound_levels'], m['gammas_bound'], m['gammas_all'])) if m else '-'))
    RES['B3'][nme] = {a: c for a, c in v.items() if not a.startswith('_')}; RES['B3'][nme]['measured'] = m
say('   measured gammas among bound levels, listed (start keV, J-parity -> end keV, J-parity, multipolarity):')
for k, nme in NUCL[:11]:
    m = measured(k)
    if m: say('     %-22s thr %.0f keV: %s' % (nme, m['thr'], '; '.join('%s %s -> %s %s %s' % x for x in m['list']) or 'none'))
say('   D|S|^2 / 2 of a step (number of steps), reading II; reading I is the share Z/A of each line by the kind exchange only for N = Z:')
for k, nme in NUCL:
    say('     %-22s II %s' % (nme, ST[k]['dS2_II']))
    if k[0] != k[1]: say('     %-22s I  %s' % ('', ST[k]['dS2_I']))
# the structure's own mirror ratio under reading I: between the same two orbits, proton steps against neutron steps (the mirror nucleus's proton steps)
say('   the mirror ratio the structure itself gives under reading I, Li-7 against Be-7: for each ordered pair of different orbits (O -> O\') joined by a mover, steps from ONE set of O into O\' by a proton root (Li-7) and by a neutron root (= Be-7\'s proton roots between the mirrored orbits):')
def mirror_struct(k):
    b = get(*k); fr, to, aa, ii, jj, d = ST[k]['_arr']
    cf, ct = b['can'][fr], b['can'][to]; size = C(b['can'].tolist())
    cp = C(); cn = C()
    for f, t, a in zip(cf.tolist(), ct.tolist(), aa.tolist()):
        if f == t: continue
        (cp if a < 10 else cn)[(f, t)] += 1
    out = []
    for key in set(cp) | set(cn):
        out.append((Fr(cp[key], size[key[0]]), Fr(cn[key], size[key[0]])))
    return out
for k in [(3, 4), (3, 5), (2, 4)]:
    ms = mirror_struct(k) if k in ST else None
    if ms is None:
        ST[k] = nuclide(*k); ms = mirror_struct(k)
    okint = all(p.denominator == 1 and n.denominator == 1 for p, n in ms)
    z = sum(1 for p, n in ms if p == 0); inf = sum(1 for p, n in ms if n == 0); fin = [float(p / n) for p, n in ms if p and n]
    say('     (%d, %d): ordered orbit pairs %d | proton steps only (r = infinity for this member; 0 for the mirror): %d | neutron steps only: %d | both: %d, of these r = 1: %d, quartiles of r: %.2f %.2f %.2f | steps per set whole numbers: %s' % (
        k[0], k[1], len(ms), inf, z, len(fin), sum(1 for x in fin if x == 1), *qs(fin), okint))
    RES['B3_mirror_%d_%d' % k] = dict(pairs=len(ms), proton_only=inf, neutron_only=z, both=len(fin), equal=sum(1 for x in fin if x == 1), q=qs(fin))
# orthogonal members and the volume across a step, small nuclei
say('   across one step, small nuclei: (D|S|^2/2, change in the number of pairs of members at right angles, V before -> V after): steps')
def gram_det(mem):
    M = [[Fr(int(G20[a, b])) for b in mem] for a in mem]; n = len(M); dd = Fr(1)
    for i in range(n):
        p = next((r for r in range(i, n) if M[r][i] != 0), None)
        if p is None: return Fr(0)
        if p != i: M[i], M[p] = M[p], M[i]; dd = -dd
        dd *= M[i][i]
        for r in range(i + 1, n):
            f = M[r][i] / M[i][i]
            for c in range(i, n): M[r][c] -= f * M[i][c]
    return dd
RES['B3_volume'] = {}
for k in [(1, 1), (1, 2), (2, 2), (3, 3)]:
    b = get(*k); fr, to, aa, ii, jj, d = ST[k]['_arr']
    Z0 = (G20 == 0).astype(np.int64); orth = np.einsum('ki,ij,kj->k', b['X'], Z0, b['X']) // 2
    vcache = {}
    def V(s):
        if s not in vcache: vcache[s] = gram_det(b['sets'][s])
        return vcache[s]
    # volume per orbit representative is enough (V is invariant): cache by canonical code
    vorb = {}
    for s in range(len(b['sets'])):
        c = int(b['can'][s])
        if c not in vorb: vorb[c] = gram_det(b['sets'][s])
    cc = C()
    for f, t, dv in zip(fr.tolist(), to.tolist(), d.tolist()):
        cc[(dv // 2, int(orth[t] - orth[f]), fs(vorb[int(b['can'][f])]), fs(vorb[int(b['can'][t])]))] += 1
    lines = sorted(cc.items())
    say('     (%d, %d): %d kinds of step; V can stay, rise or fall: stays in %d steps, rises %d, falls %d; D|S|^2 = 0 with V changed: %d steps; V unchanged with D|S|^2 != 0: %d' % (k[0], k[1], len(lines),
        sum(n for (a, o, v1, v2), n in lines if v1 == v2), sum(n for (a, o, v1, v2), n in lines if Fr(v2) > Fr(v1)), sum(n for (a, o, v1, v2), n in lines if Fr(v2) < Fr(v1)),
        sum(n for (a, o, v1, v2), n in lines if a == 0 and v1 != v2), sum(n for (a, o, v1, v2), n in lines if a != 0 and v1 == v2)))
    if k[0] + k[1] <= 4:
        for (a, o, v1, v2), n in lines: say('        D|S|^2/2 %+d, D(orthogonal pairs) %+d, V %s -> %s : %d' % (a, o, v1, v2, n))
    RES['B3_volume']['%d,%d' % k] = {str(a): n for a, n in lines}

# ================================================================ B5. pairing, 0+, the first 2+
say('\n== B5. like pairs on disjoint slots, the occupation vector, and the least pair-breaking step')
# a like pair on disjoint slots
okp = True; npair = 0; nvec = set()
for kind0 in (0, 10):
    for a in range(kind0, kind0 + 10):
        for b in range(a + 1, kind0 + 10):
            if SLOT20[a] & SLOT20[b]: continue
            npair += 1
            e = next(iter(set(range(5)) - SLOT20[a] - SLOT20[b]))
            v = V20[a] + V20[b]; sign = 1 if kind0 == 0 else -1
            okp &= (v == Hk[e] + sign * cv).all() and int(G20[a, b]) == 0
            n = tuple(PK20[a][k] + PK20[b][k] for k in range(5))
            okp &= all(n[k] == (Fr(4, 5) if k == e else Fr(-1, 5)) for k in range(5))
check('B5 a like pair on disjoint slots (15 a kind, product 0): p_S + p_T = h_e + c, n_S + n_T = h_e - c, e the fifth place; its occupation vector is n_k = delta_ke - 1/5 (the place h_e\'s own): NOT zero; fixed by the 24 permutations of the other four places, not by S_5',
      okp and npair == 30)
# which nuclides have a set with n = 0 (S in the plane of s5 and c: a scalar of the places)
zero = {}
for Z in range(0, 11):
    for Nn in range(0, 11):
        if Z + Nn == 0: continue
        if math.comb(10, Z) * math.comb(10, Nn) > 70000: continue
        b = get(Z, Nn); n5 = occ(b['X']); z = int((np.abs(n5).sum(axis=1) == 0).sum())
        if z: zero[(Z, Nn)] = (z, len(b['sets']))
check('B5 sets whose occupation vector is zero (the summed root lies in the plane of s5 and c: a scalar under S_5 as a vector) exist only when 5 divides A', all((Z + Nn) % 5 == 0 for Z, Nn in zero), {k: v for k, v in sorted(zero.items())})
say('   sets with n = 0, (Z, N): (how many, of how many sets): ' + '; '.join('(%d,%d): %d of %d' % (k[0], k[1], v[0], v[1]) for k, v in sorted(zero.items())))
RES['B5_zero'] = {'%d,%d' % k: v for k, v in zero.items()}
# max matching of a set of slots in the graph 'disjoint slots' (the Petersen graph on the ten slots)
SL10 = [SLOT20[a] for a in range(10)]; assert [SLOT20[a + 10] for a in range(10)] != []
adjP = [[int(not (SLOT20[k0 + a] & SLOT20[k0 + b])) and a != b for b in range(10)] for k0 in (0,) for a in range(10)]
adjN = [[int(not (SLOT20[10 + a] & SLOT20[10 + b])) and a != b for b in range(10)] for a in range(10)]
check('B5 the ten slots with \'disjoint\' as the link are the Petersen graph (10 vertices, 15 links, 3 at each)', sum(map(sum, adjP)) == 30 and all(sum(r) == 3 for r in adjP) and sum(map(sum, adjN)) == 30)
def mm_table(adj):
    T = [0] * 1024
    for mask in range(1, 1024):
        a = (mask & -mask).bit_length() - 1; rest = mask & ~(1 << a); best = T[rest]
        for b in range(10):
            if rest >> b & 1 and adj[a][b]: best = max(best, 1 + T[rest & ~(1 << b)])
        T[mask] = best
    return np.array(T, dtype=np.int64)
MMP, MMN = mm_table(adjP), mm_table(adjN)
def pairs_of(b):
    pc = b['X'][:, :10] @ POW[:10]; nc = b['X'][:, 10:] @ POW[:10]
    return MMP[pc] + MMN[nc]
say('   even-even (Z, N <= 10): fully paired sets = both kinds matched into disjoint-slot pairs.  For each: sets | fully paired | lowest |S|^2 of all sets / of paired sets | levels holding paired sets | from a fully paired set of the lowest paired level, a step that breaks a pair: least D|S|^2, share of steps that break a pair | gap = least |S|^2 of not-fully-paired sets - least of paired | MEASURED E(2+_1) keV, R42')
RES['B5'] = {}
rowsB5 = []
for Z in range(2, 11, 2):
    for Nn in range(2, 11, 2):
        if math.comb(10, Z) * math.comb(10, Nn) > 70000: continue
        k = (Z, Nn)
        if k not in ST: ST[k] = nuclide(Z, Nn)
        b = get(Z, Nn); fr, to, aa, ii, jj, d = ST[k]['_arr']
        pr = pairs_of(b); full = pr == (Z + Nn) // 2
        S2 = b['S2']
        if not full.any():
            say('     (%2d,%2d) %-6s %6d | no fully paired set' % (Z, Nn, NM(k), len(b['sets']))); continue
        lo_all = int(S2.min()); lo_p = int(S2[full].min()); lv = sorted(set(S2[full].tolist()))
        brk = full[fr] & (pr[to] < pr[fr])
        allfrom = full[fr]
        base = brk & (S2[fr] == lo_p)
        least_low = int(d[base].min()) if base.any() else None
        least_any = int(d[brk].min()) if brk.any() else None
        share = Fr(int(brk.sum()), int(allfrom.sum())) if allfrom.sum() else None
        gap = (int(S2[~full].min()) - lo_p) if (~full).any() else None
        m = EE.get(k)
        # is the lowest level of all sets reached by a paired set, and is the whole lowest level paired
        low_all_paired = bool(full[S2 == lo_all].all()); low_some = bool(full[S2 == lo_all].any())
        say('     (%2d,%2d) %-6s %6d | %6d | %3d / %3d | %s | least D|S|^2 from the lowest paired level %s (from any paired set %s), share %s | gap %s | lowest level: %s || %s' % (Z, Nn, NM(k), len(b['sets']), int(full.sum()), lo_all, lo_p,
            lv if len(lv) <= 8 else '%d levels %d..%d' % (len(lv), lv[0], lv[-1]), least_low, least_any, fs(share) if share is not None else '-', gap,
            'all paired' if low_all_paired else 'some paired' if low_some else 'none paired', ('%.0f, %s' % (m['e2'], ('%.2f' % m['r42']) if m['r42'] else '-')) if m else 'no 2+ in the table'))
        RES['B5']['%d,%d' % k] = dict(sets=len(b['sets']), paired=int(full.sum()), lo_all=lo_all, lo_paired=lo_p, least_break_low=least_low, least_break_any=least_any, share=str(share), gap=gap,
                                      lowest_level=('all' if low_all_paired else 'some' if low_some else 'none'), e2=m['e2'] if m else None)
        rowsB5.append((k, least_low, gap, lo_p - lo_all, m['e2'] if m else None))
# guide: does any label follow E(2+)?
def spear(x, y):
    def rk(v):
        o = sorted(range(len(v)), key=lambda i: v[i]); r = [0.0] * len(v); i = 0
        while i < len(o):
            j = i
            while j + 1 < len(o) and v[o[j + 1]] == v[o[i]]: j += 1
            for t in range(i, j + 1): r[o[t]] = (i + j) / 2
            i = j + 1
        return r
    a, b = rk(x), rk(y); ma, mb = sum(a) / len(a), sum(b) / len(b)
    den = math.sqrt(sum((p - ma) ** 2 for p in a) * sum((q - mb) ** 2 for q in b))
    return sum((p - ma) * (q - mb) for p, q in zip(a, b)) / den if den else float('nan')
use = [r for r in rowsB5 if r[4] is not None and r[1] is not None and r[2] is not None]
if len(use) >= 4:
    say('   GUIDE: rank correlation with the measured E(2+_1) over %d even-even nuclides with Z, N <= 10 in the table: least pair-breaking D|S|^2: %.2f | gap: %.2f | lowest paired - lowest: %.2f' % (len(use),
        spear([r[1] for r in use], [r[4] for r in use]), spear([r[2] for r in use], [r[4] for r in use]), spear([r[3] for r in use], [r[4] for r in use])))
    say('   the measured E(2+_1) of these, with closure marks: ' + '; '.join('%s %.0f%s' % (NM(r[0]), r[4], ' [Z or N = 2, 8]' if r[0][0] in (2, 8) or r[0][1] in (2, 8) else '') for r in use))
    RES['B5_guide'] = dict(n=len(use), least=spear([r[1] for r in use], [r[4] for r in use]), gap=spear([r[2] for r in use], [r[4] for r in use]))
# an isolated pair broken by one mover
b = get(2, 0) if False else None
iso_ok = True; dd = C()
for a, bb, i, j in STEP:
    for c in range(a - a % 10, a - a % 10 + 10):
        if c == a or SLOT20[a] & SLOT20[c]: continue
        if bb == c: continue
        dd[(int(G20[bb, c]) - int(G20[a, c])) * 2, len(SLOT20[bb] & SLOT20[c])] += 1
check('B5 an isolated like pair on disjoint slots, one member moved by one mover (6 steps a member): 2 of the 6 put the fifth place e into the slot and the pair stays a pair on disjoint slots with ANOTHER fifth place (D|S|^2 = 0: the pair\'s vector h_e + c moves to h_e\' + c); 4 of the 6 make the two share one place, product 0 -> 1, D|S|^2 = +2.  (predictions.md said: always +2. A slip by hand.)',
      dd == C({(0, 0): 120, (2, 1): 240}), dict(dd))
say('\n%d checks, %d failing: %s   (%.0f s)' % (len(RES_CHECKS := [k for k, v in RES.items() if isinstance(v, dict) and 'ok' in v]), len(FAILS), FAILS, time.time() - T0))
def js(o):
    if isinstance(o, dict): return {str(k): js(v) for k, v in o.items()}
    if isinstance(o, (list, tuple, set)): return [js(x) for x in o]
    if isinstance(o, Fr): return str(o)
    if isinstance(o, (np.integer,)): return int(o)
    if isinstance(o, (np.bool_,)): return bool(o)
    if isinstance(o, float) and (math.isnan(o) or math.isinf(o)): return None
    return o
json.dump(js(RES), open(os.path.join(HERE, 'results.json'), 'w'), indent=1)
