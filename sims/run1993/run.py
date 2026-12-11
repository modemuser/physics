"""Run 1993: where a charged lepton and a down quark differ in the closed triangle a + b + h = 0. Exact. src/python/physics/ read-only.
Both labellings. Locates differences; fits nothing."""
import sys; sys.dont_write_bytecode = True
import json
import physics.frame as F, physics.labels as Lb
from physics.tick import counts
from collections import Counter, defaultdict
from fractions import Fraction as Fr
import sympy as sp
R = list(F.ROOTS); Rs = set(R)
fr = {r: tuple(F.frame(r)) for r in R}; old = {r: Lb.old_label(r) for r in R}; tk = {r: Lb.tick_frame_label(r) for r in R}
add = lambda *vs: tuple(map(sum, zip(*vs))); neg = lambda v: tuple(-x for x in v); sub = lambda a, b: tuple(x - y for x, y in zip(a, b))
T = lambda v: sum(v); m2 = lambda v: T(v) ** 2 - sum(x * x for x in v)
s4 = lambda v: tuple(4 * x - T(v) for x in v)          # 4 x spatial part
s2 = lambda v: Fr(sum(x * x for x in s4(v)), 16)
form = lambda v, w: sum(x * y for x, y in zip(v, w)) - T(v) * T(w)    # E12 form of two frames (n_i.n_j = -1, n_i.n_i = 0)
inner = F.inner
ht = lambda r: sum(r)
OUT = {}
def say(*a): print(*a)
FRM = lambda r: fr[r]
def leg(r): return dict(T=T(fr[r]), s4=s4(fr[r]), s2=str(s2(fr[r])), m2=m2(fr[r]), ht=ht(r), EQ=counts(r), day=F.day_sum(r))

# ================= OLD LABELS =================
def BL_old(k):
    k = k.lstrip('-'); return {'u': Fr(1, 3), 'd': Fr(1, 3), 'u^c': Fr(-1, 3), 'd^c': Fr(-1, 3), 'e': Fr(-1), 'nu': Fr(-1), 'e^c': Fr(1), 'nu^c': Fr(1)}[k]
Lo = {'e': [], 'd': []}; Ro = {'e': [], 'd': []}
for r in R:
    l = old[r]
    if l.generation is None or l.generation < 0: continue
    if l.kind in Lo: Lo[l.kind].append(r)
    if l.kind.endswith('^c') and l.kind[:-2] in Ro: Ro[l.kind[:-2]].append(r)
say('OLD LABELS. left e:', len(Lo['e']), 'd:', len(Lo['d']), ' right e^c:', len(Ro['e']), 'd^c:', len(Ro['d']))
trio = {'e': {}, 'd': defaultdict(list)}
for k in ('e', 'd'):
    for a in Lo[k]:
        for b in Ro[k]:
            h = neg(add(a, b))
            if h in Rs:
                i, j = old[a].generation, old[b].generation
                if k == 'e': trio['e'][(i, j)] = (a, b, h)
                else: trio['d'][(i, j)].append((a, b, h))
say('triples: e', len(trio['e']), ' d', sum(len(v) for v in trio['d'].values()), ' (d per (i,j):', sorted({len(v) for v in trio['d'].values()}), ')')
# T as a charge on all 128 matter roots: fit with old charges; to read the difference formula
matter = Lb.matter_roots()
def colw(l): c = l.colour if isinstance(l.colour, tuple) else (0, 0); return c
rows = []
for r in matter:
    l = old[r]; b = BL_old(l.kind)
    rows.append((r, l.Y, l.T3, colw(l)[0], colw(l)[1], b if not l.kind.startswith('-') else b, str(l.generation)))
# B-L with sign already in BL_old? kind '-x' lstripped -> need sign
def BL(l):
    s = -1 if l.kind.startswith('-') else 1; return s * BL_old(l.kind)
a_, b_, c1, c2, d_ = sp.symbols('a b c1 c2 d'); ks = sp.symbols('k0:8')
gens = sorted({str(old[r].generation) for r in matter}); eqs = []
for r in matter:
    l = old[r]; col = colw(l)
    eqs.append(sp.Eq(a_ * sp.Rational(l.Y.numerator, l.Y.denominator) + b_ * sp.Rational(l.T3.numerator, l.T3.denominator) + c1 * col[0] + c2 * col[1]
                     + d_ * sp.Rational(BL(l).numerator, BL(l).denominator), T(fr[r])))
sol = sp.solve(eqs, [a_, b_, c1, c2, d_], dict=True)
say('T = a Y + b T3 + c1 p1 + c2 p3 + d (B-L) on the 128 matter roots (no generation term):', sol)
OUT['T_charge_old'] = {str(k): str(v) for k, v in sol[0].items()} if sol else None
# per (i,j): list
say('\n--- old: rows (i, j) | lepton (T_a, |s|^2, m2_a ; T_b, m2_b ; h T, m2) | down colour: (T_a, T_b, T_h) | d(T_a) d(s4_a) | same h root? same frame h?')
oldrows = []
for (i, j) in sorted(trio['e']):
    a, b, h = trio['e'][(i, j)]
    for (ad, bd, hd) in sorted(trio['d'][(i, j)], key=lambda t: colw(old[t[0]])):
        c = colw(old[ad])
        dva = sub(fr[a], fr[ad]); dvb = sub(fr[b], fr[bd]); dvh = sub(fr[h], fr[hd])
        assert add(dva, dvb, dvh) == (0, 0, 0, 0)
        rec = dict(i=i, j=j, colour_a=c, colour_b=colw(old[bd]), same_h_root=(h == hd), same_h_frame=(fr[h] == fr[hd]),
                   Ta_L=T(fr[a]), Ta_D=T(fr[ad]), Tb_L=T(fr[b]), Tb_D=T(fr[bd]), Th_L=T(fr[h]), Th_D=T(fr[hd]),
                   m2a_L=m2(fr[a]), m2a_D=m2(fr[ad]), m2b_L=m2(fr[b]), m2b_D=m2(fr[bd]), m2h_L=m2(fr[h]), m2h_D=m2(fr[hd]),
                   dT_a=T(dva), dT_b=T(dvb), dT_h=T(dvh), ds4_a=s4(dva), ds4_b=s4(dvb), ds4_h=s4(dvh), dv_a=dva, dv_b=dvb, dv_h=dvh,
                   sa_L=s4(fr[a]), sa_D=s4(fr[ad]), sb_L=s4(fr[b]), sb_D=s4(fr[bd]), pure_time_a=len(set(dva)) == 1)
        oldrows.append(rec)
        say('  ', (i, j), 'col', c, '| Ta', T(fr[a]), T(fr[ad]), '| Tb', T(fr[b]), T(fr[bd]), '| Th', T(fr[h]), T(fr[hd]), '| dT_a', T(dva), 'dT_b', T(dvb), 'dT_h', T(dvh),
            '| ds4_a', tuple(map(int, s4(dva))), '| same h root', h == hd, 'same h frame', fr[h] == fr[hd])
say('\nold summary: same h root on', sum(r['same_h_root'] for r in oldrows), 'of', len(oldrows), '; same h frame on', sum(r['same_h_frame'] for r in oldrows),
    '; leg difference pure time on', sum(r['pure_time_a'] for r in oldrows), '; dT_a values', sorted(Counter(r['dT_a'] for r in oldrows).items()),
    '; dT_b', sorted(Counter(r['dT_b'] for r in oldrows).items()), '; dT_h', sorted(Counter(r['dT_h'] for r in oldrows).items()))
say('  m2 of the legs: lepton a', sorted(Counter(r['m2a_L'] for r in oldrows).items()), ' down a', sorted(Counter(r['m2a_D'] for r in oldrows).items()))
say('  m2 of h: lepton', sorted(Counter(r['m2h_L'] for r in oldrows).items()), ' down', sorted(Counter(r['m2h_D'] for r in oldrows).items()))
say('  kinds of the single legs differ: all (e vs d, e^c vs d^c).')
# formula for dT_a in the charges (old): from the fitted form
if sol:
    s0 = sol[0]
    def Tform(l):
        col = colw(l); return s0[a_] * sp.Rational(l.Y.numerator, l.Y.denominator) + s0[b_] * sp.Rational(l.T3.numerator, l.T3.denominator) + s0[c1] * col[0] + s0[c2] * col[1] + s0[d_] * sp.Rational(BL(l).numerator, BL(l).denominator)
    bad = 0; fm = Counter()
    for (i, j) in sorted(trio['e']):
        a, b, h = trio['e'][(i, j)]
        for (ad, bd, hd) in trio['d'][(i, j)]:
            la, lb = old[a], old[ad]
            fa = Tform(la) - Tform(lb)
            if fa != sp.Integer(T(fr[a]) - T(fr[ad])): bad += 1
            fm[(str(la.Y - lb.Y), str(la.T3 - lb.T3), str(BL(la) - BL(lb)), str(colw(lb)))] += 1
    say('  dT_a = T-form(e) - T-form(d_c): formula reproduces on all triples, failures', bad)
    say('  (dY, dT3, d(B-L), colour (p1,p3) of the quark) counts:', dict(fm))
# generation geometry old: spatial parts of leg e, d at the same copy
sp_by = defaultdict(set)
for r in matter:
    l = old[r]
    if l.kind in ('e', 'd', 'e^c', 'd^c'): sp_by[(l.kind, l.generation)].add(s4(fr[r]))
say('  spatial part x4 by (kind, copy): one value each?', all(len(v) == 1 for v in sp_by.values()),
    '; e and d at the same copy equal?', all(sp_by[('e', g)] == sp_by[('d', g)] for g in (1, 2, 3, 4)))
OUT['old_rows'] = oldrows

# ---- old: colour sum
say('\n--- old: sum over the three colours of the down legs against the lepton')
cs = []
for (i, j) in sorted(trio['e']):
    a, b, h = trio['e'][(i, j)]
    Sa = add(*[fr[t[0]] for t in trio['d'][(i, j)]]); Sb = add(*[fr[t[1]] for t in trio['d'][(i, j)]]); Sh = add(*[fr[t[2]] for t in trio['d'][(i, j)]])
    da = sub(Sa, tuple(3 * x for x in fr[a])); db = sub(Sb, tuple(3 * x for x in fr[b])); da1 = sub(Sa, fr[a])
    cs.append(dict(i=i, j=j, Sa_minus_3a=da, Sb_minus_3b=db, Sa_minus_a=da1, Sa_T=T(Sa), Sa_s4=s4(Sa), Sh_minus_3h=sub(Sh, tuple(3 * x for x in fr[h]))))
say('  S_a - 3 v(a_L): values', sorted({c['Sa_minus_3a'] for c in cs}), ' S_b - 3 v(b_L):', sorted({c['Sb_minus_3b'] for c in cs}), ' S_h - 3 v(h_L):', sorted({c['Sh_minus_3h'] for c in cs}))
say('  S_a - v(a_L) (not tripled): distinct', len({c['Sa_minus_a'] for c in cs}), 'values (depends on the generation)')
say('  set frame (sum of 3 colours of a): own time', sorted({c['Sa_T'] for c in cs}), '; spatial x4 = 3 x one generation s: ', 'yes' if all(all(x % 3 == 0 for x in c['Sa_s4']) for c in cs) else 'no')
OUT['old_colour_sum'] = cs

# ================= TICK LABELS =================
def lab(r): return Lb._turning_label(Lb._y(r, Lb.CSB5))
def places(r):
    l = lab(r)
    if l is None: return None
    return frozenset([l[1]]) if l[0] == '1' else frozenset(l[1]) if l[0] == '2' else None
PN = {0: '1', 1: '2', 2: '3', 3: '4', 4: 'X'}
pn = lambda p: ''.join(PN[i] for i in sorted(p))
kind = lambda r: tk[r].kind
def cstate(r):
    y = Lb._y(r, Lb.CS5); return tuple(y[i] - sum(y[:3]) / 3 for i in range(3))
ten = [r for r in R if kind(r) == 'L' and tk[r].charge == 0]; hp = {pn(places(r)): r for r in ten}
La = [r for r in R if kind(r) == 'L' and tk[r].charge == -1]; Eb = [r for r in R if kind(r) == 'e^c']
Qd = [r for r in R if kind(r) == 'Q' and tk[r].charge == Fr(-1, 3)]; Db = [r for r in R if kind(r) == 'd^c']
say('\nTICK LABELS. L(-1):', len(La), 'e^c:', len(Eb), 'Q(-1/3):', len(Qd), 'd^c:', len(Db), ' ten joining roots:', len(ten))
tl = {}; td = defaultdict(list)
for a in La:
    for b in Eb:
        h = neg(add(a, b))
        if h in set(ten): tl[(pn(places(h)), list(places(b))[0])] = (a, b, h)
for a in Qd:
    for b in Db:
        h = neg(add(a, b))
        if h in set(ten): td[(pn(places(h)), list(places(a))[0])].append((a, b, h))
say('triples: lepton', len(tl), ' down', sum(len(v) for v in td.values()), ' per (P,k):', sorted({len(v) for v in td.values()}))
# is k the place of the Q (left) for down? and of e^c for lepton
trows = []
for key in sorted(tl, key=lambda x: (x[0], x[1])):
    a, b, h = tl[key]
    for (ad, bd, hd) in sorted(td[key], key=lambda t: cstate(t[0])):
        dva = sub(fr[a], fr[ad]); dvb = sub(fr[b], fr[bd]); dvh = sub(fr[h], fr[hd])
        assert add(dva, dvb, dvh) == (0, 0, 0, 0)
        trows.append(dict(P=key[0], k=PN[key[1]], colour=tuple(map(str, cstate(ad))), same_h_root=(h == hd),
                          T_aL=T(fr[a]), T_aD=T(fr[ad]), T_bL=T(fr[b]), T_bD=T(fr[bd]), T_h=T(fr[h]), m2_aL=m2(fr[a]), m2_aD=m2(fr[ad]), m2_bL=m2(fr[b]), m2_bD=m2(fr[bd]), m2_h=m2(fr[h]),
                          dT_a=T(dva), dT_b=T(dvb), ds4_a=s4(dva), ds4_b=s4(dvb), dv_a=dva, pure_time_a=len(set(dva)) == 1,
                          s4_aL=s4(fr[a]), s4_aD=s4(fr[ad]), s4_bL=s4(fr[b]), s4_bD=s4(fr[bd]), placesaL=pn(places(a)), placesbD=pn(places(bd)), T3_aD=str(tk[ad].T3)))
say('  same h root on', sum(r['same_h_root'] for r in trows), 'of', len(trows), '; leg difference pure time on', sum(r['pure_time_a'] for r in trows), '; dT_a values', sorted(Counter(r['dT_a'] for r in trows).items()))
say('  rows: P k colour | T_a (lep, down) | T_b | T_h | dT_a | ds4_a | pure time')
for r in trows: say('   ', r['P'], r['k'], r['colour'], '|', r['T_aL'], r['T_aD'], '|', r['T_bL'], r['T_bD'], '|', r['T_h'], '| dT', r['dT_a'], '| ds4', tuple(map(int, r['ds4_a'])), '|', r['pure_time_a'])
say('  distinct dv_a vectors:', len({r['dv_a'] for r in trows}), ' of', len(trows))
# the colour clock in tick labels: three own times of Q's colours at (P,k)
say('\n--- tick: the three colours of the down term at each (P,k): own times of a (Q) and b (d^c); spacing; spatial parts equal?')
clk = {}
for key in sorted(td, key=lambda x: (x[0], x[1])):
    Ta = sorted(T(fr[t[0]]) for t in td[key]); Tb = sorted(T(fr[t[1]]) for t in td[key]); sa = {s4(fr[t[0]]) for t in td[key]}
    clk[key] = (Ta, Tb, len(sa))
say('  spacing of the three own times of a:', sorted({(x[0][1] - x[0][0], x[0][2] - x[0][1]) for x in clk.values()}), ' of b:', sorted({(x[1][1] - x[1][0], x[1][2] - x[1][1]) for x in clk.values()}),
    '; distinct spatial parts of a over the colours: ', sorted({x[2] for x in clk.values()}))
# fit T on the 100 ten/five roots: charges + place terms
five = [r for r in R if kind(r) in ('Q', 'u^c', 'e^c', 'd^c', 'L')]
BLk = {'Q': Fr(1, 3), 'u^c': Fr(-1, 3), 'd^c': Fr(-1, 3), 'e^c': Fr(1), 'L': Fr(-1)}
Y_, T3_, w0, w1, bl, *g = sp.symbols('Y T3 w0 w1 bl g0:5')
def row(r, withplace):
    l = tk[r]; w = cstate(r); P = places(r)
    return [sp.Rational(l.Y.numerator, l.Y.denominator), sp.Rational(l.T3.numerator, l.T3.denominator), sp.Rational(w[0].numerator, w[0].denominator),
            sp.Rational(w[1].numerator, w[1].denominator), sp.Rational(BLk[l.kind].numerator, BLk[l.kind].denominator)] + ([int(i in P) for i in range(5)] if withplace else [])
for withplace in (False, True):
    A = sp.Matrix([row(r, withplace) for r in five]); bvec = sp.Matrix([T(fr[r]) for r in five])
    sym = [Y_, T3_, w0, w1, bl] + (g if withplace else [])
    s_ = sp.linsolve((A, bvec), *sym)
    say('  T on the 100 tick-labelled ten/five roots = a Y + b T3 + c0 w0 + c1 w1 + d (B-L)' + (' + sum of place terms g_p' if withplace else '') + ':', 'rank', A.rank(), ' solution', s_)
    OUT['T_fit_tick_place' if withplace else 'T_fit_tick'] = str(s_)
# dT between lepton and down legs expressed
say('  (tick) dT_a by (dY, dT3, d(B-L)): lepton L(-1) vs Q(-1/3): dY', tk[La[0]].Y - tk[Qd[0]].Y, 'dT3', tk[La[0]].T3 - tk[Qd[0]].T3, ' d(B-L) = -4/3 ; b: e^c vs d^c: dY', tk[Eb[0]].Y - tk[Db[0]].Y, ' d(B-L) = 4/3')
OUT['tick_rows'] = trows
# colour sum, tick
say('\n--- tick: sum over the three colours against the lepton')
tcs = []
for key in sorted(tl, key=lambda x: (x[0], x[1])):
    a, b, h = tl[key]
    Sa = add(*[fr[t[0]] for t in td[key]]); Sb = add(*[fr[t[1]] for t in td[key]])
    tcs.append(dict(P=key[0], k=PN[key[1]], Sa_minus_3a=sub(Sa, tuple(3 * x for x in fr[a])), Sb_minus_3b=sub(Sb, tuple(3 * x for x in fr[b])), Sa_minus_a=sub(Sa, fr[a]),
                    Sa_T=T(Sa), Sa_s4=s4(Sa), a_s4=s4(fr[a]), a_T=T(fr[a])))
say('  S_a - 3 v(a_L): distinct vectors', len({c['Sa_minus_3a'] for c in tcs}), ' pure time (all four equal) on', sum(len(set(c['Sa_minus_3a'])) == 1 for c in tcs), 'of', len(tcs))
for c in tcs: say('   ', c['P'], c['k'], 'S_a-3a', c['Sa_minus_3a'], ' T', T(c['Sa_minus_3a']), ' s4', tuple(map(int, s4(c['Sa_minus_3a']))), '| S_a own time', c['Sa_T'], 'lepton T_a', c['a_T'])
say('  S_a + S_b = -3 v(h) for every triple, S_b - 3 v(b_L) = -(S_a - 3 v(a_L)):', all(tuple(-x for x in c['Sa_minus_3a']) == c['Sb_minus_3b'] for c in tcs))
OUT['tick_colour_sum'] = tcs

# ================= (1) root-level quantities with the same h =================
say('\n=== (1) quantities of the three roots a, b, h: do lepton and down differ while h is the same? (tick labels: h same on all; old labels: where h is the same root)')
def qs(a, b, h):
    d = {}
    for nm, x in (('a', a), ('b', b), ('h', h)): d['ht_' + nm] = ht(x); d['EQ_' + nm] = counts(x); d['day_' + nm] = F.day_sum(x); d['T_' + nm] = T(fr[x]); d['m2_' + nm] = m2(fr[x]); d['s2_' + nm] = s2(fr[x])
    d['<a,b>'] = inner(a, b); d['<a,h>'] = inner(a, h); d['<b,h>'] = inner(b, h)
    d['<va,vb>'] = form(fr[a], fr[b]); d['<va,vh>'] = form(fr[a], fr[h]); d['<vb,vh>'] = form(fr[b], fr[h])
    d['ht_a+b'] = ht(add(a, b)); d['T_a+b'] = T(fr[a]) + T(fr[b]); d['m2_a+b'] = m2(add(fr[a], fr[b]))
    d['m2_a*m2_b'] = m2(fr[a]) * m2(fr[b]); d['m2_a+m2_b'] = m2(fr[a]) + m2(fr[b])
    d['T_a*T_b'] = T(fr[a]) * T(fr[b]); d['<va,vb>_sym'] = form(fr[a], fr[b]) + form(fr[b], fr[a])
    for nm, x in (('a', a), ('b', b)): d['<' + nm + ',th>'] = inner(x, F.THETA); d['<' + nm + ',al7>'] = inner(x, tuple(int(i == 6) for i in range(8))); d['<' + nm + ',al8>'] = inner(x, tuple(int(i == 7) for i in range(8)))
    return d
diff_t = Counter(); diff_o = Counter(); nt = 0; no = 0
for key in sorted(tl):
    a, b, h = tl[key]
    for (ad, bd, hd) in td[key]:
        if h != hd: continue
        nt += 1; q1 = qs(a, b, h); q2 = qs(ad, bd, hd)
        for k in q1:
            if q1[k] != q2[k]: diff_t[k] += 1
for (i, j) in sorted(trio['e']):
    a, b, h = trio['e'][(i, j)]
    for (ad, bd, hd) in trio['d'][(i, j)]:
        if h != hd: continue
        no += 1; q1 = qs(a, b, h); q2 = qs(ad, bd, hd)
        for k in q1:
            if q1[k] != q2[k]: diff_o[k] += 1
say('tick: pairs (lepton triple, down triple) with the same h root:', nt, '; quantity: number of pairs on which it differs')
say('  ', dict(sorted(diff_t.items())), ' | never differ:', sorted(set(qs(*tl[next(iter(tl))]).keys()) - set(diff_t)))
say('old: pairs with the same h root:', no, '; ', dict(sorted(diff_o.items())), ' | never differ:', sorted(set(qs(*trio['e'][(1, 2)]).keys()) - set(diff_o)) if no else '-')
OUT['q_diff_tick'] = dict(diff_t); OUT['q_diff_old'] = dict(diff_o); OUT['n_same_h'] = dict(tick=nt, old=no)
# ================= (2) joining roots: closings =================
say('\n=== (2) closings: for each left state a, all (b, h) with a + b + h = 0, b of the right kind, h ANY root; and h restricted to the joining kind')
def closings(La_, Rb_, hset):
    res = defaultdict(list); Rbs = set(Rb_)
    for a in La_:
        for b in Rb_:
            h = neg(add(a, b))
            if h in hset: res[a].append((b, h))
    return res
allR = Rs
for nm, La_, Rb_ in (('tick lepton (L-1, e^c)', La, Eb), ('tick down (Q-1/3, d^c)', Qd, Db)):
    ca = closings(La_, Rb_, allR); cj = closings(La_, Rb_, set(ten))
    say(' ', nm, ': closings per left state, h any root:', sorted(Counter(len(v) for v in ca.values()).items()), ' ; h among the ten:', sorted(Counter(len(v) for v in cj.values()).items()),
        '; kinds of h:', sorted(Counter(tk[h].kind for v in ca.values() for _, h in v).items()), '; distinct h:', len({h for v in cj.values() for _, h in v}), ' (pairs', sorted({pn(places(h)) for v in cj.values() for _, h in v}), ')')
    OUT['closings_' + nm] = dict(per_left_anyh=sorted(Counter(len(v) for v in ca.values()).items()), per_left_ten=sorted(Counter(len(v) for v in cj.values()).items()))
# the same, with colour matched: down left state, per P (the P-set per left state)
for nm, La_, Rb_ in (('lepton', La, Eb), ('down', Qd, Db)):
    cj = closings(La_, Rb_, set(ten)); a0 = sorted(cj)[0]
    say(' ', nm, 'one left state: place', pn(places(a0)), 'T', T(fr[a0]), '; its joining roots: pairs', sorted(pn(places(h)) for _, h in cj[a0]), ' with right states of places', [pn(places(b)) for b, _ in cj[a0]])
# sets over the whole term
Hl = {h for v in closings(La, Eb, set(ten)).values() for _, h in v}; Hd = {h for v in closings(Qd, Db, set(ten)).values() for _, h in v}
say('  sets of joining roots over the whole term: lepton', len(Hl), ' down', len(Hd), ' equal:', Hl == Hd)
# fixed h: count of left states joined by h
for p in sorted(hp):
    h = hp[p]; nl = sum(1 for a in La for b in Eb if add(a, b, h) == (0,) * 8); nd = sum(1 for a in Qd for b in Db if add(a, b, h) == (0,) * 8)
    say('   h on pair', p, ': lepton triples', nl, ' down triples', nd, '(ratio', Fr(nd, nl) if nl else '-', ')')
# old: joining roots
Hlo = {t[2] for t in trio['e'].values()}; Hdo = {t[2] for v in trio['d'].values() for t in v}
say('old: joining roots lepton', len(Hlo), ' down', len(Hdo), ' equal sets:', Hlo == Hdo, ' ; per (i,j): lepton 1 root, down roots:', sorted(Counter(len({t[2] for t in v}) for v in trio['d'].values()).items()),
    ' down h equals lepton h:', sum(1 for (i, j), v in trio['d'].items() for t in v if t[2] == trio['e'][(i, j)][2]), 'of', sum(len(v) for v in trio['d'].values()))
# old: closings per left state with any h
for nm, La_, Rb_ in (('old lepton (e, e^c)', Lo['e'], Ro['e']), ('old down (d, d^c)', Lo['d'], Ro['d'])):
    ca = closings(La_, Rb_, allR)
    say(' ', nm, 'closings per left state, h any root:', sorted(Counter(len(v) for v in ca.values()).items()), ' kinds of h (old):', sorted(Counter(old[h].kind for v in ca.values() for _, h in v).items()))
    OUT['closings_' + nm] = sorted(Counter(len(v) for v in ca.values()).items())
# old: the three colours, h on the same lepton h frame? list of h roots per (i,j) as colour-resolved
say('old, pair (1,2): lepton h', trio['e'][(1, 2)][2], 'down h by colour', [t[2] for t in trio['d'][(1, 2)]])
json.dump(OUT, open('sims/run1993/results.json', 'w'), default=str, indent=1)

# ================= (4) vector-valued formula, tick labels: v = Y V_Y + T3 V_T3 + w0 V_w0 + w1 V_w1 + sum_{p in places} V_p =================
say('\n=== (4) the frame as a linear form in the tick charges and the places (100 ten/five roots; exact)')
A = sp.Matrix([row(r, True) for r in five])   # columns: Y, T3, w0, w1, B-L, g0..g4
Acols = [0, 1, 2, 3, 5, 6, 7, 8, 9]            # B-L dropped first; test it separately
sols = []
for withBL in (False, True):
    cols = list(range(10)) if withBL else Acols
    Ab = A.extract(list(range(len(five))), cols)
    V = []
    ok = True
    for i in range(4):
        bv = sp.Matrix([fr[r][i] for r in five])
        s_ = sp.linsolve((Ab, bv), *sp.symbols('x0:%d' % len(cols)))
        if not s_: ok = False; break
        V.append(list(next(iter(s_))))
    say('  with B-L column' if withBL else '  without B-L column', ': rank', Ab.rank(), 'unknowns', len(cols), ' exact solution for all four day sums:', ok)
    if ok: sols.append((withBL, cols, V))
wb, cols, V = sols[0]
names = ['Y', 'T3', 'w0', 'w1', 'p1', 'p2', 'p3', 'p4', 'pX']
VV = {n: tuple(V[i][c] for i in range(4)) for c, n in enumerate(names)}
for n in names: say('   V_%s' % n, VV[n], ' T-part', sum(VV[n]), ' s4', tuple(int(4 * x - sum(VV[n])) for x in VV[n]))
OUT['V_tick'] = {n: [str(x) for x in VV[n]] for n in names}
def vform(r):
    l = tk[r]; w = cstate(r); P = places(r)
    vec = [VV['Y'][i] * l.Y + VV['T3'][i] * l.T3 + VV['w0'][i] * w[0] + VV['w1'][i] * w[1] + sum(VV[PN[p] if PN[p] != 'X' else 'pX'][i] if False else 0 for p in P) for i in range(4)]
    pk = {0: 'p1', 1: 'p2', 2: 'p3', 3: 'p4', 4: 'pX'}
    return tuple(VV['Y'][i] * sp.Rational(l.Y.numerator, l.Y.denominator) + VV['T3'][i] * sp.Rational(l.T3.numerator, l.T3.denominator) + VV['w0'][i] * sp.Rational(w[0].numerator, w[0].denominator)
                 + VV['w1'][i] * sp.Rational(w[1].numerator, w[1].denominator) + sum(VV[pk[p]][i] for p in P) for i in range(4))
bad = sum(1 for r in five if tuple(vform(r)) != tuple(sp.Integer(x) for x in fr[r])); say('  formula reproduces v on the 100 roots; failures', bad)
# do the B-L column alone fit (it should be a combination)
say('  B-L as a combination of the others: B-L column in the span of the other nine columns:', A.extract(list(range(len(five))), list(range(10))).rank() == A.extract(list(range(len(five))), Acols).rank())
# leg differences from the formula
badd = 0
for key in sorted(tl):
    a, b, h = tl[key]
    for (ad, bd, hd) in td[key]:
        if tuple(vform(a)) != tuple(sp.Integer(x) for x in fr[a]): badd += 1
say('  lepton legs reproduced; failures', badd)
# symbolic leg difference: lepton a on S, down a_D Q at k colour w
say('  dv_a = v(L on S) - v(Q_k colour w) = (-1/2 - 1/6) V_Y + (0) V_T3 - w0 V_w0 - w1 V_w1 + V_S - V_k  with V_S = V_s + V_t:')
dY = tuple(sp.Rational(-2, 3) * VV['Y'][i] for i in range(4)); say('     colour-free, place-free part (-2/3) V_Y =', dY, ' T', sum(dY), ' (T-part -12 d(B-L)? d(B-L) = -4/3 ->', sp.Rational(-12) * sp.Rational(-4, 3), 'is the OLD labels'' value)')
say('     V_w0 =', VV['w0'], ' V_w1 =', VV['w1'], ' T(V_w0) =', sum(VV['w0']), ' T(V_w1) =', sum(VV['w1']))
# Is the leg difference the same for all three colours up to V_w? verify formula on all 90
bad = 0; pk = {0: 'p1', 1: 'p2', 2: 'p3', 3: 'p4', 4: 'pX'}
for key in sorted(tl):
    a, b, h = tl[key]; S = places(a)
    for (ad, bd, hd) in td[key]:
        w = cstate(ad); k = list(places(ad))[0]
        pred = tuple(dY[i] - w[0] * VV['w0'][i] * 1 - w[1] * VV['w1'][i] + sum(VV[pk[p]][i] for p in S) - VV[pk[k]][i] for i in range(4))
        pred = tuple(sp.Rational(x.numerator, x.denominator) if isinstance(x, Fr) else x for x in pred)
        pred = tuple(sp.nsimplify(x) for x in pred)
        if tuple(pred) != tuple(sp.Integer(x) for x in sub(fr[a], fr[ad])): bad += 1
say('  formula dv_a = -(2/3) V_Y - w0 V_w0 - w1 V_w1 + (V_S - V_k) on all 90 pairs: failures', bad)
# the colour sum formula
badc = 0
for key in sorted(tl):
    a, b, h = tl[key]; S = places(a); k = key[1]
    pred = tuple(2 * VV['Y'][i] + 3 * (VV[pk[k]][i] - sum(VV[pk[p]][i] for p in S)) for i in range(4))
    pred = tuple(sp.nsimplify(x) for x in pred)
    Sa = add(*[fr[t[0]] for t in td[key]])
    if tuple(pred) != tuple(sp.Integer(x) - 3 * 0 for x in sub(Sa, tuple(3 * x for x in fr[a]))): badc += 1
say('  colour sum: S_a - 3 v(a_L) = 2 V_Y + 3 (V_k - V_S) on all 30: failures', badc, ';  2 V_Y =', tuple(2 * x for x in VV['Y']), ' (the part the same for all generations)')
# the colour sum of the whole triangle
okc = all(add(*[add(fr[t[0]], fr[t[1]]) for t in td[key]]) == tuple(3 * x for x in add(fr[tl[key][0]], fr[tl[key][1]])) for key in tl)
say('  sum over the three colours of (a_D + b_D) = 3 (a_L + b_L) = -3 v(h) on all 30:', okc)
# old labels: the same
okco = all(add(*[add(fr[t[0]], fr[t[1]]) for t in trio['d'][k]]) == tuple(3 * x for x in add(fr[trio['e'][k][0]], fr[trio['e'][k][1]])) for k in trio['e'])
say('  old: sum over colours of (a_D + b_D) = 3 (a_L + b_L) on all 12:', okco)
# where the tick's lepton-down leg difference is pure time: which (P,k,colour)
pt = [(r['P'], r['k'], r['colour']) for r in trows if r['pure_time_a']]
say('  tick: pure-time leg differences at', pt)
# tick: dT_a values by (S, k, colour class)
dd = defaultdict(set)
for r in trows: dd[(r['placesaL'], r['k'])].add((r['dT_a']))
say('  dT_a by (places of the lepton left state, k): ', {k: sorted(v) for k, v in sorted(dd.items())})
