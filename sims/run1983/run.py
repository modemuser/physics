"""Run 1983: a frame as a moving body; the mass term as a triangle in space-time. Exact (Fractions, sympy surds);
logarithms only at the end (mpmath, 12 digits). src/python/physics/ read-only. Tick's own labels (tk) and older labels (old) as stated."""
import sys; sys.dont_write_bytecode = True
import physics.frame as F, physics.labels as Lb
from collections import Counter, defaultdict
from fractions import Fraction as Fr
import sympy as sp, mpmath as mp
mp.mp.dps = 30
R = list(F.ROOTS); Rs = set(R)
fr = {r: tuple(F.frame(r)) for r in R}; tk = {r: Lb.tick_frame_label(r) for r in R}; old = {r: Lb.old_label(r) for r in R}
add = lambda *vs: tuple(map(sum, zip(*vs))); neg = lambda v: tuple(-x for x in v)
T = lambda v: sum(v); m2 = lambda v: T(v) ** 2 - sum(x * x for x in v)
spat = lambda v: tuple(Fr(4 * x - T(v), 4) for x in v)
s2 = lambda v: sum(x * x for x in spat(v))
ip = lambda u, v: sum(a * b for a, b in zip(u, v)) - T(u) * T(v)          # <u,v> of the form
Q = lambda q: sp.Rational(q.numerator, q.denominator) if isinstance(q, Fr) else sp.Rational(q)
def sq(q): return sp.sqrt(Q(q))
def lg(x, d=12): return mp.nstr(mp.log(mp.mpf(sp.N(x, 30))), d)
def tp(v):                                  # time-like, null, space-like
    m = m2(v); return 'T' if m > 0 else ('N' if m == 0 else 'S')
def hdr(s): print('\n' + '=' * 6, s)
assert all(Fr(3, 4) * T(fr[r]) ** 2 - s2(fr[r]) == m2(fr[r]) for r in R)
# ---------------------------------------------------------------- 1
hdr('1. every root as a moving body: tanh^2 = |s|^2/((3/4)T^2) (time-like only)')
matter = [r for r in R if s2(fr[r]) == 5]
print('roots with |s|^2 = 5:', len(matter), '; other |s|^2 values:', sorted(Counter(s2(fr[r]) for r in R if s2(fr[r]) != 5).items()))
def move(r):
    v = fr[r]; t = T(v); th2 = s2(v) / (Fr(3, 4) * t * t) if t else None
    return t, s2(v), th2
rows = Counter()
for r in R:
    t, s, th2 = move(r)
    if th2 is not None and th2 < 1: rows[(abs(t), s, th2)] += 1
print('time-like roots grouped by (|T|, |s|^2, tanh^2): count   cosh^2 = 1/(1-tanh^2)   v/c = sqrt(tanh^2)   Doppler e^(2eta) = (1+t)/(1-t)   eta = atanh(t)')
for (t, s, th2), n in sorted(rows.items()):
    tt = sq(th2); c2 = 1 / (1 - Q(th2)); dop = sp.radsimp((1 + tt) / (1 - tt))
    print(f'  |T|={t:2d} |s|^2={int(s) if s==int(s) else s} tanh^2={th2} n={n}  cosh^2={c2}  v/c={tt}  Doppler={dop}  eta={lg(dop)}/2 -> {mp.nstr(mp.log(mp.mpf(sp.N(dop,30)))/2,12)}')
print('space-like/null roots by (T, |s|^2, m^2):', sorted(Counter((T(fr[r]), s2(fr[r]), m2(fr[r])) for r in R if m2(fr[r]) <= 0).items()))
print('T=2 matter step: tanh^2 =', Fr(5) / (Fr(3, 4) * 4), '> 1: space-like')
targets = {'sqrt3/2': Fr(3, 4), '1/2': Fr(1, 4), '1/3': Fr(1, 9), '3/5': Fr(9, 25)}
th2all = {move(r)[2] for r in R if move(r)[2] is not None}
print('speeds asked for, tanh^2 values:', {k: str(v) for k, v in targets.items()})
print('  roots with tanh^2 exactly in that set:', {k: sum(1 for r in R if move(r)[2] == v) for k, v in targets.items()})
print('  all distinct tanh^2 among 240 roots:', sorted(map(str, th2all)))
print('  rational velocity (tanh^2 a rational square) among time-like roots:', [str(x) for x in th2all if x < 1 and sp.sqrt(Q(x)).is_rational])
print('  by tick-label kind (matter, time-like):')
kd = defaultdict(set)
for r in R:
    t, s, th2 = move(r)
    if th2 is not None: kd[tk[r].kind].add((abs(t), str(th2)))
for k, v in sorted(kd.items()): print('    ', k, sorted(v))
kd = defaultdict(set)
for r in R:
    t, s, th2 = move(r); l = old[r]
    if th2 is not None: kd[(l.kind, l.generation)].add((abs(t), str(th2)))
print('  older labels (kind, generation):')
for k, v in sorted(kd.items(), key=str): print('    ', k, sorted(v))
# ---------------------------------------------------------------- triples
def rel(u, v):
    """relative motion of two frames: type pair, cosh or sinh (exact), orientation sign, area^2 (of the triangle's side pair)"""
    mu, mv = m2(u), m2(v); p = ip(u, v); G = mu * mv - p * p      # Gram det of (u,v) is G with sign convention <u,u> = -m2
    return mu, mv, p, G
def relinfo(u, v):
    mu, mv, p, G = rel(u, v)
    A2 = -Fr(G, 4) if not isinstance(G, Fr) else -G / 4
    if mu > 0 and mv > 0:
        c = sp.radsimp(Q(abs(p)) / sp.sqrt(Q(mu) * Q(mv))); eta = sp.log(c + sp.sqrt(c * c - 1)); sgn = 1 if p < 0 else -1
        # orientation: both same time direction iff -<u,v> > 0
        return ('TT', c, sgn, A2)
    if mu * mv == 0: return ('null', None, 0, A2)
    if mu > 0 or mv > 0:
        s_ = sp.radsimp(Q(p) / sp.sqrt(Q(abs(mu)) * Q(abs(mv)))); return ('TS', s_, 1 if p > 0 else -1, A2)
    s_ = sp.radsimp(Q(p) / sp.sqrt(Q(abs(mu)) * Q(abs(mv)))); return ('SS', s_, 1 if p > 0 else -1, A2)
def eta_of(info):
    k, c, sg, A2 = info
    if k == 'TT': return mp.acosh(mp.mpf(sp.N(c, 30)))
    if k in ('TS', 'SS'): return mp.asinh(mp.mpf(sp.N(abs(c), 30))) if k == 'TS' else (mp.acosh(mp.mpf(sp.N(abs(c), 30))) if abs(c) >= 1 else None)
    return None
def eexp(info):                              # exact e^eta for TT
    k, c, sg, A2 = info
    return sp.radsimp(c + sp.sqrt(c * c - 1)) if k == 'TT' else None
def tri(a, b, h):
    v = [fr[a], fr[b], fr[h]]; names = ['ab', 'ah', 'bh']
    out = {}
    for nm, (i, j) in zip(names, [(0, 1), (0, 2), (1, 2)]): out[nm] = relinfo(v[i], v[j])
    return out
def tri_check(a, b, h):
    """law of cosines: m_h^2 = m_a^2 + m_b^2 - 2<a,b> and its cyclic partners, exactly (squares), and area equalities"""
    va, vb, vh = fr[a], fr[b], fr[h]
    ok1 = m2(vh) == m2(va) + m2(vb) - 2 * ip(va, vb) and m2(va) == m2(vb) + m2(vh) - 2 * ip(vb, vh) and m2(vb) == m2(va) + m2(vh) - 2 * ip(va, vh)
    A = [rel(va, vb)[3], rel(va, vh)[3], rel(vb, vh)[3]]
    ok2 = A[0] == A[1] == A[2]
    return ok1, ok2
# ---- tick's own labels (as run1977)
e = lambda k: tuple(int(i == k - 1) for i in range(8)); TH = tuple(F.THETA)
def lab(r): return Lb._turning_label(Lb._y(r, Lb.CSB5))
def places(r):
    l = lab(r)
    if l is None: return None
    if l[0] == '1': return frozenset([l[1]])
    if l[0] == '2': return frozenset(l[1])
    return None
PN = {0: '1', 1: '2', 2: '3', 3: '4', 4: 'X'}; pn = lambda p: ''.join(PN[i] for i in sorted(p)); ALL = frozenset(range(5))
kind = lambda r: tk[r].kind
ten = [r for r in R if kind(r) == 'L' and tk[r].charge == 0]; nbar = [r for r in R if kind(r) == 'Lbar' and tk[r].charge == 0]
Tn = set(ten) | set(nbar)
terms = {'lepton': ([r for r in R if kind(r) == 'L' and tk[r].charge == -1], [r for r in R if kind(r) == 'e^c']),
         'down': ([r for r in R if kind(r) == 'Q' and tk[r].charge == Fr(-1, 3)], [r for r in R if kind(r) == 'd^c']),
         'up': ([r for r in R if kind(r) == 'Q' and tk[r].charge == Fr(2, 3)], [r for r in R if kind(r) == 'u^c'])}
trip = defaultdict(list)
for tn, (La, Rb) in terms.items():
    for a in La:
        for b in Rb:
            h = neg(add(a, b))
            if h in Tn: trip[tn].append((a, b, h))
hdr('2. the mass triangle: tick labels. triples ' + str({k: len(v) for k, v in trip.items()}))
# law of cosines identities on every triple
allt = [(tn, a, b, h) for tn, tl in trip.items() for a, b, h in tl]
chk = Counter(tri_check(a, b, h) for _, a, b, h in allt)
print('law of cosines (m_h^2 = m_a^2 + m_b^2 - 2<v_a,v_b> and cyclic) and equal areas of the three side pairs, (ok1, ok2):', dict(chk))
def hl(r): return r  # placeholder
def fmt_info(i):
    k, c, sg, A2 = i
    if k == 'TT': return f"TT cosh={c}{'(same time dir)' if sg > 0 else '(opposed)'}"
    if k == 'null': return 'null'
    return f"{k} {'sinh' if k == 'TS' else 'cosh'}={c}"
def hyp_additivity(a, b, h):
    """all three time-like: with future-pointing unit vectors the three rapidities of a 1+1 plane: largest = sum of the other two"""
    ii = tri(a, b, h)
    if not all(m2(fr[x]) > 0 for x in (a, b, h)): return None
    et = {nm: eta_of(ii[nm]) for nm in ii}
    big = max(et, key=lambda k: et[k]); rest = [k for k in et if k != big]
    return abs(et[big] - sum(et[k] for k in rest)) < mp.mpf(10) ** -20, [mp.nstr(et[k], 8) for k in ('ab', 'ah', 'bh')]
agg = defaultdict(list)
for tn, a, b, h in allt:
    ty = tuple(tp(fr[x]) for x in (a, b, h))
    agg[(tn, ty)].append((a, b, h))
print('\n(term, types of a,b,h): number of triples')
for k, v in sorted(agg.items()): print('  ', k, len(v))
print('\nall-time-like triples: is the largest relative rapidity the sum of the other two (the three frames lie in one 1+1 plane)?')
for tn in trip:
    res = Counter()
    for a, b, h in trip[tn]:
        r_ = hyp_additivity(a, b, h)
        if r_ is not None: res[r_[0]] += 1
    print('  ', tn, dict(res))
print('\nis the plane of the three frames of signature (1,1)? (area^2 = -G/4 > 0, Lorentzian plane) by term and types:')
for k, v in sorted(agg.items()):
    A2 = Counter(rel(fr[a], fr[b])[3] for a, b, h in v)
    print('  ', k, 'G = m2a m2b - <a,b>^2 signs:', Counter((1 if g > 0 else -1 if g < 0 else 0) for g in A2.elements()), ' distinct area^2 = -G/4:', len(set(-Fr(g) / 4 for g in A2.elements())))
# tabulate by m2 of the three
print('\ntable: term | place triple (a,b,h pairs) | (T,m2) of a,b,h | cosh/sinh of (a,b),(a,h),(b,h) exact | rapidities | area^2 = -G/4 [one representative; colour/weak states with the same values merged]')
seen = {}
def key(tn, a, b, h): return (tn, pn(places(a)), pn(places(b)), pn(places(h if kind(h) == 'L' else neg(h))), tuple((T(fr[x]), m2(fr[x])) for x in (a, b, h)), tuple(ip(fr[x], fr[y]) for x, y in ((a, b), (a, h), (b, h))))
cnt = Counter(); rep = {}
for tn, a, b, h in allt:
    k = key(tn, a, b, h); cnt[k] += 1; rep.setdefault(k, (a, b, h))
def line(k, abh):
    tn, pa, pb, ph, tm, ips = k; a, b, h = abh; ii = tri(a, b, h)
    et = []
    for nm in ('ab', 'ah', 'bh'):
        x = eta_of(ii[nm]); et.append(mp.nstr(x, 12) if x is not None else '-')
    return f'{tn:6s} a{pa:>2s} b{pb:>2s} h{ph:>2s} n={cnt[k]:2d} | (T,m2) {tm} | ' + ' ; '.join(fmt_info(ii[nm]) for nm in ('ab', 'ah', 'bh')) + ' | eta ' + ','.join(et) + f' | A2={-Fr(rel(fr[a], fr[b])[3]) / 4}'
for k in sorted(cnt): print('  ' + line(k, rep[k]))
# ---- older labels (as run1974)
hdr('2b. the same with the older labels (run 1974 triples: left a, right b a conjugate of the same kind, h = -(a+b) a root)')
L = {'e': [], 'nu': [], 'u': [], 'd': []}; Rt = {'e': [], 'nu': [], 'u': [], 'd': []}
for r in R:
    l = old[r]
    if l.generation is None or l.generation < 0: continue
    if l.kind in L: L[l.kind].append(r)
    if l.kind.endswith('^c') and l.kind[:-2] in Rt: Rt[l.kind[:-2]].append(r)
otrip = []
for k in L:
    for a in L[k]:
        for b in Rt[k]:
            h = neg(add(a, b))
            if h in Rs: otrip.append((k, old[a].generation, old[b].generation, a, b, h))
print('old-label triples:', len(otrip), ' law of cosines/equal areas:', dict(Counter(tri_check(a, b, h) for _, _, _, a, b, h in otrip)))
agg2 = defaultdict(list)
for k, gi, gj, a, b, h in otrip: agg2[(k, gi, gj)].append((a, b, h))
print('(kind, gen a, gen b): n | types a,b,h | distinct (m2a,m2b,m2h) | cosh of (a,b) as exact set ; rapidities')
for key_, v in sorted(agg2.items()):
    ty = Counter(tuple(tp(fr[x]) for x in t) for t in v)
    ms = Counter(tuple(m2(fr[x]) for x in t) for t in v)
    cs = {}
    for a, b, h in v:
        ii = tri(a, b, h); cs[(fmt_info(ii['ab']), fmt_info(ii['ah']), fmt_info(ii['bh']))] = tuple(eta_of(ii[n]) for n in ('ab', 'ah', 'bh'))
    print('  ', key_, len(v), dict(ty), dict(ms))
    for kk, vv in sorted(cs.items()): print('        ', kk, [mp.nstr(x, 10) if x is not None else '-' for x in vv])
# ---------------------------------------------------------------- 3
hdr("3. sizes from rapidities (a guide only): joining root on a pair holding X (tick's labels), three generations = the places outside the pair")
hp = {pn(places(r)): r for r in ten}
meas = {'lepton (e,mu,tau)': (1, 206.77, 3477), 'down': (1, 19.77, 890.6), 'up': (1, 589.3, 79909)}   # from CRY-1673 note: run 1926 cache (a GUIDE only)
res3 = {}
for p in sorted(hp):
    P = places(hp[p])
    if 4 not in P: continue
    gens = sorted(ALL - P)
    for tn in ('lepton', 'down', 'up'):
        if tn == 'up': continue
        rowk = defaultdict(list)
        for a, b, h in trip[tn]:
            if places(h) != P: continue
            ten_r = a if len(places(a)) == 1 else b
            k = list(places(ten_r))[0]
            rowk[k].append((a, b, h))
        print(f'  pair {p} gens {[PN[k] for k in gens]} term {tn}')
        res3[(p, tn)] = {}
        for k in gens:
            S = rowk.get(k, [])
            info = Counter()
            for a, b, h in S:
                ii = tri(a, b, h)
                info[(tuple(sp.srepr(ii[n][1]) if ii[n][1] is not None else None for n in ('ab', 'ah', 'bh')),
                      tuple(ii[n][0] for n in ('ab', 'ah', 'bh')), tuple((T(fr[x]), m2(fr[x])) for x in (a, b, h)))] += 1
            res3[(p, tn)][k] = (S, info)
            for kk, n in info.items():
                a, b, h = [x for x in S if (tuple(sp.srepr(tri(*x)[n_][1]) if tri(*x)[n_][1] is not None else None for n_ in ('ab', 'ah', 'bh')), tuple(tri(*x)[n_][0] for n_ in ('ab', 'ah', 'bh')), tuple((T(fr[y]), m2(fr[y])) for y in x)) == kk][0]
                ii = tri(a, b, h)
                print(f'     gen {PN[k]} x{n}: (T,m2)={kk[2]}  types {kk[1]}  ' + ' ; '.join(fmt_info(ii[nm]) for nm in ('ab', 'ah', 'bh')) + ' | eta ' + ','.join(mp.nstr(eta_of(ii[nm]), 10) if eta_of(ii[nm]) is not None else '-' for nm in ('ab', 'ah', 'bh')))
# progression analysis: for each (pair, term, relative pair) with TT on all three gens, one value per gen? compute ratios
print('\n  per (pair, term, side pair): eta over the three generations (if one value each), e^eta, e^(2 eta), cosh, ratios; geometric progression test: r2/r1 vs r3/r2')
def val(info): return mp.acosh(mp.mpf(sp.N(abs(info[1]), 30))) if info[0] == 'TT' else None
rows3 = []
for (p, tn), d in res3.items():
    for nm in ('ab', 'ah', 'bh'):
        trio = []
        for k in sorted(d):
            S, info = d[k]
            vals = {tuple(tri(*x)[nm][:1]) + (str(tri(*x)[nm][1]),) for x in S}
            if len(vals) != 1: trio = None; break
            x = S[0]; ii = tri(*x)[nm]
            trio.append(ii)
        if trio is None or len(trio) != 3: print(f'   {p} {tn} {nm}: not one value per generation (colour/weak states differ) or missing'); continue
        if not all(t[0] == 'TT' for t in trio): print(f'   {p} {tn} {nm}: types {[t[0] for t in trio]}: no rapidity for a non-time-like pair; coshes/sinhs {[str(t[1]) for t in trio]}'); continue
        et = [val(t) for t in trio]
        ee = [mp.e ** x for x in et]; e2 = [mp.e ** (2 * x) for x in et]; ch = [mp.mpf(sp.N(abs(t[1]), 30)) for t in trio]
        def rr(v): return (mp.nstr(v[1] / v[0], 6), mp.nstr(v[2] / v[1], 6))
        print(f'   {p} {tn} {nm}: eta {[mp.nstr(x, 8) for x in et]} e^eta {[mp.nstr(x, 6) for x in ee]} ratios {rr(ee)} | e^2eta ratios {rr(e2)} | cosh ratios {rr(ch)} | spread e^eta max/min {mp.nstr(max(ee)/min(ee), 6)}')
        rows3.append((p, tn, nm, ee, e2, ch))
print('  widest spread (max/min) among all e^eta, e^2eta, cosh triples above:', max((max(x)/min(x) for r in rows3 for x in r[3:]), default=None))
print('  measured ratios from files (a guide, shown after the computation, not compared):', meas, ' spreads 3477 / 890.6 / 79909')
# up term: ordered (i,j) with joining root = - neutral root on {i,j}; pair holding X means {i,j} holds X: sets
print('\n  up term (joining root = minus the neutral root on {i,j}); frames of Q_i u^c_j, i != j; the pairs {i,j} holding X:')
upd = defaultdict(set)
for a, b, h in trip['up']:
    i, j = list(places(a))[0], list(places(b))[0]
    ii = tri(a, b, h); upd[(i, j)].add((tuple(ii[n][0] for n in ('ab', 'ah', 'bh')), tuple(str(ii[n][1]) for n in ('ab', 'ah', 'bh')), tuple((T(fr[x]), m2(fr[x])) for x in (a, b, h))))
for (i, j), S in sorted(upd.items()):
    for s_ in sorted(S, key=str): print(f'    Q{PN[i]} u^c{PN[j]}: types {s_[0]} |c| {s_[1]} (T,m2) {s_[2]}')
# ---------------------------------------------------------------- 4
hdr('4. many days: e^(n eta) with n = T, F (ladder base), place index; eta = own rapidity (tanh eta = |s|/((sqrt3/2)|T|)) of the frame, time-like matter roots, per kind and place (tick labels)')
def own_eta(r):
    t = T(fr[r]); th2 = s2(fr[r]) / (Fr(3, 4) * t * t) if t else None
    if th2 is None or th2 >= 1: return None
    return mp.atanh(mp.sqrt(mp.mpf(th2.numerator) / th2.denominator))
tab = defaultdict(set)
for r in R:
    if kind(r) in ('Q', 'u^c', 'e^c', 'd^c', 'L') and s2(fr[r]) == 5:
        et = own_eta(r)
        if et is None: continue
        t = T(fr[r]); Fb = min(fr[r])
        tab[(kind(r), tk[r].charge, pn(places(r)))].add((t, Fb, mp.nstr(et, 12), mp.nstr(mp.e ** (abs(t) * et), 8), mp.nstr(mp.e ** (Fb * et), 8)))
print('kind, charge, place: {(T, F, eta, e^(|T| eta), e^(F eta))}  (F = smallest day sum; T = 4F + 6)')
for k, v in sorted(tab.items(), key=str): print('  ', k, sorted(v))
print('\n   triples of part 3 (pair holding X, lepton/down): the relative rapidity eta_ab of left and right, and e^(n eta_ab) for n = |T_a|, |T_b|, |T_h|, F_a, F_b, place index of the generation (1..5)')
for p in sorted(hp):
    P = places(hp[p])
    if 4 not in P: continue
    for tn in ('lepton', 'down'):
        out = []
        for k in sorted(ALL - P):
            S = [(a, b, h) for a, b, h in trip[tn] if places(h) == P and list(places(a if len(places(a)) == 1 else b))[0] == k]
            vals = set()
            for a, b, h in S:
                ii = tri(a, b, h)['ab']
                if ii[0] != 'TT': vals.add(('non-TT', tp(fr[a]), tp(fr[b]))); continue
                et = eta_of(ii)
                vals.add((mp.nstr(et, 8), tuple(mp.nstr(mp.e ** (n * et), 5) for n in (abs(T(fr[a])), abs(T(fr[b])), abs(T(fr[h])), min(fr[a]), min(fr[b]), k + 1))))
            out.append((PN[k], sorted(vals, key=str)[:4], len(vals)))
        print(f'   pair {p} {tn}:')
        for o in out: print('       gen', o[0], 'distinct', o[2], ' (eta_ab, [e^(|Ta|eta), e^(|Tb|eta), e^(|Th|eta), e^(Fa eta), e^(Fb eta), e^(idx eta)]):', o[1])
# ---------------------------------------------------------------- 5
hdr('5. shedding as a boost: v_A = v_B + c n_j; rapidity between A and B; Doppler factor of the shed frame')
sheds = []
for A in R:
    for B in R:
        d = [x - y for x, y in zip(fr[A], fr[B])]; nz = [j for j in range(4) if d[j]]
        if len(nz) == 1 and m2(fr[A]) > m2(fr[B]) > 0: sheds.append((A, B, nz[0], d[nz[0]]))
print('sheddings between time-like frames (A heavier than B):', len(sheds), ' c values:', Counter(c for *_, c in sheds))
Dgrp = defaultdict(list)
for A, B, j, c in sheds:
    pj = T(fr[A]) - fr[A][j]
    # photon energy in A's rest frame omega_A = c p_j / m_A; in B's: c p_j / m_B (p_j equal: T-f_j unchanged)
    assert T(fr[B]) - fr[B][j] == pj
    DA = sp.radsimp(sp.sqrt(Q(m2(fr[A]))) / sp.sqrt(Q(m2(fr[B]))))     # Doppler factor omega_B / omega_A  = m_A / m_B
    chA = sp.radsimp(Q(abs(ip(fr[A], fr[B]))) / sp.sqrt(Q(m2(fr[A]) * m2(fr[B]))))
    eexp_ = sp.radsimp(chA + sp.sqrt(chA ** 2 - 1))
    assert sp.simplify(eexp_ - DA) == 0
    Dgrp[(T(fr[A]), T(fr[B]), m2(fr[A]), m2(fr[B]), s2(fr[A]), s2(fr[B]))].append((DA, chA, c, j))
print('(T_A -> T_B, m2_A -> m2_B, |s|^2 A,B): n | e^eta_AB = m_A/m_B (exact) | cosh eta_AB | eta_AB | c, j counts')
for k, v in sorted(Dgrp.items(), reverse=True):
    D, ch = v[0][0], v[0][1]; allsame = len({sp.srepr(x[0]) for x in v}) == 1
    print(f'   {k[0]:3d}->{k[1]:3d}  m2 {k[2]}->{k[3]}  |s|^2 {k[4]},{k[5]}: n={len(v)} same D:{allsame}  D = m_A/m_B = {D}  D^2 = {Q(Fr(k[2], k[3]))}  cosh = {ch}  eta = {lg(D)}  c={dict(Counter(x[2] for x in v))}')
chain = [(k, v[0][0]) for k, v in sorted(Dgrp.items(), reverse=True) if k[4] == 5 and k[5] == 5]
print('matter-to-matter steps (|s|^2 = 5 both): D^2 =', [str(Q(Fr(k[2], k[3]))) for k, _ in chain])
d2 = [Q(Fr(k[2], k[3])) for k, _ in chain]
print('   consecutive ratios of the D^2 (geometric progression needs these equal):', [str(d2[i + 1] / d2[i]) for i in range(len(d2) - 1)], ' product of all D^2 =', sp.prod(d2) if d2 else None)
print('   is D a function of the step alone (T_A -> T_B), over all sheddings?', all(len({sp.srepr(x[0]) for x in v}) == 1 for v in Dgrp.values()), ' but distinct |s|^2 per T pair:', Counter((k[0], k[1]) for k in Dgrp))
print('   (the photon-carrying part: cosh eta_AB = (m_A^2 + m_B^2)/(2 m_A m_B), e^eta_AB = m_A/m_B, shown by sympy on every shedding)')
# ---------------------------------------------------------------- additions (same run)
hdr('3b. spreads over all time-like/time-like relative rapidities of the down and up terms with the joining pair holding X (colour/weak states not merged)')
for tn in ('down', 'up'):
    vals = []
    for a, b, h in trip[tn]:
        P = places(h if kind(h) == 'L' else neg(h))
        if 4 not in P: continue
        ii = tri(a, b, h)
        for nm in ('ab', 'ah', 'bh'):
            if ii[nm][0] == 'TT': vals.append(mp.acosh(mp.mpf(sp.N(abs(ii[nm][1]), 30))))
    ee = [mp.e ** x for x in vals]
    print(' ', tn, 'n TT rapidities:', len(vals), ' eta range', mp.nstr(min(vals), 8), mp.nstr(max(vals), 8), ' e^eta max/min', mp.nstr(max(ee) / min(ee), 8), ' e^(2eta) max/min', mp.nstr(max(ee) ** 2 / min(ee) ** 2, 8), ' (nonzero eta only: min eta', mp.nstr(min(v for v in vals if v > 1e-12), 8), ')')
print('  all leptons (all 10 pairs, 30 triples): eta range over TT sides:',
      mp.nstr(min(mp.acosh(mp.mpf(sp.N(abs(tri(a, b, h)[n][1]), 30))) for a, b, h in trip['lepton'] for n in ('ab', 'ah', 'bh') if tri(a, b, h)[n][0] == 'TT'), 8))
hdr('4b. |T| * eta of own rapidity is nearly constant: |T| atanh(sqrt(20/(3 T^2))) -> 2 sqrt(5/3) as |T| grows')
for t in (6, 10, 14, 18, 22, 26, 100):
    th = mp.sqrt(mp.mpf(20) / (3 * t * t)); print('   |T|=', t, ' |T| eta =', mp.nstr(t * mp.atanh(th), 10), ' e^(|T| eta) =', mp.nstr(mp.e ** (t * mp.atanh(th)), 8))
print('   limit 2 sqrt(5/3) =', mp.nstr(2 * mp.sqrt(mp.mpf(5) / 3), 10), ' e^limit =', mp.nstr(mp.e ** (2 * mp.sqrt(mp.mpf(5) / 3)), 8))
hdr('5b. the fourth step down the ladder, T = 6 -> 2: B is space-like (m^2 = -2): e^eta = m_A/m_B = sqrt(22/(-2)) = i sqrt(11): no real rapidity; the three real steps:')
for (ta, tb) in ((18, 14), (14, 10), (10, 6), (6, 2)):
    ma = Fr(3, 4) * ta * ta - 5; mb = Fr(3, 4) * tb * tb - 5
    print(f'   T {ta}->{tb}: m_A^2 = {ma}, m_B^2 = {mb}, D^2 = m_A^2/m_B^2 = {ma / mb}')
print('   D^2 ratios 119/71, 71/35, 35/11: telescoping product (119/11); successive ratios 5041/4165 = (71^2)/(5 7^2 17) and 1225/781 differ: not geometric.')
# ---------------------------------------------------------------- 7 (added later at the coordinator's request)
hdr('7. space-like frames as lengths: tanh eta_s = (sqrt3/2)|T|/|s|  (eta_s = rapidity of the observer for whom the frame is purely spatial)')
sl = [r for r in R if m2(fr[r]) < 0]
print('space-like roots:', len(sl), ' by (T, |s|^2): ', sorted(Counter((T(fr[r]), s2(fr[r])) for r in sl).items()))
g = Counter()
for r in sl:
    t, s = T(fr[r]), s2(fr[r])
    th2 = Fr(3, 4) * t * t / s; tt = sp.sqrt(Q(th2)); d = sp.radsimp((1 + tt) / (1 - tt))
    g[(abs(t), s, th2, sp.nsimplify(d))] += 1
for (t, s, th2, d), n in sorted(g.items()):
    print(f'   |T|={t} |s|^2={s} tanh^2 eta_s={th2} n={n}  e^(2 eta_s)={sp.simplify(d)}  = {sp.N(d,12)}  eta_s={mp.nstr(mp.log(mp.mpf(sp.N(d,30)))/2,12)}')
print('   check (sqrt5+sqrt3)/(sqrt5-sqrt3) - (4+sqrt15) =', sp.simplify(sp.radsimp((sp.sqrt(5) + sp.sqrt(3)) / (sp.sqrt(5) - sp.sqrt(3))) - (4 + sp.sqrt(15))))
print('   null roots (T=0,s=0):', sum(1 for r in R if m2(fr[r]) == 0), ' purely spatial space-like (T=0, eta_s=0):', sum(1 for r in sl if T(fr[r]) == 0))
hh = [r for r in ten if m2(fr[r]) < 0]; print('   space-like joining root of the slot (pair', [pn(places(r)) for r in hh], ') T, |s|^2, m2:', [(T(fr[r]), s2(fr[r]), m2(fr[r])) for r in hh], ' eta_s = 0: T = 0')
print('(b) tanh(eta) tanh(eta_s) = [|s|/((sqrt3/2)|T|)] [(sqrt3/2)|T|/|s|] = 1 for every frame with T,s != 0; T=2 step: tanh^2 eta =', Fr(5, 3), ' 1/tanh^2 eta_s =', 1 / Fr(3, 5), ': equal. Identity, holds for every space-like root with T != 0; and the Doppler e^(2 eta) of the shifted (time-like) form is (1+t)/(1-t) with t>1 negative: e^(2 eta) = -(4+sqrt15)?  check:',
      sp.radsimp((1 + sp.sqrt(Q(Fr(5, 3)))) / (1 - sp.sqrt(Q(Fr(5, 3))))), '= -', sp.radsimp(-(1 + sp.sqrt(Q(Fr(5, 3)))) / (1 - sp.sqrt(Q(Fr(5, 3))))), '(i.e. u -> -u? the shift eta -> eta_s + i pi/2: e^(2 eta) = -e^(2 eta_s) with u = e^(2eta): u -> 1/u under coth)')
B = 4 + sp.sqrt(15); Bn = mp.mpf(sp.N(B, 30))
print('(c) base 4+sqrt15 =', mp.nstr(Bn, 12), ' n=1..4 sheddings above T=2 (T=6,10,14,18):', [mp.nstr(Bn ** n, 8) for n in (1, 2, 3, 4)], ' exact (4+sqrt15)^n:', [sp.expand(B ** n) for n in (1, 2, 3, 4)])
print('   ln(measured ratio)/ln(4+sqrt15):', {k: [mp.nstr(mp.log(mp.mpf(x)) / mp.log(Bn), 6) for x in v[1:]] for k, v in meas.items()}, ' (measured from files, shown after, a guide only)')
print('   own-time differences between the three generations a joining root leaves (tick labels, pair holding X); n = DT (own time difference) and DT/4 (shed steps); number = (4+sqrt15)^n relative to the lowest-T generation')
for tn in ('lepton', 'down', 'up'):
    for p in sorted(hp):
        P = places(hp[p])
        if 4 not in P: continue
        gens = sorted(ALL - P); d = defaultdict(set)
        for a, b, h in trip[tn]:
            if tn == 'up':
                continue
            if places(h) != P: continue
            k = list(places(a if len(places(a)) == 1 else b))[0]
            d[k].add((T(fr[a]), T(fr[b])))
        if tn == 'up': continue
        for side, idx in (('left a', 0), ('right b', 1)):
            sets = {k: sorted({x[idx] for x in d[k]}) for k in gens}
            Tmin = min(min(v) for v in sets.values())
            # for single-valued generations: ratios
            if all(len(v) == 1 for v in sets.values()):
                Ts = [sets[k][0] for k in gens]; base = min(Ts)
                print(f'   {tn:6s} pair {p} {side}: T per gen {dict(zip([PN[k] for k in gens], Ts))}  DT from lowest {[t - base for t in Ts]}  (4+sqrt15)^(DT/4) {[mp.nstr(Bn ** (Fr(t - base, 4)), 6) for t in Ts]}  ^DT {[mp.nstr(Bn ** (t - base), 6) for t in Ts]}')
            else:
                print(f'   {tn:6s} pair {p} {side}: T sets per gen (colour/weak states) {({PN[k]: v for k, v in sets.items()})}  max DT = {max(max(v) for v in sets.values()) - Tmin}')
# up: ordered pairs (i,j) with i,j != X and the pair holding X? use left Q_i (single place) and right u^c_j (single place): own times per (i,j)
tu = defaultdict(set)
for a, b, h in trip['up']:
    tu[(PN[list(places(a))[0]], PN[list(places(b))[0]])].add((T(fr[a]), T(fr[b])))
print('   up term: (i of Q, j of u^c): sets of (T_a, T_b) over colours:', {k: sorted(v) for k, v in sorted(tu.items())})
print('(d) what is constant on the 32 space-like matter roots (T = +-2, |s|^2 = 5):')
s32 = [r for r in R if m2(fr[r]) == -2]
print('   count', len(s32), ' m2 =', {m2(fr[r]) for r in s32}, ' |s|^2 =', {s2(fr[r]) for r in s32}, ' |T| =', {abs(T(fr[r])) for r in s32}, ' T =', Counter(T(fr[r]) for r in s32))
w = (1, 1, 1, 1)
print('   <v,w> = sum f - T*4 = -3T:', Counter(ip(fr[r], w) for r in s32), ' (follows from T)')
print('   <v,n_j> = f_j - T by link j (sorted multiset per link):', [sorted(Counter(fr[r][j] - T(fr[r]) for r in s32).items()) for j in range(4)])
print('   days f_i (sorted) per root, counted:', Counter(tuple(sorted(fr[r])) for r in s32))
print('   same under sign (T=+2 vs -2): v -> -v is the opposite root; all pair inner products <v,v\'> distribution:', sorted(Counter(ip(fr[r], fr[q]) for r in s32 for q in s32).items()))
print('   kinds (tick labels):', Counter(tk[r].kind for r in s32), ' old kinds:', Counter(old[r].kind for r in s32))
print('   not constant: days f_i themselves, the link products, kind/charge; constant: m^2=-2, |s|^2=5, |T|=2, <v,w>=-+6, the ladder {F..F+3} with F=-2 or 0 (T=4F+6=-2 -> F=-2; T=2 -> F=-1)')
