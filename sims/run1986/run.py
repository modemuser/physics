"""Run 1986: is 'that a sector is kept' the same question as 'why one hand'? J = (lifted C4)^2 as a complex structure on matter.
Exact (integers, Fractions, sympy; signed permutations of the 240 root vectors, eigenvectors in Gaussian rationals). The preamble pre.py is run 1982's lines 1-268 (run 1979's, 1968's, 1966's), copied.
Writes only into this folder."""
import sys, os
sys.dont_write_bytecode = True
HERE = os.path.dirname(os.path.abspath(__file__)); sys.path.insert(0, HERE)
from pre import *
import pre
from pre import a_, b_, v_
LOG = pre.LOG
T0 = time.time()
def I8t(k): return tuple(int(v) for v in I8[k - 1])
TH = tuple(int(x) for x in THETA)
n14, n23 = mirror('1', '4'), mirror('2', '3')
s_th, s8, s7 = tits(TH, eps), tits(I8t(8), eps), tits(I8t(7), eps)
C4L = s_th * s8 * s7
C4m = tick.turn_of_four()
assert all(C4L.img[r][1] == act(C4m, r) for r in ROOTS)
J = C4L.power(2)
C44 = C4L.power(4)
MAT = [r for r in ROOTS if C44.img[r][0] == -1]; MATS = set(MAT)
REST = [r for r in ROOTS if r not in MATS]
LW = IDL
for k in tick.STANDARD_ORDER:
    LW = tits(TH if k == 0 else I8t(k), eps) * LW
W6, W15 = LW.power(6), LW.power(15)
U2 = (1, 2, 2, 3, 2, 2, 1, 1); h2 = tits(U2, eps)
b7, b8 = act(gNi, I8t(7)), act(gNi, I8t(8)); LT = tits(b7, eps) * tits(b8, eps)
def okind(r):
    l = OL[r]
    return l.kind if l.generation is None else ('%s' % l.kind) + ('' if l.generation > 0 else '~')
def ogen(r): return OL[r].generation
def tkind(r): return TL[r].kind
def signs(L, S): return dict(Counter(L.img[r][0] for r in S))
def eigdims(L, S):
    """dimensions of the eigenspaces of a lift of order dividing 8 on the span of a set S of roots closed under it"""
    out = Counter()
    for orb, cs in L.orbits(S):
        n = len(orb); p = 1
        for c in cs: p *= c
        # eigenvalues: n-th roots of p
        for k in range(n):
            if p == 1: out[sp.nsimplify(sp.exp(2 * sp.pi * sp.I * sp.Rational(k, n)))] += 1
            else: out[sp.nsimplify(sp.exp(sp.pi * sp.I * sp.Rational(2 * k + 1, n)))] += 1
    return {str(k): v for k, v in sorted(out.items(), key=lambda kv: str(kv[0]))}
def closed(L, S): return all(L.img[r][1] in set(S) for r in S)

say('Run 1986. J = (lifted C4)^2, C4 = Tits lifts of s_theta s_8 s_7 (s_7 first), run 1982\'s convention. Exact.')
say('\n=== 1. J ===')
say('  matter (C4^4 = -1):', len(MAT), 'roots; equal to the 128 matter roots of the older labels (raw old_label):', MATS == set(labels.matter_roots()),
    '; via gN (run 1982\'s OLD):', MATS == set(r for r in ROOTS if OLD[r].generation is not None))
say('  J automorphism:', is_auto(J, eps), '; order', J.order(), '; order on roots', J.perm_order(), '; J^2 signs on matter', signs(J.power(2), MAT), ', on the 112', signs(J.power(2), REST))
say('  roots fixed by C4^2:', sum(1 for r in ROOTS if J.img[r][1] == r), '(matter:', sum(1 for r in MAT if J.img[r][1] == r), '); J signs on the fixed roots', signs(J, [r for r in ROOTS if J.img[r][1] == r]),
    '; J signs on matter', signs(J, MAT), ', on the moved roots of the 112', signs(J, [r for r in REST if J.img[r][1] != r]))
say('  eigenspaces of J: matter', eigdims(J, MAT), '; the 112', eigdims(J, REST))
Cm2 = C4m @ C4m
cart = sp.Matrix(Cm2.tolist())
say('  on the Cartan part (8): C4^2 eigenvalues', {str(k): v for k, v in cart.eigenvals().items()}, '; C4:', {str(k): v for k, v in sp.Matrix(C4m.tolist()).eigenvals().items()})
say('  OLDER labels (raw): J moves (kind, generation) -> (kind, generation): kinds kept:', all(OL[r].kind == OL[J.img[r][1]].kind for r in ROOTS),
    '; generation map on matter:', dict(Counter((ogen(r), ogen(J.img[r][1])) for r in MAT)))
say('     C4 generation map:', dict(Counter((ogen(r), ogen(C4L.img[r][1])) for r in MAT)))
byk = defaultdict(list)
for r in MAT: byk[okind(r)].append(r)
say('     by kind (older labels; ~ = the conjugate kind, generation < 0): eigenspaces of J:')
for k in sorted(byk): say(f'       {k:10s} {len(byk[k])} roots, closed {closed(J, byk[k])}: J {eigdims(J, byk[k])}')
bykr = defaultdict(list)
for r in REST: bykr[OL[r].kind].append(r)
for k in sorted(bykr): say(f'       {k:22s} {len(bykr[k])} roots, closed {closed(J, bykr[k])}: J {eigdims(J, bykr[k]) if closed(J, bykr[k]) else ""}')
say('  TICK labels: J moves kind -> kind (counts over all 240):')
tk = Counter((tkind(r), tkind(J.img[r][1])) for r in ROOTS)
for k, v in sorted(tk.items()): say(f'       {k[0]:14s} -> {k[1]:14s} {v}')
say('     matter roots by tick kind:', dict(Counter(tkind(r) for r in MAT)), '; the 112:', dict(Counter(tkind(r) for r in REST)))
# smallest J-closed unions of tick kinds
tkinds = sorted(set(tkind(r) for r in ROOTS))
par = {k: k for k in tkinds}
def find(k):
    while par[k] != k: k = par[k]
    return k
for (k1, k2) in tk: par[find(k1)] = find(k2)
blocks = defaultdict(list)
for k in tkinds: blocks[find(k)].append(k)
say('     J-closed unions of tick kinds:')
for bl in blocks.values():
    S = [r for r in ROOTS if tkind(r) in bl]
    say(f'       {bl}: {len(S)} roots ({sum(1 for r in S if r in MATS)} matter); J {eigdims(J, S)}')
say('  commutation (as lifts / on roots) of J with:')
NAMED = {'lifted tick': LW, 'W^6': W6, 'W^15 (half day, lifted tick^15)': W15, 'h2 (Tits lift of the half day)': h2, 'n14': n14, 'n23': n23, 'R = n14 n23': n14 * n23, 'turn of three': LT, 'C4': C4L}
for nmL, L in NAMED.items():
    c = L * J * L.inv()
    how = 'J' if c == J else 'J^-1' if c == J.inv() else 'J on roots, signs differ on %d roots (matter %d)' % (sum(1 for r in ROOTS if c.img[r][0] != J.img[r][0]), sum(1 for r in MAT if c.img[r][0] != J.img[r][0])) if all(c.img[r][1] == J.img[r][1] for r in ROOTS) else 'a different element'
    say(f'     {nmL:34s} {L * J == J * L} / {all((L * J).img[r][1] == (J * L).img[r][1] for r in ROOTS)};  g J g^-1 = {how}')
# sign elements
tor = []
for lam in itertools.product((0, 1), repeat=8):
    tor.append((lam, Lift({r: ((-1) ** sum(l * x for l, x in zip(lam, r)), r) for r in ROOTS})))
ncom = sum(1 for lam, t in tor if t * J == J * t)
ninv = [lam for lam, t in tor if t * J * t == J.inv()]
kinds_conj = Counter()
for lam, t in tor:
    c = t * J * t
    rm = tuple(sorted(Counter(c.img[r][0] * J.img[r][0] for r in MAT).items())); kinds_conj[rm] += 1
say(f'  sign elements (256): commute with J: {ncom}; carry J to J^-1 (= -J on matter, J on the 112): {len(ninv)}; (t J t^-1)/J on matter, counts of sign patterns: {dict(kinds_conj)}')
MIRR = {''.join(p): mirror(*p) for p in PAIRS}
for nmm, Lm in MIRR.items():
    t = Lm * Lm; c = t * J * t
    say(f'     ({nmm})^2: t J t^-1 = {"J" if c == J else "J^-1" if c == J.inv() else "other: ratio on matter " + str(signs(c * J.inv(), MAT))}')
# the 2^3 choices of the lift
say('  the 2^3 choices of lifting the three reflections (each Tits lift or its inverse):')
Js = {}
for e in itertools.product((1, -1), repeat=3):
    A = (s_th if e[0] == 1 else s_th.inv()) * (s8 if e[1] == 1 else s8.inv()) * (s7 if e[2] == 1 else s7.inv())
    Jp = A.power(2); Js[e] = Jp
    ratio = Jp * J.inv()
    assert all(ratio.img[r][1] == r for r in ROOTS)
    conj = [lam for lam, t in tor if t * J * t == Jp]
    say(f'     signs (theta, 8, 7) = {e}: order of C4\' {A.order()}; J\' = J: {Jp == J}; J\' = J^-1: {Jp == J.inv()}; J\'/J signs on matter {signs(ratio, MAT)}, on the 112 {signs(ratio, REST)}; J\'^2 on matter {signs(Jp.power(2), MAT)}; conjugate to J by a sign element: {len(conj) > 0}; conjugate to J^-1: {any(t * J.inv() * t == Jp for lam, t in tor)}')
say('  distinct J\' among the eight:', len(set(tuple(sorted((r, x) for r, x in Jp.img.items())) for Jp in Js.values())))
# other order of the three reflections (other Coxeter words of the same A3)
for nmw, A in (('s_7 s_8 s_theta (theta first)', s7 * s8 * s_th), ('s_8 s_theta s_7', s8 * s_th * s7), ('s_theta s_7 s_8', s_th * s7 * s8)):
    Jp = A.power(2)
    same = all(Jp.img[r][1] == J.img[r][1] for r in ROOTS)
    say(f'     other word {nmw}: its square moves roots as C4^2: {same}; equals J: {Jp == J}; J^-1: {Jp == J.inv()}; squares to -1 on matter: {signs(Jp.power(2), MAT)}')
say(f'  [{time.time() - T0:.0f} s]')

say('\n=== 2a. J on the states of the tables (tick labels, one colour) ===')
LISTS = {'QU': QU, 'UC': UC, 'QD': QD, 'DC': DC, 'EC': EC, 'LM': LM}
for nmL, S in LISTS.items():
    say(f'  {nmL}: in matter {[r in MATS for r in S]}')
    say('      ' + '; '.join(f'{nm(r)} -> {"+" if J.img[r][0] == 1 else "-"}{nm(J.img[r][1])}[{TL[J.img[r][1]].charge}]' for r in S))
say('  joining roots L0[p] (neutral doublet roots):')
for p in PAIRS:
    r = L0[p]; c, w = J.img[r]
    say(f'      L0[{"".join(p)}] in matter {r in MATS}: -> {"+" if c == 1 else "-"}{nm(w)}[{TL[w].charge}] {"(fixed)" if w == r else ""};  under C4: -> {nm(C4L.img[r][1])}')
say('  movers of the mirrors: b14 -> ', nm(J.img[MOV[("1", "4")]][1]), J.img[MOV[("1", "4")]][0], '; b23 ->', nm(J.img[MOV[("2", "3")]][1]), J.img[MOV[("2", "3")]][0], '; in matter:', MOV[('1', '4')] in MATS, MOV[('2', '3')] in MATS)

# ---------------------------------------------------------------- extra (not in the predictions): the same half turn carried to the tick's frame by gN
say('\n=== 2b. Extra, thought of after the predictions were closed: Jt = (C4t)^2, C4t the lifted turn of four of the tick\'s frame (reflections in gN^-1 theta, gN^-1 alpha_8, gN^-1 alpha_7, as run 1966\'s turn of three) ===')
tht = act(gNi, TH)
C4t = tits(tht, eps) * tits(b8, eps) * tits(b7, eps); Jt = C4t.power(2)
MATt = [r for r in ROOTS if C4t.power(4).img[r][0] == -1]; MATtS = set(MATt)
say('  C4t order', C4t.order(), '; Jt^2 = -1 on', len(MATt), 'roots; these are the roots with a generation in OLD = old_label(gN .):', MATtS == set(r for r in ROOTS if OLD[r].generation is not None), '; tick kinds of them:', dict(Counter(tkind(r) for r in MATt)))
say('  Jt keeps the tick kind:', all(tkind(r) == tkind(Jt.img[r][1]) for r in ROOTS), '; kind moves:', dict(Counter((tkind(r), tkind(Jt.img[r][1])) for r in ROOTS if tkind(r) != tkind(Jt.img[r][1]))))
for nmL, S in LISTS.items():
    say(f'  {nmL}: Jt^2 = -1 on {[r in MATtS for r in S]}: ' + '; '.join(f'{nm(r)} -> {"+" if Jt.img[r][0] == 1 else "-"}{nm(Jt.img[r][1])}[{TL[Jt.img[r][1]].charge}]' for r in S))
say('  Jt on the joining roots:', '; '.join(f'L0[{"".join(p)}] -> {"+" if Jt.img[L0[p]][0] == 1 else "-"}{nm(Jt.img[L0[p]][1])}' for p in PAIRS))
for nmL, L in (('n14', n14), ('n23', n23), ('J', J), ('C4', C4L), ('lifted tick', LW), ('W^15', W15), ('h2', h2), ('turn of three', LT)):
    c = L * Jt * L.inv()
    say(f'     Jt with {nmL:14s}: commute {L * Jt == Jt * L}; g Jt g^-1 = {"Jt" if c == Jt else "Jt^-1" if c == Jt.inv() else "other"}')
say(f'  [{time.time() - T0:.0f} s]')

def same_on(A, B, S): return all(A.img[r] == B.img[r] for r in S)
def rel_on(A, B, S):
    """A against B, B^-1 on the set S (as signed maps)"""
    if same_on(A, B, S): return 'equal'
    if same_on(A, B.inv(), S): return 'the inverse'
    if all(A.img[r][1] == B.img[r][1] for r in S): return 'same roots, signs differ on %d of %d' % (sum(1 for r in S if A.img[r][0] != B.img[r][0]), len(S))
    if all(A.img[r][1] == B.inv().img[r][1] for r in S): return 'inverse on roots, signs differ on %d of %d' % (sum(1 for r in S if A.img[r][0] != B.inv().img[r][0]), len(S))
    return 'different'
R = n14 * n23
K3 = Jt * R
ALLST = [r for S in LISTS.values() for r in S]
def place_perm(L):
    out = {}
    for k in PN:
        w = L.img[CHI[k]][1]
        out[k] = places(w)[0] if TL[w].kind == 'e^c' else TL[w].kind
    return out
say('\n=== 2c. The mirrors against the half turn of the tick\'s frame: three lifted pairings of the places 1..4 ===')
for nmL, L in (('n14', n14), ('n23', n23), ('R = n14 n23', R), ('Jt', Jt), ('K3 = Jt R', K3), ('R Jt', R * Jt), ('raw J', J)):
    say(f'  {nmL:12s}: places {place_perm(L)}; order {L.order()}; square on the table states (by list): ' + ', '.join(f'{k}:{[L.power(2).img[r][0] if L.power(2).img[r][1] == r else 0 for r in S]}' for k, S in LISTS.items() if k in ('QU', 'UC', 'EC')))
say('  R on the split states equals n14 on places 1,4 and n23 on places 2,3:', all(R.img[r] == (n14.img[r] if set(places(r)) & {'1', '4'} else n23.img[r]) for r in QU + UC + QD + EC if 'X' not in places(r)))
say('  as lifts on all 240:  Jt n14 Jt^-1 against n23:', rel_on(Jt * n14 * Jt.inv(), n23, ROOTS), ';  Jt n23 Jt^-1 against n14:', rel_on(Jt * n23 * Jt.inv(), n14, ROOTS), ';  Jt R Jt^-1 against R:', rel_on(Jt * R * Jt.inv(), R, ROOTS),
    ';  R Jt R^-1 against Jt:', rel_on(R * Jt * R.inv(), Jt, ROOTS))
for k, S in LISTS.items():
    say(f'     on {k}: Jt n14 Jt^-1 vs n23: {rel_on(Jt * n14 * Jt.inv(), n23, S)}; Jt n23 Jt^-1 vs n14: {rel_on(Jt * n23 * Jt.inv(), n14, S)}; Jt R Jt^-1 vs R: {rel_on(Jt * R * Jt.inv(), R, S)}; R Jt R^-1 vs Jt: {rel_on(R * Jt * R.inv(), Jt, S)}; K3^2 signs {signs(K3.power(2), S)}')
# the group generated by R and Jt (signed permutations)
def gen_group(gens, cap=5000):
    seen = {}; fr = [IDL]
    key = lambda L: tuple((L.img[r][0], L.img[r][1]) for r in ROOTS)
    seen[key(IDL)] = IDL
    while fr:
        nf = []
        for x in fr:
            for g in gens:
                y = g * x; ky = key(y)
                if ky not in seen:
                    seen[ky] = y; nf.append(y)
                    if len(seen) > cap: return None
        fr = nf
    return list(seen.values())
G = gen_group([R, Jt])
say('  group generated by R and Jt on the 240 root vectors: order', len(G) if G else '> 5000', '; on the roots only:', len(set(tuple(x.img[r][1] for r in ROOTS) for x in G)) if G else '?')
if G:
    QS = [r for r in QU if 'X' not in places(r)]
    restr = set(tuple((x.img[r][0], x.img[r][1]) for r in QS) for x in G)
    say('     restricted to the four states Q1..Q4 (one colour, charge 2/3):', len(restr), 'signed permutations; element orders there:', dict(Counter((lambda x: next(n for n in range(1, 20) if all(x.power(n).img[r] == (1, r) for r in QS)))(x) for x in {tuple((x.img[r][0], x.img[r][1]) for r in QS): x for x in G}.values())))
    say('     R Jt = -Jt R on Q1..Q4:', all((R * Jt).img[r] == (-(Jt * R).img[r][0], (Jt * R).img[r][1]) for r in QS), '; on u^c 1..4:', all((R * Jt).img[r] == (-(Jt * R).img[r][0], (Jt * R).img[r][1]) for r in UC if 'X' not in places(r)),
        '; on e^c 1..4:', all((R * Jt).img[r] == (-(Jt * R).img[r][0], (Jt * R).img[r][1]) for r in EC if 'X' not in places(r)))
    for nmS, S in (('matter of the tick frame (128)', MATt), ('the other 112', [r for r in ROOTS if r not in MATtS])):
        say(f'     on {nmS}: R^2 {signs(R.power(2), S)}, Jt^2 {signs(Jt.power(2), S)}, K3^2 {signs(K3.power(2), S)}, (R Jt)/(Jt R) {signs((R * Jt) * (Jt * R).inv(), S)}')
# sectors: the mirrors' kept set as a sector of R
two = [(n14, 4), (n23, 4)]
def lab(l): return tuple(lname(t) for t in l)
say('  sectors on QU: (n14, n23) labels and R labels of the same vectors:')
for nmS in ('QU', 'UC', 'QD', 'DC', 'EC', 'LM'):
    S = LISTS[nmS]; sb = sector_basis(two, S); row = Counter()
    for l, v in sb:
        w = R.apply(v); lam = None
        for cnd in (sp.Integer(1), sp.Integer(-1), sp.I, -sp.I):
            if all(sp.expand(w.get(x, 0) - cnd * v.get(x, 0)) == 0 for x in set(w) | set(v)): lam = lname(cnd)
        row[(lab(l), lam)] += 1
    say(f'     {nmS}: ((n14, n23) sector, R eigenvalue): count  {dict(row)}')
    sj = sector_basis([(Jt, 4)], S); say(f'          Jt sectors: {dict(Counter(lab(l)[0] for l, v in sj))}; e.g. {[(lab(l)[0], "+".join(sorted(nm(x) for x in v))) for l, v in sj][:5]}')
say(f'  [{time.time() - T0:.0f} s]')

say('\n=== 2d. The tables keeping one sector of one complex structure (kept: eigenvalue s or 1 for the left states, -s or 1 for the right ones; tick labels, one colour) ===')
def keep1(L, S, vals):
    return [(l, v) for l, v in sector_basis([(L, 4)], S) if lab(l)[0] in vals]
def specs(Mx): return spec(cl(Mx))
FIELDS = {'F1: a on {1,4}, b on {2,3} (run 1979\'s)': (('1', '4'), ('2', '3')), 'F2: a on {1,3}, b on {2,4} (the pairs Jt fixes)': (('1', '3'), ('2', '4')), 'F3: a on {1,2}, b on {3,4}': (('1', '2'), ('3', '4'))}
STRUCT = {'R': R, 'Jt': Jt, 'K3': K3}
numv = {a_: sp.Integer(2), b_: sp.Integer(3), v_: sp.Integer(5)}
for fn, (P1, P2) in FIELDS.items():
    for JX in (('1', 'X'), ('2', 'X')):
        phi = {P1: a_, P2: b_, JX: v_}
        U_, D_, E_ = subsK(UALL, phi), subsK(DALL, phi), subsK(EALL, phi)
        say(f'  {fn}; v on {"".join(JX)}:')
        say(f'     nothing kept: up rank {crank(U_.subs(numv))}, mass^2 {spec(U_)}')
        # the mirrors' own kept set (as on file), only meaningful for F1
        for sn, Lx in STRUCT.items():
            for tag, lv, rv in (('opposite', ('i', '1'), ('-i', '1')), ('equal', ('i', '1'), ('i', '1'))):
                try:
                    Mu = proj(U_, QU, UC, keep1(Lx, QU, lv), keep1(Lx, UC, rv)); Md = proj(D_, QD, DC, keep1(Lx, QD, lv), keep1(Lx, DC, rv)); Me = proj(E_, EC, LM, keep1(Lx, EC, lv), keep1(Lx, LM, rv))
                except AssertionError as ex:
                    say(f'     {sn}: sector basis failed (set not closed)'); continue
                ru, rd, re_ = crank(Mu.subs(numv)), crank(Md.subs(numv)), crank(Me.subs(numv))
                line = f'     keep {sn} {tag:8s}: shapes {Mu.shape}, {Md.shape}, {Me.shape}; ranks (up, down, lepton) {(ru, rd, re_)}'
                if tag == 'opposite' or ru == 3: line += f'; up mass^2 {specs(Mu)}; down {specs(Md)}; lepton = down: {specs(Md) == specs(Me)}'
                say(line)
        say(f'  [{time.time() - T0:.0f} s]')
# the on-file kept set for comparison (mirrors, (i,i) against (-i,-i))
def kset2(s1, s2): return {(s1, '1'), ('1', s2), ('1', '1')}
secs = {k: sector_basis(two, st) for k, st in LISTS.items()}
phi = {('1', '4'): a_, ('2', '3'): b_, ('1', 'X'): v_}
Mu = proj(subsK(UALL, phi), QU, UC, keep(secs['QU'], kset2('i', 'i')), keep(secs['UC'], kset2('-i', '-i')))
Md = proj(subsK(DALL, phi), QD, DC, keep(secs['QD'], kset2('i', 'i')), keep(secs['DC'], kset2('-i', '-i')))
say(f'  on file (run 1979/1982: mirrors, Q (i,i), u^c (-i,-i), F1, v on 1X): up {specs(Mu)}; down {specs(Md)}')
# selection rule in the sector bases
say('\n=== 3. The selection rule ===')
say('  J, Jt, R, K3 are automorphisms of the bracket on all 240 x 56 pairs (so the trilinear form K([x, y], z) is invariant on ALL triples):', is_auto(J, eps), is_auto(Jt, eps), is_auto(R, eps), is_auto(K3, eps))
for sn, Lx in (('Jt', Jt), ('R', R), ('K3', K3)):
    fx = [(''.join(p), Lx.img[LB0[p]][0]) for p in PAIRS if Lx.img[LB0[p]][1] == LB0[p]]
    mv = [(''.join(p), ('+' if Lx.img[LB0[p]][0] == 1 else '-') + ''.join(places(Lx.img[LB0[p]][1]))) for p in PAIRS if Lx.img[LB0[p]][1] != LB0[p]]
    say(f'  {sn}: joining roots fixed (pair, sign): {fx}; moved: {mv}')
    sQ, sU = sector_basis([(Lx, 4)], QU), sector_basis([(Lx, 4)], UC)
    for p in PAIRS:
        # eigen-combinations of the joining field: the root itself if fixed, else h +- image
        r = LB0[p]; c, w = Lx.img[r]
        if w == r: cands = [({p: sp.Integer(1)}, sp.Integer(c))]
        else:
            q = tuple(sorted(places(w), key=IDX.get)); c2 = Lx.img[w][0]; assert Lx.img[w][1] == r
            if PAIRS.index(q) < PAIRS.index(p): continue
            etas = (sp.Integer(1), sp.Integer(-1)) if c * c2 == 1 else (sp.I, -sp.I)       # L(E_r + x E_w) = eta (E_r + x E_w): eta^2 = c c2, x = c / eta
            cands = [({p: sp.Integer(1), q: c / eta}, eta) for eta in etas]
        for ph, eta in cands:
            Mx = proj(subsK(UALL, ph), QU, UC, sQ, sU); cp = Counter()
            for i, (lq, _) in enumerate(sQ):
                for j, (lu, _) in enumerate(sU):
                    if sp.simplify(Mx[i, j]) != 0: cp[str(sp.nsimplify(sp.expand(lq[0] * lu[0] * eta)))] += 1
            say(f'      field {dict(("".join(k), str(x)) for k, x in ph.items())} (eigenvalue eta = {eta}): products lambda mu eta over the coupled (Q, u^c) sector pairs: {dict(cp)}')
ntr = Counter()
for a in MAT:
    for b in MAT:
        if inner(a, b) == -1:
            h = neg(add(a, b)); c, w = J.img[h]
            ntr[('h in the 112' if h not in MATS else 'h in matter', 'fixed, sign %+d' % c if w == h else 'moved')] += 1
say('  raw J, older labels: ordered triples a + b + h = 0 with a, b among the 128:', dict(ntr))
say(f'  [{time.time() - T0:.0f} s]')

say('\n=== 4. The hand ===')
C4i = C4L.inv(); C4ti = C4t.inv()
say('  (C4^-1)^2 = J^-1:', C4i.power(2) == J.inv(), '; J^-1 = -J on matter:', all(J.inv().img[r] == (-J.img[r][0], J.img[r][1]) for r in MAT), ', = J on the 112:', same_on(J.inv(), J, REST),
    '; same for Jt:', C4ti.power(2) == Jt.inv(), all(Jt.inv().img[r] == (-Jt.img[r][0], Jt.img[r][1]) for r in MATt), same_on(Jt.inv(), Jt, [r for r in ROOTS if r not in MATtS]))
C4mi = np.rint(np.linalg.inv(C4m)).astype(np.int64)
def fr_(r, M=C4m):
    out, x = [], r
    for _ in range(4): out.append(inner(x, BVEC)); x = act(M, x)
    return tuple(out)
assert all(fr_(r) == tuple(FR.frame(r)) for r in ROOTS)
say('  frames with the turn reversed: f\'(a) = (f0, f3, f2, f1) for all 240 roots:', all(fr_(r, C4mi) == (fr_(r)[0], fr_(r)[3], fr_(r)[2], fr_(r)[1]) for r in ROOTS))
def xyz(f): return (f[0] + f[1] - f[2] - f[3], f[0] - f[1] + f[2] - f[3], f[0] - f[1] - f[2] + f[3])
def mat_of(perm):
    """matrix of a permutation of the links (new f_i = f_perm[i]) on (T; X, Y, Z)"""
    B = sp.Matrix([[1, 1, 1, 1], [1, 1, -1, -1], [1, -1, 1, -1], [1, -1, -1, 1]])
    P = sp.zeros(4, 4)
    for i in range(4): P[i, perm[i]] = 1
    return B * P * B.inv()
for nmP, perm in (('turn of four C4: f -> (f1, f2, f3, f0)', (1, 2, 3, 0)), ('half turn C4^2: (f2, f3, f0, f1)', (2, 3, 0, 1)), ('reversal of the order: (f0, f3, f2, f1)', (0, 3, 2, 1)), ('pairing (01)(23): (f1, f0, f3, f2)', (1, 0, 3, 2)), ('pairing (03)(12): (f3, f2, f1, f0)', (3, 2, 1, 0))):
    M = mat_of(perm); S3 = M[1:, 1:]
    say(f'     {nmP}: on (X, Y, Z) = (f0+f1-f2-f3, f0-f1+f2-f3, f0-f1-f2+f3): {S3.tolist()}, determinant {S3.det()}, own time kept {M[0, 0] == 1}')
ex = MAT[0]; say('     example matter root: frame', fr_(ex), 'reversed turn', fr_(ex, C4mi), '; (X,Y,Z)', xyz(fr_(ex)), '->', xyz(fr_(ex, C4mi)))
TH_ = Lift({r: (1, neg(r)) for r in ROOTS})
say('  the opposite root as a linear map, E_a -> E_(-a): automorphism:', is_auto(TH_, eps), '; commutes with J:', TH_ * J == J * TH_, ', with Jt:', TH_ * Jt == Jt * TH_, ', with R:', TH_ * R == R * TH_, ', with C4:', TH_ * C4L == C4L * TH_)
say('     so E_a + x E_(Ja) in the sector lambda goes to E_(-a) + x E_(-Ja) in the SAME sector; complex conjugation (antilinear) takes the sector lambda to its conjugate.')
say('  content of J = +i, older labels, complex dimensions: kinds (generation > 0):', {k: eigdims(J, byk[k]).get('I') for k in sorted(byk) if not k.endswith('~')}, 'sum', sum(eigdims(J, byk[k]).get('I') for k in byk if not k.endswith('~')))
say('                                                     conjugate kinds (generation < 0):', {k: eigdims(J, byk[k]).get('I') for k in sorted(byk) if k.endswith('~')}, 'sum', sum(eigdims(J, byk[k]).get('I') for k in byk if k.endswith('~')))
bykt = defaultdict(list)
for r in MATt: bykt[tkind(r)].append(r)
say('  content of Jt = +i, tick labels (the 128 roots where Jt^2 = -1), complex dimensions by kind:', {k: eigdims(Jt, bykt[k]).get('I') for k in sorted(bykt)}, '; of Jt = -i:', {k: eigdims(Jt, bykt[k]).get('-I') for k in sorted(bykt)})
say('  which generations J = +i mixes (older labels, kind e^c): ', [(ogen(r), J.img[r][0], ogen(J.img[r][1])) for r in byk['e^c']], '; conjugate kind:', [(ogen(r), J.img[r][0], ogen(J.img[r][1])) for r in byk['-e^c~']] if '-e^c~' in byk else '')

say('\n=== 5. Spin: eigenvalues exp(i pi k/4) of the lifted turn of four ===')
def kdims(L, S):
    out = Counter()
    for orb, cs in L.orbits(S):
        n = len(orb); p = 1
        for c in cs: p *= c
        for j in range(n):
            k8 = (8 * j // n) if p == 1 else ((2 * j + 1) * 8 // (2 * n))
            assert (p == 1 and (8 * j) % n == 0) or (p == -1 and ((2 * j + 1) * 8) % (2 * n) == 0)
            out[k8 if k8 <= 4 else k8 - 8] += 1
    return dict(sorted(out.items()))
say('  raw C4 on the 128 matter roots: k: multiplicity', kdims(C4L, MAT), '; on the 112:', kdims(C4L, REST), '; orbit lengths on matter', dict(Counter(len(o) for o, c in C4L.orbits(MAT))))
say('     by kind (older labels):', {k: kdims(C4L, byk[k]) for k in sorted(byk)})
say('  C4t on its 128:', kdims(C4t, MATt), '; by tick kind:', {k: kdims(C4t, bykt[k]) for k in sorted(bykt)})
say('     on the table states: QU', kdims(C4t, QU), 'UC', kdims(C4t, UC), 'EC', kdims(C4t, EC), 'QD', kdims(C4t, QD), 'DC', kdims(C4t, DC), 'LM', kdims(C4t, LM))
say('  J = C4^2 has eigenvalue exp(i pi k/2): k = 1, -3 -> +i; k = -1, 3 -> -i.  Read as a quarter turn, m = k/2: +1/2 with -3/2 in J = +i, -1/2 with +3/2 in J = -i.')
say('  the turn of four on space is improper (determinant -1 above): a quarter turn about Y with a reflection; only its square is a rotation (the half turn about Y).')

say('\n=== 6. The three pairings ===')
PERMS = list(itertools.permutations(range(4)))
def link_perm(L, frm, S):
    out = [p for p in PERMS if all(frm(L.img[r][1]) == tuple(frm(r)[p[i]] for i in range(4)) for r in S)]
    return out
def frt(r):
    out, x = [], r
    for _ in range(4): out.append(inner(x, BVEC)); x = C4t.img[x][1]
    return tuple(out)
say('  frames f(C4t^i a) of the tick frame\'s own turn of four, on its 128: sorted steps', dict(Counter(tuple(sorted(frt(r))[i + 1] - sorted(frt(r))[i] for i in range(3)) for r in MATt)))
Ka = s7 * s_th; Kb = C4L * Ka * C4i
say('  OLDER labels (raw C4, the frame of physics.frame): generations and links (link permutation p means f(g a) = (f_p0, f_p1, f_p2, f_p3)):')
for nmL, L in (('C4', C4L), ('J = C4^2', J), ('Ka = lift of s_7 s_theta', Ka), ('Kb = C4 Ka C4^-1', Kb), ('J Ka', J * Ka)):
    say(f'     {nmL:26s} generations {dict(sorted(Counter((ogen(r), ogen(L.img[r][1])) for r in MAT if ogen(r) > 0).items()))}; link permutation on all 240: {link_perm(L, fr_, ROOTS)}; square on matter {signs(L.power(2), MAT)}; order {L.order()}')
say('     Ka J Ka^-1 against J:', rel_on(Ka * J * Ka.inv(), J, ROOTS), '; on matter:', rel_on(Ka * J * Ka.inv(), J, MAT), '; J Ka = -Ka J on matter:', all((J * Ka).img[r] == (-(Ka * J).img[r][0], (Ka * J).img[r][1]) for r in MAT),
    '; Kb against J Ka on matter:', rel_on(Kb, J * Ka, MAT), '; group generated by J, Ka: order', len(gen_group([J, Ka]) or []), ', restricted to matter:', len(set(tuple(x.img[r] for r in MAT) for x in gen_group([J, Ka]))))
say('  the tick frame\'s own turn C4t fixes the day vector (f(C4t^i a) is the same for i = 0..3, above), so it makes no frame of its own; the frame is physics.frame\'s (raw C4).')
say('  TICK places (tick labels) and the frame f(C4^i a) of physics.frame:')
for nmL, L in (('n14', n14), ('n23', n23), ('R = n14 n23', R), ('Jt', Jt), ('K3 = Jt R', K3)):
    dT = Counter(sum(fr_(L.img[r][1])) - sum(fr_(r)) for r in ROOTS)
    say(f'     {nmL:12s} places {place_perm(L)}; link permutations p with f(g a) = f(a) o p on all roots: {link_perm(L, fr_, ROOTS)}; change of own time T over the 240 roots: {dict(sorted(dT.items()))}')
say('     Jt against the Tits product n13 n24 on all roots:', rel_on(Jt, mirror('1', '3') * mirror('2', '4'), ROOTS), '; K3 against n12 n34:', rel_on(K3, mirror('1', '2') * mirror('3', '4'), ROOTS))
say('     frames of the ten movers p>q (the shift a mirror makes: v(s_b a) = v(a) - <a, b> v(b)); raw frame, (T; X, Y, Z), and the tick frame\'s own:')
for p in PAIRS:
    b = MOV[p]; f = fr_(b); ft = frt(b)
    say(f'        {"".join(p)}: raw f = {f}, T = {sum(f)}, (X, Y, Z) = {xyz(f)};   own f = {ft}, T = {sum(ft)}, (X, Y, Z) = {xyz(ft)}')
say('  products: n14 n23 J (raw J): order', (R * J).order(), '; square signs on matter(raw)', signs((R * J).power(2), MAT) if all((R * J).power(2).img[r][1] == r for r in MAT) else 'moves roots', '; fixes', sum(1 for r in ROOTS if (R * J).img[r][1] == r), 'roots; places', place_perm(R * J))
say('            n14 n23 Jt = R Jt: order', (R * Jt).order(), '; places', place_perm(R * Jt), '; (R Jt)^2 on QU', [(R * Jt).power(2).img[r][0] for r in QU], '; R Jt against (Jt R)^-1 on all roots:', rel_on(R * Jt, (Jt * R).inv(), ROOTS))
say('            centre: R^2, Jt^2, K3^2 as sign elements equal on the 240:', R.power(2) == Jt.power(2), R.power(2) == K3.power(2), '; R^2 = -1 on', sum(1 for r in ROOTS if R.power(2).img[r][0] == -1), ', Jt^2 = -1 on', len(MATt), ', both -1 on', sum(1 for r in MATt if R.power(2).img[r][0] == -1))
say(f'  [{time.time() - T0:.0f} s]')

say('\n=== 6b. Does the quaternion relation depend on the signs of the lift? ===')
tb7, tb8, tth = tits(b7, eps), tits(b8, eps), tits(tht, eps)
Rp = n14 * n23.inv()
QS4 = [r for r in QU if 'X' not in places(r)]
def comm_rel(A, B, S):
    AB, BA = A * B, B * A
    if same_on(AB, BA, S): return 'commute'
    if all(AB.img[r] == (-BA.img[r][0], BA.img[r][1]) for r in S): return 'anticommute'
    return 'neither'
for e in itertools.product((1, -1), repeat=3):
    A = (tth if e[0] == 1 else tth.inv()) * (tb8 if e[1] == 1 else tb8.inv()) * (tb7 if e[2] == 1 else tb7.inv()); Jp = A.power(2)
    say(f'     lift signs (theta, 8, 7) = {e}: Jt\' = Jt {Jp == Jt}, = Jt^-1 {Jp == Jt.inv()}; on the tick frame\'s 128: with R = n14 n23: {comm_rel(Jp, R, MATt)}; with R\' = n14 n23^-1: {comm_rel(Jp, Rp, MATt)}; with n13 n24 (Tits): {rel_on(Jp, mirror("1", "3") * mirror("2", "4"), MATt)}')
say('  R\' = n14 n23^-1 (the mirrors\' sectors (i, -i) and (-i, i)): square on the 128', signs(Rp.power(2), MATt), '; with Jt:', comm_rel(Jt, Rp, ROOTS), 'on all 240; Jt R\' Jt^-1 against R\':', rel_on(Jt * Rp * Jt.inv(), Rp, ROOTS))
say('  joint sectors (R\', Jt) where they commute:')
for nmS in ('QU', 'UC', 'QD', 'EC', 'DC', 'LM'):
    sb = sector_basis([(Rp, 4), (Jt, 4)], LISTS[nmS])
    say(f'     {nmS}: {dict(Counter(lab(l) for l, v in sb))};  ' + '; '.join(f'{lab(l)}: {"+".join(sorted(nm(x) for x in v))}' for l, v in sb if 'i' in lab(l)[0] or '-i' == lab(l)[0])[:400])
say('  the mirrors\' kept states of the choice (n14, n23) = (i, -i) under Jt: eigenvalue of Jt on the span {Q14 sector i, Q23 sector -i}: Jt maps the n14 = i vector to a multiple of the n23 = -i vector:')
sq = sector_basis(two, QU)
v14 = [v for l, v in sq if lab(l) == ('i', '1')][0]; w = Jt.apply(v14)
say('      n14 = i vector:', {nm(x): str(c) for x, c in v14.items()}, ' -> ', {nm(x): str(sp.nsimplify(c)) for x, c in w.items()}, '; its (n14, n23) eigenvalues:', [next((lname(l_) for l_ in (sp.Integer(1), sp.Integer(-1), sp.I, -sp.I) if all(sp.expand(L.apply(w).get(x, 0) - l_ * w.get(x, 0)) == 0 for x in set(w) | set(L.apply(w)))), None) for L in (n14, n23)])
say(f'  [{time.time() - T0:.0f} s]')
open(os.path.join(HERE, 'out.txt'), 'w').write('\n'.join(LOG) + '\n')
