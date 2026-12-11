"""Run 1987: count and test: what the mass tables on file predict whatever the unknown amounts are.
A falsification run: nothing is fitted to make a table pass. Structure: exact (integers, Fractions, sympy). The comparison
with measured values (read from files of the repo) is in floats, after the structure, and is a comparison, not a proof.
Tick's own labels, standard order, one colour, the standard sign of the bracket. src/python/physics/ read-only. Writes only into this folder.
The preamble (bracket sign, Tits' lift, tables, sectors) is run 1968's code, executed from its source up to its first line of
output; the ring-of-five numbers are run 1984's definitions, copied."""
import sys, os, json, itertools, time, re, signal
sys.dont_write_bytecode = True
HERE = os.path.dirname(os.path.abspath(__file__))
ROOT = os.path.dirname(os.path.dirname(HERE))
src = open(os.path.join(ROOT, 'sims/run1968/run.py')).read()
src = src[:src.index("say('Run 1968.")]
exec(compile(src, 'run1968-preamble', 'exec'), globals())
from physics.e8 import THETA
T0 = time.time()
A_, B_ = sp.symbols('A B', real=True)
au, bu, cu, vu, Au, Bu = sp.symbols('a_u b_u c_u v_u A_u B_u', real=True)
PL = lambda r: ''.join(places(r))
fac = lambda x, y: max(abs(x / y), abs(y / x)) if x != 0 and y != 0 else float('inf')
f3 = lambda t: float('%.3g' % t)

say('Run 1987. What the mass tables on file predict for every value of the amounts; then the test against the measured masses on file.')
say('Exact structure; tick\'s own labels; one colour; kept sectors and lifts of run 1966/1968. Nothing fitted. [P] = an identity (proof by exact algebra here); [C] = a comparison with measured values.')

# ------------------------------------------------------------------ helpers
def cpoly(M):
    """mass^2 polynomial of a table: det(x - M M^+), expanded."""
    G = (M * M.H).applyfunc(lambda t: sp.expand(sp.simplify(t)))
    return sp.expand(G.charpoly(xx).as_expr())
def obs(poly):
    """the elementary symmetric functions of the mass^2 (coefficients after the leading one, with signs)."""
    cs = sp.Poly(poly, xx).all_coeffs()
    return [sp.expand((-1) ** k * c) for k, c in enumerate(cs)][1:]
def jac_rank(exprs, syms, seed=7):
    import random as _r
    rng = _r.Random(seed); best = 0
    for _ in range(3):
        pt = {s: sp.Rational(rng.randint(2, 40), rng.randint(1, 9)) for s in syms}
        J = sp.Matrix([[sp.diff(e, s).subs(pt) for s in syms] for e in exprs])
        best = max(best, J.rank())
    return best
class TimeUp(Exception): pass
def _alarm(*a): raise TimeUp()
def eliminate(exprs, amounts, names, seconds=45):
    """Generators of the ideal of relations among the observables (free of the amounts), by a lex Groebner basis."""
    syms = sp.symbols(names)
    signal.signal(signal.SIGALRM, _alarm); signal.alarm(seconds)
    try:
        G = sp.groebner([s - e for s, e in zip(syms, exprs)], *amounts, *syms, order='lex')
        out = [sp.factor(g) for g in G.exprs if not (g.free_symbols & set(amounts))]
    except TimeUp:
        out = None
    finally:
        signal.alarm(0)
    return out
def count(label, pu, pd, pe, amounts, elim=True, names=None):
    """observables = all symmetric functions of up, down, lepton mass^2; relations = observables - rank of the Jacobian."""
    ou, od, oe = obs(pu), obs(pd), obs(pe)
    allo = ou + od + oe; n = len(allo); rk = jac_rank(allo, amounts) if amounts else 0
    say(f'  {label}: observables {n} (up {len(ou)}, down {len(od)}, lepton {len(oe)}); amounts written {len(amounts)}; rank of the Jacobian (amounts that the masses see) {rk}; independent relations {n} - {rk} = {n - rk}   [P: exact rank at random rational points]')
    say(f'      lepton polynomial = down polynomial identically: {sp.expand(pd - pe) == 0}   [P]')
    if elim and amounts:
        nu, nd = len(ou), len(od)
        names = names or ' '.join([f'U{k + 1}' for k in range(nu)] + [f'D{k + 1}' for k in range(nd)])
        rel = eliminate(ou + od, list(amounts), names)
        if rel is None: say('      elimination (Groebner, lex): did not finish in the time allowed; relations below are stated by hand and checked by substitution')
        else:
            say(f'      elimination (Groebner, lex; U_k, D_k = k-th elementary symmetric function of the up, down mass^2): {len(rel)} generators free of the amounts:')
            for g in rel: say('         ', g, '= 0')
    return n, rk

# ------------------------------------------------------------------ measured values, from files only
PD = os.path.join(ROOT, 'sims/run1926/pdg')
def pdgval(f, desc):
    d = json.load(open(os.path.join(PD, f + '.json')))
    for p in d['summaries']['properties']:
        if p['description'] == desc:
            v = p['pdg_values'][0]; sc = {'MeV': 1.0, 'GeV': 1000.0}[v['unit']]
            return v['value'] * sc, v['error_positive'] * sc, f'sims/run1926/pdg/{f}.json, entry "{desc}" ({v["value_text"]} {v["unit"]})'
MEAS = {'u': pdgval('Q002', 'u-QUARK MASS'), 'c': pdgval('Q004', 'c-QUARK MASS'), 't': pdgval('Q007', 't-Quark Mass (Direct Measurements)'),
        'd': pdgval('Q001', 'd-QUARK MASS'), 's': pdgval('Q003', 's-QUARK MASS'), 'b': pdgval('Q005', 'b-QUARK MASS'),
        'e': pdgval('S003', 'e MASS'), 'mu': pdgval('S004', 'mu MASS'), 'tau': pdgval('S035', 'tau MASS')}
m = {k: v[0] for k, v in MEAS.items()}
UPS, DNS, LEP = ['u', 'c', 't'], ['d', 's', 'b'], ['e', 'mu', 'tau']
ckm_txt = open(os.path.join(ROOT, 'notes/literature/pdg-ckm-2026.md')).read()
VM = {k: float(v) for k, v in re.findall(r'\|V_(\w\w)\| ([0-9.]+)', ckm_txt)}
VMEAS = np.array([[VM[a + b] for b in 'dsb'] for a in 'uct'])

# ================================================================== 0. tied or free
say('\n=== 0. Is the amount on -h tied to the amount on h? ===')
kk = {p: sp.Symbol('k' + ''.join(p)) for p in PAIRS}; kq = {p: sp.Symbol('q' + ''.join(p)) for p in PAIRS}
phi_all = {LB0[p]: kk[p] for p in PAIRS}; phi_all.update({L0[p]: kq[p] for p in PAIRS})        # independent numbers on the 20 root vectors
Mup = form(QU, UC, phi_all, eps)                                    # Q x u^c : sees the components on the opposite roots
Mup_c = form([neg(r) for r in UC], [neg(r) for r in QU], phi_all, eps)   # the conjugate block (opposite of u^c) x (opposite of Q): sees the components on the roots
Mdn = form(QD, DC, phi_all, eps)
say('  the up table Q x u^c contains only components on the OPPOSITE neutral doublet roots:', Mup.free_symbols <= set(kk.values()), '; its conjugate block (opp u^c) x (opp Q) only components on the roots:', Mup_c.free_symbols <= set(kq.values()), '; the down table Q x d^c only components on the roots:', Mdn.free_symbols <= set(kq.values()))
tie = {kq[p]: -sgm(eps, LB0[p]) * sp.conjugate(kk[p]) for p in PAIRS}
herm = (Mup_c.subs(tie, simultaneous=True) - Mup.H).applyfunc(sp.simplify)
herm2 = (Mup_c.subs(tie, simultaneous=True) + Mup.H).applyfunc(sp.simplify)
say('  with phi(root) = -sgm conj phi(opposite root) (the compact form\'s conjugation; what the runs\' code uses) the conjugate block is', '+' if herm.is_zero_matrix else ('-' if herm2.is_zero_matrix else '?'), 'the hermitian conjugate of the up block, entry by entry: True' if (herm.is_zero_matrix or herm2.is_zero_matrix) else 'NOT a multiple')
# and only then: solve for general relation
gen = {kq[p]: sp.Symbol('t' + ''.join(p)) * sp.conjugate(kk[p]) for p in PAIRS}
sgn = +1 if herm.is_zero_matrix else -1
eqs = [sp.simplify(e) for e in (Mup_c.subs(gen, simultaneous=True) - sgn * Mup.H) if e != 0]
tsol = set()
for e in eqs:
    t = [s for s in e.free_symbols if str(s).startswith('t')]
    if t: tsol.add((str(t[0]), sp.solve(e, t[0])[0] if sp.solve(e, t[0]) else None))
say('  the block [[0, M], [M\', 0]] of the up type on (Q, u^c) and their opposites is (anti)hermitian exactly when every root\'s component is that conjugate of its opposite\'s (solved entry by entry, one value each):', len(tsol) == 10 and all(v in (1, -1) for _, v in tsol))
say('  DECISION. STRUCTURE: the amount on a root enters the down and lepton tables AND the conjugate block of the up table. If the mass operator is ad H for one H with one number per root vector, and the up-type operator on states and their opposites is hermitian (masses real), the amounts are TIED: |phi(-h)| = |phi(h)|. They are FREE only if the up term and the down term are two different operators (two fields on the same roots). Both are done below; TIED is what runs 1963 to 1984 computed.')

REL = []          # (table, relation text, kind of test, result text, PASS/FAIL)
VERD = []
def record(tab, text, res, ok): REL.append((tab, text, res, 'PASS' if ok else 'FAIL'))

# measured ratios used again and again
say('\n=== Measured values (files only) ===')
for k, v in MEAS.items(): say(f'  {k}: {v[0]:.6g} MeV +- {v[1]:.2g}   [{v[2]}]')
say('  The quark files state no scheme or scale ("OUR EVALUATION"); the PDG API entries are its standard summary values. Which scheme and scale each holds: not on file. (By PDG convention the light quarks are at 2 GeV, c and b at their own mass, t the direct measurement: said from the PDG\'s convention, not from a file; the repo has no running.)')
say('  CKM magnitudes: notes/literature/pdg-ckm-2026.md (global fit, eqs. 12.26 to 12.28):', {k: VM[k] for k in ('ud', 'us', 'ub', 'cd', 'cs', 'cb', 'td', 'ts', 'tb')})
say('  ratios within a kind (stable under running): u/c %.3g, c/t %.3g; d/s %.3g, s/b %.3g; e/mu %.4g, mu/tau %.4g' % (m['u'] / m['c'], m['c'] / m['t'], m['d'] / m['s'], m['s'] / m['b'], m['e'] / m['mu'], m['mu'] / m['tau']))

# ---- generic tests
def test_zero(tab, kind='up'):
    names = {'up': UPS, 'down': DNS, 'lepton': LEP}[kind]; k = min(names, key=lambda n: m[n]); v, e, _ = MEAS[k]
    record(tab, f'one {kind} mass = 0', f'lightest measured: m_{k} = {v:.3g} +- {e:.2g} MeV, {v / e:.0f} errors from zero', v / e < 5)
def test_equal(tab, kind):
    names = {'up': UPS, 'down': DNS, 'lepton': LEP}[kind]
    best = min(((fac(m[x], m[y]), x, y) for x, y in itertools.combinations(names, 2)))
    record(tab, f'two {kind} masses equal', f'closest measured pair {best[1]}, {best[2]}: ratio {best[0]:.3g} (best of 3 pairs; tolerance 1.3)', best[0] <= 1.3)
def test_lep_down(tab):
    res = []
    for perm in itertools.permutations(LEP):
        r1 = fac(m[DNS[0]] / m[DNS[1]], m[perm[0]] / m[perm[1]]); r2 = fac(m[DNS[1]] / m[DNS[2]], m[perm[1]] / m[perm[2]])
        ab = max(fac(m[d], m[l]) for d, l in zip(DNS, perm))
        res.append((max(r1, r2), r1, r2, ab, perm))
    b = min(res)
    record(tab, 'lepton = down, as ratios within each kind: m_d/m_s = m_e/m_mu, m_s/m_b = m_mu/m_tau (stable under running)',
           f'best of 6 assignments {b[4]}: (d/s)/(e/mu) = {m["d"] / m["s"] / (m[b[4][0]] / m[b[4][1]]):.3g}, (s/b)/(mu/tau) = {m["s"] / m["b"] / (m[b[4][1]] / m[b[4][2]]):.3g}; tolerance 1.3', b[0] <= 1.3)
    b2 = min(res, key=lambda t: t[3])
    record(tab, 'lepton = down, mass by mass (a quark against a lepton: scale-dependent, no running in the repo)',
           f'best of 6 assignments {b2[4]}: d/{b2[4][0]} = {m["d"] / m[b2[4][0]]:.3g}, s/{b2[4][1]} = {m["s"] / m[b2[4][1]]:.3g}, b/{b2[4][2]} = {m["b"] / m[b2[4][2]]:.3g}; tolerance 2', b2[3] <= 2)

# ================================================================== T1
say('\n=== T1. Amounts on joining roots alone: v on {4,X}; a, b, c on {2,3}, {1,3}, {1,2}; generations = tens at places 1, 2, 3 ===')
phi1 = {LB0[('4', 'X')]: v_, LB0[('2', '3')]: a_, LB0[('1', '3')]: b_, LB0[('1', '2')]: c_}
U5, D5, E5 = tables(phi1)
inside = [j for j, r in enumerate(DC) if set(places(r)) <= {'1', '2', '3'}]; wide = inside + [j for j, r in enumerate(DC) if set(places(r)) == {'4', 'X'}]
assert [places(LM[j]) for j in inside] == [places(DC[j]) for j in inside]
U1 = U5[:3, :3]; D1s, E1s = D5.extract([0, 1, 2], inside), E5.extract([0, 1, 2], inside); D1w, E1w = D5.extract([0, 1, 2], wide), E5.extract([0, 1, 2], wide)
say('  up table (Q_1..3 x u^c_1..3):', U1.tolist()); say('  down table, five-bars on {1,2},{1,3},{2,3} and {4,X}:', D1w.tolist())
pU1 = cpoly(U1)
say('  up mass^2:', sp.factor(pU1), '= 0;  down, three five-bars inside 1,2,3:', sp.factor(cpoly(D1s)), '; with the five-bar on {4,X} as well:', sp.factor(cpoly(D1w)))
say('  -- TIED:')
count('T1 strict (three five-bars)', pU1, cpoly(D1s), cpoly(E1s), [a_, b_, c_, v_])
count('T1 wide (the five-bar on {4,X} kept too)', pU1, cpoly(D1w), cpoly(E1w), [a_, b_, c_, v_])
say('  -- FREE (the up term carries its own a_u, b_u, c_u):')
pU1f = pU1.subs({a_: au, b_: bu, c_: cu}, simultaneous=True)
count('T1 wide, free', pU1f, cpoly(D1w), cpoly(E1w), [au, bu, cu, a_, b_, c_, v_])
r2 = a_ ** 2 + b_ ** 2 + c_ ** 2
h1 = sp.expand(pU1 - xx * (xx - r2) ** 2) == 0 and sp.expand(cpoly(D1w) - (xx - v_ ** 2) ** 2 * (xx - v_ ** 2 - r2)) == 0 and sp.expand(cpoly(D1s) - (xx - v_ ** 2) ** 3) == 0
say('  relations in masses [P, checked by substitution: %s]: up (0, r, r); down = lepton (v, v, sqrt(v^2 + r^2)) wide, (v, v, v) strict; r^2 = a^2 + b^2 + c^2.' % h1)
say('     TIED, wide, 7: m_u1 = 0; m_u2 = m_u3; m_d1 = m_d2; m_d3^2 = m_d1^2 + m_u3^2; lepton = down (3).   FREE, 6: the same without the fourth.')
test_zero('T1'); test_equal('T1', 'up'); test_equal('T1', 'down'); test_lep_down('T1')
# the cross relation, best assignment given the equal pairs are forced on it
x1 = min((fac(m[d3] ** 2, m[d1] ** 2 + m[u3] ** 2), d3, d1, u3) for d3 in DNS for d1 in DNS if d1 != d3 for u3 in UPS)
record('T1 (tied)', 'm_d3^2 = m_d1^2 + m_u3^2 (an up against a down quark; files at different scales: tolerance 2)', f'best of 18 assignments: d3 = {x1[1]}, d1 = {x1[2]}, u3 = {x1[3]}: ratio of the two sides (in mass, not mass^2) {x1[0] ** 0.5:.3g}', x1[0] ** 0.5 <= 2)
# mixing
sg = [eps(sub(QD[0], QU[0]), QU[i]) for i in range(3)]
say('  mixing: the left states of the up and the down table are the two members of one doublet; E_W Q_i(2/3) = s_i Q_i(-1/3) with signs', sg, '(the W\'s root is the same for all places:', len(set(sub(QD[i], QU[i]) for i in range(5))) == 1, ')')
Sg = sp.diag(*sg); Gu = (U1 * U1.H).applyfunc(sp.expand); Gd = (Sg * D1w * D1w.H * Sg).applyfunc(sp.expand)
nu0 = U1.T.nullspace()[0]; nu0 = (nu0 * sp.lcm([sp.denom(t) for t in nu0])).applyfunc(sp.simplify)
say('     up state without mass (left):', list(nu0), '; D D^+ - v^2 =', (Gd - v_ ** 2 * sp.eye(3)).applyfunc(sp.factor).tolist())
al = ((Gd - (v_ ** 2 + r2) * sp.eye(3)) * nu0).applyfunc(sp.expand)
say('     the up state without mass is the heaviest down state (D D^+ n = (v^2 + r^2) n):', al.is_zero_matrix, '  [P] => the lightest up type sits wholly on the heaviest down type, for all amounts: |V| has a 1 where the measured |V_ub| is', VM['ub'])
record('T1 (wide)', 'mixing: (lightest up, heaviest down) element of |V| = 1', f'measured |V_ub| = {VM["ub"]}; even the largest element of that row and column, |V_ud| = {VM["ud"]} / |V_tb| = {VM["tb"]}, belongs to other pairs', False)
VERD.append(('T1', 'v; r (a, b, c enter only as r, and as the direction of the massless state)', '2 tied / 3 free', '7 / 6', 'EXCLUDED: up zero, up equal pair, down equal pair, lepton = down; mixing'))
say(f'  [{time.time() - T0:.0f} s]')

# ================================================================== T2
say('\n=== T2. One lifted mirror (1~2), four generations; joining root on {4,X}; all amounts the mirror fixes ===')
P = ('1', '2'); J = ('4', 'X'); n = mirror(*P)
fixed = [p for p in PAIRS if n.img[LB0[p]] == (1, LB0[p])]
sQ, sU, sQD, sDC, sEC, sLM = (sector_basis([(n, 4)], st) for st in (QU, UC, QD, DC, EC, LM))
Qk, Uk = keep(sQ, {('i',), ('1',)}), keep(sU, {('-i',), ('1',)}); QDk, DCk = keep(sQD, {('i',), ('1',)}), keep(sDC, {('-i',), ('1',)}); ECk, LMk = keep(sEC, {('i',), ('1',)}), keep(sLM, {('-i',), ('1',)})
UpA, DnA, LeA = proj(UALL, QU, UC, Qk, Uk), proj(DALL, QD, DC, QDk, DCk), proj(EALL, EC, LM, ECk, LMk)
full = {J: v_, P: a_}; oth = [p for p in fixed if p not in (P, J)]
for s_, p in zip((c1_, c2_), oth): full[p] = s_
say('  amounts fixed by the mirror:', {''.join(p): str(s) for p, s in full.items()}, '; kept generations:', [gname(v) for _, v in Qk], '; kept five-bars:', len(DCk))
U2, D2, E2 = cl(subsK(UpA, full)), cl(subsK(DnA, full)), cl(subsK(LeA, full))
pU2, pD2, pE2 = cpoly(U2), cpoly(D2), cpoly(E2)
say('  up mass^2:', sp.factor(pU2), '; down:', sp.factor(pD2))
count('T2 tied', pU2, pD2, pE2, [a_, v_, c1_, c2_])
rr = v_ ** 2 + c1_ ** 2 + c2_ ** 2
h2 = sp.expand(pU2 - xx * (xx - a_ ** 2) * (xx - rr) ** 2) == 0 and sp.expand(pD2 - (xx - rr) * (xx - a_ ** 2) ** 2 * (xx - a_ ** 2 - rr)) == 0
say('  relations [P, by substitution: %s]: up (a, r, r, 0), down = lepton (r, a, a, sqrt(a^2 + r^2)), r^2 = v^2 + c1^2 + c2^2: 2 amounts seen; 12 - 2 = 10 relations.' % h2)
say('     Four generations against three measured: whichever one is taken as not yet seen, the three left of the up type are (a, r, r), (r, r, 0), (a, r, 0): an equal pair or a zero. Free amounts for the up term do not change the up type\'s own pattern.')
test_zero('T2 (if the up type keeps the 0)'); test_equal('T2 (if the up type keeps r, r)', 'up'); test_lep_down('T2')
VERD.append(('T2', 'a; r', '2 (3 free)', '10 of 12 (9 free)', 'EXCLUDED: every three of the four up masses hold a zero or an equal pair; lepton = down'))
say(f'  [{time.time() - T0:.0f} s]')

# ================================================================== T3
say('\n=== T3. Two lifted mirrors 1~2, 3~4 (X left); joining root J: classes A (J = {1,2}), B (J = {1,3}), C (J = {4,X}) ===')
KQ = {('i', '1'), ('1', 'i'), ('1', '1')}; KU = {('-i', '1'), ('1', '-i'), ('1', '1')}
P1, P2 = ('1', '2'), ('3', '4'); n1, n2 = mirror(*P1), mirror(*P2); two = [(n1, 4), (n2, 4)]
sQ, sU, sQD, sDC, sEC, sLM = (sector_basis(two, st) for st in (QU, UC, QD, DC, EC, LM))
Qk, Uk, QDk, DCk, ECk, LMk = keep(sQ, KQ), keep(sU, KU), keep(sQD, KQ), keep(sDC, KU), keep(sEC, KQ), keep(sLM, KU)
wroot = sub(QD[0], QU[0])
QDp = [(l, {add(x, wroot): eps(wroot, x) * c for x, c in v.items()}) for l, v in Qk]        # the doublet partners of the kept Q states
same_span = all(set(v) == set(u) for (_, v), (_, u) in zip(QDp, QDk))
say('  kept generations (Q):', [gname(v) for _, v in Qk], '; the down-type left states are taken as the doublet partners E_W Q (same sectors:', same_span, ')')
UpA, DnA, LeA = proj(UALL, QU, UC, Qk, Uk), proj(DALL, QD, DC, QDp, DCk), proj(EALL, EC, LM, ECk, LMk)
T3 = {}
for c, Jp, phi in (('A', ('1', '2'), {('1', '2'): v_, ('3', '4'): B_}), ('B', ('1', '3'), {('1', '3'): v_, ('1', '2'): A_, ('3', '4'): B_}), ('C', ('4', 'X'), {('4', 'X'): v_, ('3', '4'): A_, ('1', '2'): B_})):
    U_, D_, E_ = cl(subsK(UpA, phi)), cl(subsK(DnA, phi)), cl(subsK(LeA, phi))
    T3[c] = (U_, D_, E_, cpoly(U_), cpoly(D_), cpoly(E_))
    say(f'  --- class {c}: J = {"".join(Jp)}; amounts', {''.join(p): str(s) for p, s in phi.items()})
    say('      up table:', U_.tolist()); say('      down table:', D_.tolist())
    say('      up mass^2:', sp.factor(T3[c][3]), ';  down:', sp.factor(T3[c][4]))
    am = [s for s in (A_, B_, v_) if s in U_.free_symbols | D_.free_symbols]
    say('      TIED:'); count(f'T3 {c}', T3[c][3], T3[c][4], T3[c][5], am)
    say('      FREE:'); count(f'T3 {c} free', T3[c][3].subs({A_: Au, B_: Bu, v_: vu}, simultaneous=True), T3[c][4], T3[c][5], [s for s in (Au, Bu, vu) if s in T3[c][3].subs({A_: Au, B_: Bu, v_: vu}, simultaneous=True).free_symbols] + am, elim=False)
    Gu = (U_ * U_.H).applyfunc(sp.expand); Gd = (D_ * D_.H).applyfunc(sp.expand)
    T3[c] += (Gu, Gd)
    say('      U U^+ =', Gu.tolist()); say('      D D^+ =', Gd.tolist()); say('      commutator [U U^+, D D^+] = 0 (no mixing for any amounts):', bool((Gu * Gd - Gd * Gu).applyfunc(lambda t: sp.simplify(sp.expand(t))) == sp.zeros(3, 3)), '; commutator:', (Gu * Gd - Gd * Gu).applyfunc(lambda t: sp.factor(sp.simplify(sp.expand(t)))).tolist())
# complex amounts: do phases add parameters?
say('  complex amounts (the down and lepton tables then carry the conjugates): spectra at two sets of amounts of equal sizes and different phases:')
for c, phi in (('A', {('1', '2'): v_, ('3', '4'): B_}), ('B', {('1', '3'): v_, ('1', '2'): A_, ('3', '4'): B_}), ('C', {('4', 'X'): v_, ('3', '4'): A_, ('1', '2'): B_})):
    outp = []
    for vals in ({A_: 13, B_: 5, v_: 25}, {A_: 5 + 12 * sp.I, B_: 3 - 4 * sp.I, v_: 7 + 24 * sp.I}, {A_: 12 - 5 * sp.I, B_: 5 * sp.I, v_: -15 + 20 * sp.I}):
        su = cpoly(subsK(UpA, {p: s.subs(vals) for p, s in phi.items()})); sd = cpoly(subsK(DnA, {p: sp.conjugate(s.subs(vals)) for p, s in phi.items()}))
        outp.append((str(sp.factor(su)), str(sp.factor(sd))))
    say(f'      class {c}: the same for all three: up {len(set(o[0] for o in outp)) == 1}, down {len(set(o[1] for o in outp)) == 1}' + ('' if len(set(outp)) == 1 else f'   up polynomials: {sorted(set(o[0] for o in outp))}'))

say('      so in class B one phase (that of A B against v^2) is a further amount the masses see: 4 real amounts, 5 relations; the up zero and lepton = down are untouched by it; in A and C the phases drop out.')
# class A
hA = sp.expand(T3['A'][3] - xx * (xx - v_ ** 2) * (xx - B_ ** 2)) == 0 and sp.expand(T3['A'][4] - (xx - v_ ** 2) * (xx - B_ ** 2) * (xx - v_ ** 2 - B_ ** 2)) == 0
say('  class A relations [P: %s]: up (v, B, 0); down = lepton (B, v, sqrt(v^2 + B^2)). TIED 7: m_u1 = 0; m_d1 = m_u2; m_d2 = m_u3; m_d3^2 = m_d1^2 + m_d2^2; lepton = down (3). FREE 5: m_u1 = 0; m_d3^2 = m_d1^2 + m_d2^2; lepton = down.' % hA)
test_zero('T3 A'); test_lep_down('T3 A')
record('T3 A', 'm_b^2 = m_s^2 + m_d^2 (heaviest down from the two others; within one kind)', f'm_b / sqrt(m_s^2 + m_d^2) = {m["b"] / (m["s"] ** 2 + m["d"] ** 2) ** 0.5:.3g}; tolerance 1.3', fac(m['b'], (m['s'] ** 2 + m['d'] ** 2) ** 0.5) <= 1.3)
xA = min((max(fac(m[d1], m[u2]), fac(m[d2], m[u3])), d1, u2, d2, u3) for d1, d2 in itertools.permutations(DNS, 2) for u2, u3 in itertools.permutations(UPS, 2))
record('T3 A (tied)', 'two down masses equal two up masses', f'best of 36 assignments: {xA[1]} = {xA[2]} (ratio {fac(m[xA[1]], m[xA[2]]):.3g}), {xA[3]} = {xA[4]} (ratio {fac(m[xA[3]], m[xA[4]]):.3g}); tolerance 2', xA[0] <= 2)
VERD.append(('T3 A', 'v; B', '2 tied / 4 free', '7 / 5', 'EXCLUDED: up zero; m_b^2 = m_s^2 + m_d^2; lepton = down; no mixing'))
# class B
m1m2 = sp.symbols('m1 m2', positive=True)
pUB, pDB = T3['B'][3], T3['B'][4]
quad = sp.expand(sp.cancel(pUB / xx)); hB = sp.expand(pDB - (xx - A_ ** 2 - B_ ** 2) * quad) == 0
say('  class B relations [P: down polynomial = (x - A^2 - B^2) times the up polynomial / x: %s]: up (m1, m2, 0); down = lepton (m1, m2, sqrt(A^2 + B^2)); sum and product of the up mass^2:' % hB, sp.factor(-quad.coeff(xx, 1)), ',', sp.factor(quad.coeff(xx, 0)))
say('     TIED 6: m_u1 = 0; m_d1 = m_u2; m_d2 = m_u3; lepton = down (3); and the bounds |m1 - m2|/sqrt2 <= m_d3 <= sqrt(m1^2 + m2^2) (by hand from A^2 + B^2 >= 2|AB|). FREE 4: m_u1 = 0; lepton = down.')
test_zero('T3 B'); test_lep_down('T3 B')
record('T3 B (tied)', 'two down masses equal the two non-zero up masses', f'best of 36 assignments: {xA[1]} = {xA[2]} (ratio {fac(m[xA[1]], m[xA[2]]):.3g}), {xA[3]} = {xA[4]} (ratio {fac(m[xA[3]], m[xA[4]]):.3g}); tolerance 2', xA[0] <= 2)
VERD.append(('T3 B', 'A; B; v', '3 tied / 6 free', '6 / 4', 'EXCLUDED: up zero; lepton = down; no mixing (the tables commute)'))
# class C
u1, u2, uB = sp.symbols('u1 u2 uB', positive=True)
pUC, pDC = T3['C'][3], T3['C'][4]
subC = {A_: u1 - u2, v_: sp.sqrt(2 * u1 * u2), B_: uB}
hC1 = sp.expand(pUC.subs(subC, simultaneous=True) - (xx - uB ** 2) * (xx - u1 ** 2) * (xx - u2 ** 2)) == 0
hC2 = sp.expand(pDC.subs(subC, simultaneous=True) - (xx - (u1 - u2) ** 2) * (xx - uB ** 2) * (xx - (u1 ** 2 + u2 ** 2 - u1 * u2 + uB ** 2))) == 0
say('  class C: put A = u1 - u2, v^2 = 2 u1 u2, B = uB: the up polynomial becomes (x - uB^2)(x - u1^2)(x - u2^2): %s; the down polynomial (x - (u1 - u2)^2)(x - uB^2)(x - (u1^2 + u2^2 - u1 u2 + uB^2)): %s   [P]' % (hC1, hC2))
say('     TIED 6 relations: with the up masses uB and u1 >= u2:  one down mass = u1 - u2;  one down mass = uB;  the third: m^2 = uB^2 + u1^2 + u2^2 - u1 u2;  lepton = down (3).')
say('     FREE (up amounts A_u, B_u, v_u its own): the up masses are any three (A_u = u1 - u2, v_u^2 = 2 u1 u2, B_u = uB); down = lepton (A, B, sqrt(A^2 + B^2 + v^2/2)): 3 relations lepton = down and one bound, m_d3^2 >= m_d1^2 + m_d2^2.')
bestC = []
for ub in UPS:
    o = sorted([x for x in UPS if x != ub], key=lambda x: -m[x]); pred = (m[o[0]] - m[o[1]], m[ub], (m[ub] ** 2 + m[o[0]] ** 2 + m[o[1]] ** 2 - m[o[0]] * m[o[1]]) ** 0.5)
    for perm in itertools.permutations(DNS):
        fs = [fac(p, m[d]) for p, d in zip(pred, perm)]
        bestC.append((max(fs), ub, perm, [f3(p) for p in pred], [f3(f) for f in fs]))
    say(f'     [C] tied, the down masses predicted from the measured up masses, uB = {ub}: (u1 - u2, uB, third) = ({pred[0]:.4g}, {pred[1]:.4g}, {pred[2]:.4g}) MeV; measured d, s, b = ({m["d"]:.3g}, {m["s"]:.3g}, {m["b"]:.4g})')
bC = min(bestC)
record('T3 C (tied)', 'down masses = (u1 - u2, uB, sqrt(uB^2 + u1^2 + u2^2 - u1 u2)) (up against down quarks; tolerance 2)', f'best of 18 assignments: uB = {bC[1]}, down order {bC[2]}: predicted {bC[3]} MeV, factors off {bC[4]}', bC[0] <= 2)
okb = m['b'] ** 2 >= m['s'] ** 2 + m['d'] ** 2
record('T3 C (free)', 'bound m_b^2 >= m_s^2 + m_d^2 (within one kind)', f'{m["b"] ** 2:.4g} >= {m["s"] ** 2 + m["d"] ** 2:.4g}', okb)
test_lep_down('T3 C (tied and free)')
say(f'  [{time.time() - T0:.0f} s]')

# ---- class C mixing
say('\n  --- class C: mixing ---')
UC_, DC_ = T3['C'][0], T3['C'][1]; GuC, GdC = T3['C'][6], T3['C'][7]
say('     generation', [gname(v) for _, v in Qk][0], 'is unmixed for all amounts: U U^+ and D D^+ are both block (1) + (2 x 2):', all(GuC[0, j] == 0 and GdC[0, j] == 0 for j in (1, 2)), '; on it the up mass is', sp.sqrt(GuC[0, 0]), 'and the down mass', sp.sqrt(GdC[0, 0]), '  [P]')
say('     so |V| = 1 (+) a turn by one angle theta, for all amounts, tied or free: four elements of |V| are 0 and one is 1.   [P]')
tu = sp.simplify(2 * GuC[1, 2] / (GuC[1, 1] - GuC[2, 2])); td = sp.simplify(2 * GdC[1, 2] / (GdC[1, 1] - GdC[2, 2]))
say('     tan(2 theta_u) =', tu, ';  tan(2 theta_d) =', td, ';  theta = theta_d - theta_u')
say('     tied, in masses (A = u1 - u2, v^2 = 2 u1 u2): tan(2 theta_u) =', sp.simplify(tu.subs(subC, simultaneous=True)), ', tan(2 theta_d) =', sp.simplify(td.subs(subC, simultaneous=True)), ': the angle is a function of the up masses alone.   [P]')
tq = sp.sqrt(u2 / u1); idu = sp.simplify(2 * tq / (1 - tq ** 2) + tu.subs(subC, simultaneous=True)) == 0
Dm = sp.Symbol('D', positive=True); tdd = sp.sqrt(2) * A_ / v_; idd = sp.simplify(2 * tdd / (1 - tdd ** 2) - td) == 0
say('     EXACT: tan(theta_u) = sqrt(u2/u1), the square root of the ratio of the two up masses in the mixed block (2t/(1 - t^2) = -tan(2 theta_u)): %s;  tan(theta_d) = sqrt2 A/v = A / sqrt(m_d3^2 - A^2 - B^2) (the down mass of the unmixed generation over ...): %s   [P]' % (idu, idd))
say('     so the one mixing angle is theta = arctan sqrt(u2/u1) +- arctan(A / sqrt(m_d3^2 - A^2 - B^2)); tied: the sign is + and A = u1 - u2; free: either sign (the signs of A_u and A are independent).')
def Vnum(Aup, Bup, vup, Ad, Bd, vd):
    Un = np.array(UC_.subs({A_: Aup, B_: Bup, v_: vup}).evalf(30).tolist(), dtype=complex); Dn = np.array(DC_.subs({A_: Ad, B_: Bd, v_: vd}).evalf(30).tolist(), dtype=complex)
    wu, Vu = np.linalg.eigh(Un @ Un.conj().T); wd, Vd = np.linalg.eigh(Dn @ Dn.conj().T)
    return np.sqrt(np.abs(wu)), np.sqrt(np.abs(wd)), np.abs(Vu.conj().T @ Vd)
say('     [C] measured |V| (rows u, c, t; columns d, s, b):', VMEAS.tolist())
say('     [C] tied: amounts from the three up masses (3 choices of uB), |V| by rising mass:')
for ub in UPS:
    o = sorted([x for x in UPS if x != ub], key=lambda x: -m[x])
    mu_, md_, V = Vnum(m[o[0]] - m[o[1]], m[ub], (2 * m[o[0]] * m[o[1]]) ** 0.5, m[o[0]] - m[o[1]], m[ub], (2 * m[o[0]] * m[o[1]]) ** 0.5)
    say(f'        uB = {ub}: up masses {[f3(t) for t in mu_]}, down masses {[f3(t) for t in md_]}, |V| = {[[round(float(t), 4) for t in row] for row in V]}')
record('T3 C', 'mixing: |V| = 1 (+) one turn: four elements of |V| are exactly 0', f'measured: the smallest elements are |V_ub| = {VM["ub"]}, |V_td| = {VM["td"]} (40 and more errors from 0), |V_cb| = {VM["cb"]}, |V_ts| = {VM["ts"]}', False)
VERD.append(('T3 C', 'A; B; v', '3 tied / 6 free', '6 / 3 and a bound', 'TIED: EXCLUDED by the up-down relations (best factor %s) and lepton = down. FREE: the QUARK MASSES pass (only a bound, which holds); lepton = down fails; mixing fails as an exact statement' % f3(bC[0])))

# ================================================================== T5
say('\n=== T5. Amounts invariant under the ring of five (c5 = the four mirrors 4>X, 3>4, 2>3, 1>2): five generations ===')
c5 = mirror('1', '2') * mirror('2', '3') * mirror('3', '4') * mirror('4', 'X')
say('  c5 moves the places', [places(c5.img[CHI[k]][1])[0] for k in PN], '; order', c5.order())
phi5 = {}
for s_, rep in ((a_, LB0[('1', '2')]), (b_, LB0[('1', '3')])):
    orb, cs = c5.orbits([rep])[0]; e = int(np.prod(cs)); assert e == 1 and len(orb) == 5
    x = s_
    for t in range(5): phi5[orb[t]] = x; x = x * cs[t]
say('  invariant amounts on the opposites:', {nm(r): str(v) for r, v in sorted(phi5.items(), key=lambda t: [IDX[p] for p in places(t[0])])})
U5i, D5i, E5i = tables(phi5); pU5, pD5, pE5 = cpoly(U5i), cpoly(D5i), cpoly(E5i)
say('  up mass^2:', sp.factor(pU5), ';  down:', sp.factor(pD5))
count('T5 tied', pU5, pD5, pE5, [a_, b_])
S5 = 5 * a_ ** 2 + 5 * b_ ** 2
Pq = [P_ for P_ in (5 * (a_ ** 2 - a_ * b_ - b_ ** 2) ** 2, 5 * (a_ ** 2 + a_ * b_ - b_ ** 2) ** 2) if sp.expand(pU5 - xx * (xx ** 2 - S5 * xx + P_) ** 2) == 0]
h5 = bool(Pq) and sp.expand(pD5 - (xx - S5) * (xx ** 2 - S5 * xx + Pq[0]) ** 2) == 0
say('  relations [P: %s]: up (m1, m1, m2, m2, 0), down = lepton (sqrt(m1^2 + m2^2), m1, m1, m2, m2); m1^2 + m2^2 = 5(a^2 + b^2), (m1 m2)^2 =' % h5, Pq[0] if Pq else '?', ' (m_k = 2|a sin(2 pi k/5) +- b sin(4 pi k/5)|: run 1966). 15 observables, 2 amounts: 13 relations.')
say('     Any three of the five up masses: an equal pair, or (m1, m2, 0). Free up amounts do not change this.')
test_zero('T5 (three up masses m1, m2, 0)'); test_equal('T5 (otherwise)', 'up'); test_lep_down('T5')
VERD.append(('T5', 'a; b', '2 tied / 4 free', '13 of 15', 'EXCLUDED: every three of the five up masses hold a zero or an equal pair; lepton = down'))
say(f'  [{time.time() - T0:.0f} s]')

# ================================================================== T4
say('\n=== T4. The ring of five as an added symmetric term (run 1984\'s two candidate tables) ===')
W = tick.tick_matrix(); Wi = np.rint(np.linalg.inv(W)).astype(np.int64)
th = [np.array(THETA, dtype=np.int64)]
for t in range(1, 30): th.append(Wi @ th[-1])
vecw = lambda w: sum((int(w[t]) * th[t] for t in range(30)), np.zeros(8, dtype=np.int64))
ipp = lambda u, v: int(np.asarray(u) @ CARTAN @ np.asarray(v))
B5 = [vecw([5 * (t % 5 == j) - 1 for t in range(30)]) for j in range(5)]
F5 = {r: tuple(ipp(r, B5[j]) for j in range(5)) for r in ROOTS}
r5 = sp.sqrt(5); s2 = (5 + r5) / 8
cs_ = {1: [1, (r5 - 1) / 4, -(r5 + 1) / 4, -(r5 + 1) / 4, (r5 - 1) / 4], 2: [1, -(r5 + 1) / 4, (r5 - 1) / 4, (r5 - 1) / 4, -(r5 + 1) / 4]}
ph = (r5 - 1) / 2; sn_ = {1: [0, 1, ph, -ph, -1], 2: [0, ph, -1, 1, -ph]}
def Zm(a, mm):
    f = F5[a]; return (sp.expand(sum(f[j] * cs_[mm][j] for j in range(5))), sp.expand(sum(f[j] * sn_[mm][j] for j in range(5))))
ZC = {(r, mm): Zm(r, mm) for r in ROOTS for mm in (1, 2)}
Z = lambda r, mm: ZC[(r, mm)]
zre = lambda z, w: sp.expand(z[0] * w[0] + s2 * z[1] * w[1])
def tri(z1, z2, z3):
    (x1, e1), (x2, e2), (x3, e3) = z1, z2, z3
    return sp.expand(x1 * x2 * x3 - s2 * (x1 * e2 * e3 + e1 * x2 * e3 + e1 * e2 * x3))
S_of = lambda rows, cols, mm: sp.Matrix(len(rows), len(cols), lambda i, j: zre(Z(rows[i], mm), Z(cols[j], mm)))
Ssum = lambda rows, cols: (S_of(rows, cols, 1) + S_of(rows, cols, 2)).applyfunc(sp.expand)
def Tsum(rows, cols):
    Tm = sp.zeros(len(rows), len(cols))
    for i, a in enumerate(rows):
        for j, b in enumerate(cols):
            if inner(a, b) == -1:
                h = neg(add(a, b))
                if h in L0J: Tm[i, j] = sp.expand(tri(Z(a, 1), Z(b, 1), Z(h, 1)) + tri(Z(a, 2), Z(b, 2), Z(h, 2)))
    return Tm
def svals(Mx): return sorted(np.linalg.svd(np.array(sp.Matrix(Mx).evalf(30).tolist(), dtype=complex), compute_uv=False).tolist(), reverse=True)
comp = lambda g: tuple(p for p in ('1', '2', '3') if p != g)
QU3, UC3, QD3, EC3 = QU[:3], UC[:3], QD[:3], EC[:3]
DC3 = [next(r for r in DC if places(r) == comp(g)) for g in ('1', '2', '3')]; LM3 = [next(r for r in LM if places(r) == comp(g)) for g in ('1', '2', '3')]
# (i) no amount at all
L0J = set(LB0.values()) | set(L0.values())                         # up: any joining root (run 1984's T on places 1, 2, 3)
SU, SD, SE = Ssum(QU3, UC3), Ssum(QD3, DC3), Ssum(EC3, LM3); TU = Tsum(QU3, UC3)
L0J = {L0[('4', 'X')], LB0[('4', 'X')]}                            # down and lepton: the joining root on {4, X}
TD, TE = Tsum(QD3, DC3), Tsum(EC3, LM3)
say('  generations: tens at 1, 2, 3; five-bars on {2,3}, {1,3}, {1,2} (the joining root on {4,X}).')
say('  (i) no amount. S_sum: up', SU.tolist(), 'masses', [f3(t) for t in svals(SU)], '; down', SD.tolist(), 'masses', [f3(t) for t in svals(SD)], '; lepton masses', [f3(t) for t in svals(SE)])
say('      T_sum: up', TU.tolist(), 'masses', [f3(t) for t in svals(TU)], '; down (joining root on {4,X})', TD.tolist(), 'masses', [f3(t) for t in svals(TD)], '; lepton', [f3(t) for t in svals(TE)])
for nmT, tabs in (('T4 S_sum, no amount', (SU, SD, SE)), ('T4 T_sum, no amount', (TU, TD, TE))):
    for kind, Mx, names in zip(('up', 'down', 'lepton'), tabs, (UPS, DNS, LEP)):
        sv = svals(Mx); pr = (sv[2] / sv[0], sv[1] / sv[0]); ms = (m[names[0]] / m[names[2]], m[names[1]] / m[names[2]])
        ok = sv[2] > 1e-9 and fac(pr[0], ms[0]) <= 1.3 and fac(pr[1], ms[1]) <= 1.3
        record(nmT, f'{kind}: ratios (lightest, middle)/heaviest are pure numbers ({f3(pr[0])}, {f3(pr[1])})', f'measured ({f3(ms[0])}, {f3(ms[1])}): factors off {f3(fac(pr[0], ms[0])) if sv[2] > 1e-9 else "inf"}, {f3(fac(pr[1], ms[1]))}', ok)
# (ii) with amounts: up M(a, b, c) + eps S_sum ; down v D0 + eps S_sum
e_ = sp.Symbol('eps', real=True)
Mu4 = U1 + e_ * SU; D0 = D1s; Md4 = D0 + e_ * SD; Me4 = E1s + e_ * SE
say('  (ii) with amounts: up = M(a, b, c) + eps S_sum;  down = v D0 + eps S_sum with D0 =', (D0 / v_).tolist(), '; lepton the same with', (E1s / v_).tolist())
pU4, pD4, pE4 = cpoly(Mu4), cpoly(Md4), cpoly(Me4)
count('T4 with amounts, tied (one eps)', pU4, pD4, pE4, [a_, b_, c_, v_, e_], elim=False)
rkU = jac_rank(obs(pU4), [a_, b_, c_, e_]); rkD = jac_rank(obs(pD4), [v_, e_])
say(f'      the up type alone: 3 masses, rank {rkU}: no EQUALITY among the up masses; the down type alone: 3 masses, rank {rkD}: {3 - rkD} relation(s); down polynomial:', sp.factor(pD4))
relD = eliminate(obs(pD4), [v_, e_], 'D1 D2 D3')
say('      the down relation (elimination):', relD if relD is None else [str(g) + ' = 0' for g in relD])
say('      BOUND for the up type (by hand): M antisymmetric with singular values (r, r, 0), eps S_sum symmetric with eigenvalues eps (2250, 2250, 900). The singular values of a table are at least the eigenvalues of its symmetric part in order (Fan and Hoffman), and Weyl: s2 >= r - 2250 eps, s1 <= r + 2250 eps. So s2/s1 >= max(2250 eps, r - 2250 eps)/(r + 2250 eps) >= 1/3 for all amounts.')
rng = np.random.default_rng(1987); worst = 1.0; Sn = np.array(SU.tolist(), dtype=float)
for _ in range(200000):
    a0, b0, c0 = rng.normal(size=3) * 10 ** rng.uniform(-3, 3); e0 = 10 ** rng.uniform(-6, 0)
    Mn = np.array([[complex(U1[i, j].subs({a_: 1, b_: 0, c_: 0})) * a0 + complex(U1[i, j].subs({a_: 0, b_: 1, c_: 0})) * b0 + complex(U1[i, j].subs({a_: 0, b_: 0, c_: 1})) * c0 for j in range(3)] for i in range(3)]) if _ == 0 else None
    if _ == 0:
        Ba = [np.array(U1.subs({a_: x, b_: y, c_: z}).tolist(), dtype=float) for x, y, z in ((1, 0, 0), (0, 1, 0), (0, 0, 1))]
    sv = np.linalg.svd(a0 * Ba[0] + b0 * Ba[1] + c0 * Ba[2] + e0 * Sn, compute_uv=False)
    worst = min(worst, sv[1] / sv[0])
say(f'      scan (a guide, 200000 random amounts over six decades): the smallest middle/heaviest found: {worst:.4f} (bound 1/3)')
# the sign convention of the root vectors: M changes by signs of rows and columns, S_sum does not
wc = {}
pts = [(rng.normal(size=3) * 10 ** rng.uniform(-3, 3), 10 ** rng.uniform(-6, 0)) for _ in range(20000)]
for rs in itertools.product((1, -1), repeat=2):
    for cs3 in itertools.product((1, -1), repeat=3):
        R_, C_ = np.diag((1,) + rs), np.diag(cs3); w_ = 1.0; w3 = 1.0
        for (abc, e0) in pts:
            sv = np.linalg.svd(R_ @ (abc[0] * Ba[0] + abc[1] * Ba[1] + abc[2] * Ba[2]) @ C_ + e0 * Sn, compute_uv=False)
            w_ = min(w_, sv[1] / sv[0])
        wc[(rs, cs3)] = w_
say(f'      HOSTILE CHECK on the candidate itself: M is a table of brackets and changes by signs of rows and columns when root vectors change sign; S_sum does not. Over the 32 sign patterns (rows x columns, first row fixed), the smallest middle/heaviest found in a scan of 20000 amounts each: min {min(wc.values()):.4g}, max {max(wc.values()):.4g}; patterns with a value below 0.01: {sum(1 for t in wc.values() if t < 0.01)} of 32')
say('      so M + eps S_sum is not one table but a family: the bound 1/3 is for the patterns that keep M antisymmetric; the sum of a bracket table and a table of numbers needs a rule for the signs of the root vectors before it predicts anything.')
record('T4 with amounts (up = M + eps S_sum)', 'up: middle/heaviest >= 1/3 for all amounts (by hand; scan agrees)', f'measured m_c/m_t = {m["c"] / m["t"]:.3g}: a factor {1 / 3 / (m["c"] / m["t"]):.3g} below the bound', m['c'] / m['t'] >= 1 / 3 / 1.3)
# down: one-parameter curve
D0n, SDn = np.array((D0 / v_).tolist(), dtype=float), np.array(SD.tolist(), dtype=float)
E0n, SEn = np.array((E1s / v_).tolist(), dtype=float), np.array(SE.tolist(), dtype=float)
def closest(X0, Sx, names):
    tgt = np.log([m[names[0]] / m[names[2]], m[names[1]] / m[names[2]]]); best = (9e9, None, None)
    for t in np.concatenate([np.linspace(-20000, 20000, 400001), [0.0]]):
        sv = np.linalg.svd(t * X0 + Sx, compute_uv=False)
        if sv[2] <= 0: continue
        d = max(abs(np.log(sv[2] / sv[0]) - tgt[0]), abs(np.log(sv[1] / sv[0]) - tgt[1]))
        if d < best[0]: best = (d, t, (sv[2] / sv[0], sv[1] / sv[0]))
    return best
for kind, X0, Sx, names in (('down', D0n, SDn, DNS), ('lepton', E0n, SEn, LEP)):
    bd = closest(X0, Sx, names); ms = (m[names[0]] / m[names[2]], m[names[1]] / m[names[2]])
    record('T4 with amounts (v D0 + eps S_sum)', f'{kind}: the three masses lie on a one-parameter curve (v/eps)', f'closest approach over v/eps in [-20000, 20000] (a scan, the best case): ratios ({f3(bd[2][0])}, {f3(bd[2][1])}) at v/eps = {bd[1]:.2f}; measured ({f3(ms[0])}, {f3(ms[1])}); worst factor {np.exp(bd[0]):.3g}', np.exp(bd[0]) <= 1.3)
VERD.append(('T4 no amount', 'none (one common scale)', '0', 'all ratios fixed', 'EXCLUDED: no small ratio (and S_sum has an equal pair)'))
VERD.append(('T4 with amounts', 'a, b, c, eps; v', '5', 'up: none, but middle/heaviest >= 1/3; down: 1', 'EXCLUDED: the up bound against m_c/m_t; down and lepton: see the scan'))
say(f'  [{time.time() - T0:.0f} s]')

# ================================================================== 5. amounts: only where something survives
say('\n=== 5. Amounts from the measured masses ===')
say('  No table survives whole (see the verdicts). The one part that passes is class C\'s quark masses with FREE amounts for the up and the down terms. For that part only, and said plainly: this is a FIT (three masses, three amounts each: no residual on the quarks; the residual is on the leptons, which the table sets equal to the down type, and on the mixing).')
fits = []
for ub in UPS:
    o = sorted([x for x in UPS if x != ub], key=lambda x: -m[x]); Aup, Bup, vup = m[o[0]] - m[o[1]], m[ub], (2 * m[o[0]] * m[o[1]]) ** 0.5
    for dA, dB in (('d', 's'), ('s', 'd')):
        Ad, Bd = m[dA], m[dB]; vd = (2 * (m['b'] ** 2 - Ad ** 2 - Bd ** 2)) ** 0.5
        mu_, md_, V = Vnum(Aup, Bup, vup, Ad, Bd, vd)
        # order rows/cols by mass
        dev = [[fac(V[i, j], VMEAS[i, j]) if V[i, j] > 1e-12 else float('inf') for j in range(3)] for i in range(3)]
        nin = sum(1 for i in range(3) for j in range(3) if dev[i][j] <= 1.3)
        fits.append((nin, ub, dA, dB, (Aup, Bup, vup), (Ad, Bd, vd), mu_, md_, V))
        say(f'  up: B_u = m_{ub} = {Bup:.5g}, A_u = m_{o[0]} - m_{o[1]} = {Aup:.6g}, v_u = sqrt(2 m_{o[0]} m_{o[1]}) = {vup:.5g} MeV   (ratios A_u : B_u : v_u = 1 : {Bup / Aup:.3g} : {vup / Aup:.3g})')
        say(f'     down: A = m_{dA} = {Ad:.4g}, B = m_{dB} = {Bd:.4g}, v = sqrt(2(m_b^2 - m_s^2 - m_d^2)) = {vd:.5g} MeV   (v/m_b = {vd / m["b"]:.5f}; A : B : v = 1 : {Bd / Ad:.3g} : {vd / Ad:.4g});  v_u/v = {vup / vd:.4g}, A_u/A = {Aup / Ad:.4g}, B_u/B = {Bup / Bd:.4g}')
        thu = np.arctan((m[o[1]] / m[o[0]]) ** 0.5); thd = np.arctan(Ad / (m['b'] ** 2 - Ad ** 2 - Bd ** 2) ** 0.5); k1, k2 = o[1] + 'b', o[0] + dB
        say(f'     the one angle: arctan sqrt(m_{o[1]}/m_{o[0]}) = {thu:.5f}, arctan(m_{dA}/sqrt(m_b^2 - m_s^2 - m_d^2)) = {thd:.5f}; sin(sum) = {np.sin(thu + thd):.5f}, sin(difference) = {abs(np.sin(thu - thd)):.5f}; it sits at |V_{k1}| and |V_{k2}|: measured {VM[k1]}, {VM[k2]}: factors off {fac(np.sin(thu + thd), VM[k1]):.3g}, {fac(np.sin(thu + thd), VM[k2]):.3g}; the unmixed generation pairs {ub} with {dA}: |V_{ub}{dA}| = 1 against the measured {VM[ub + dA]}')
        say(f'     check: up masses {[f3(t) for t in mu_]}, down masses {[f3(t) for t in md_]};  |V| (rows up by rising mass, columns down by rising mass) = {[[round(float(t), 4) for t in row] for row in V]};  elements within 1.3 of the measured: {nin} of 9')
say('  residual on what was NOT used: leptons = down masses: m_e/m_d = %.3g, m_mu/m_s = %.3g, m_tau/m_b = %.3g (a quark against a lepton, scale-dependent); in ratios within a kind (stable): (d/s)/(e/mu) = %.3g, (s/b)/(mu/tau) = %.3g' % (m['e'] / m['d'], m['mu'] / m['s'], m['tau'] / m['b'], m['d'] / m['s'] / (m['e'] / m['mu']), m['s'] / m['b'] / (m['mu'] / m['tau'])))
bf = max(fits, key=lambda t: t[0])
say(f'  mixing residual: best of the 6 assignments has {bf[0]} of 9 elements of |V| within 1.3 (B_u = m_{bf[1]}, A = m_{bf[2]}).')
say('  the amounts if fitted to the leptons instead (down term): A, B = m_e, m_mu (either order), v = sqrt(2(m_tau^2 - m_mu^2 - m_e^2)) = %.5g MeV, v/m_tau = %.5f' % ((2 * (m['tau'] ** 2 - m['mu'] ** 2 - m['e'] ** 2)) ** 0.5, (2 * (m['tau'] ** 2 - m['mu'] ** 2 - m['e'] ** 2)) ** 0.5 / m['tau']))

# ================================================================== summary
say('\n=== Relations and tests ===')
for tab, text, res, pf in REL: say(f'  [{pf}] {tab}: {text}  ||  {res}')
say('\n=== Verdicts ===')
say('  table | amounts the masses see | number (tied / free) | relations | verdict')
for row in VERD: say('  ' + ' | '.join(row))
say(f'  [{time.time() - T0:.0f} s]')
open(os.path.join(HERE, 'out.txt'), 'w').write('\n'.join(LOG) + '\n')
json.dump({'relations': REL, 'verdicts': VERD, 'measured': {k: list(v) for k, v in MEAS.items()}, 'ckm': VM}, open(os.path.join(HERE, 'results.json'), 'w'), indent=1)
