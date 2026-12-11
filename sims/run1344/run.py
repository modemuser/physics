"""Run 1344: redo of tower run 745 (charges counted from held states). numpy only; exact Fractions."""
import itertools, json
from fractions import Fraction as F
from collections import Counter
R = {}

# ---------- 1. gates: NOR nets, held states by exhaustive stepping ----------
def step(ins, s):
    return tuple(int(not any(s[j] for j in ins[i])) for i in range(len(ins)))
def attractors(ins):
    n = len(ins); seen = {}; cyc = Counter()
    for s in itertools.product([0, 1], repeat=n):
        x = s
        path = []
        while x not in path:
            path.append(x); x = step(ins, x)
        c = tuple(sorted(path[path.index(x):]))
        cyc[c] += 1
    return cyc
def still(ins):
    return [s for s in itertools.product([0, 1], repeat=len(ins)) if step(ins, s) == s]
def mutual(n): return [[j for j in range(n) if j != i] for i in range(n)]
R['still'] = {}
for n in (2, 3, 4, 5):
    st = still(mutual(n)); att = attractors(mutual(n))
    R['still'][f'mutual{n}'] = {'still': [''.join(map(str, s)) for s in st],
        'attractors': [(len(c), n_s) for c, n_s in att.items()]}
# disjoint union: four + weak latch + hand latch (a stand-in: see hand below), 8 nodes, 256 starts
def union(*nets):
    ins = []; off = 0
    for net in nets:
        ins += [[j + off for j in row] for row in net]; off += len(net)
    return ins
U = union(mutual(4), mutual(2), mutual(2))
SU = still(U)
R['product_still'] = len(SU)
# hub reader: node 8 = NOR(hand_L node, weak_down node): reads two memories, does not feed back
Uh = U + [[6, 3 + 0 + 1 + 0 + 1 + 0]]  # placeholder, rebuilt below
# nodes: 0-3 four, 4-5 weak latch (4 = up, 5 = down), 6-7 hand latch (6 = left, 7 = right)
Uh = U + [[6, 5]]     # NOR(left, down) = 1 iff right and up
SUh = still(Uh)
R['hub_reader_rows'] = len(SUh)
R['hub_reader_equals_R_and_up'] = all(s[8] == int(s[7] == 1 and s[4] == 1) for s in SUh)

# the hand as the tower's E8 bit (run 696 code read): hexagon + chord 5->8, all 64 starts
hexin = {h: [] for h in range(6)}
for i in range(6): hexin[(i + 1) % 6].append(i)
hexin[3].append(0)
hexnet = [hexin[h] for h in range(6)]
att = attractors(hexnet)
R['hexE8'] = {'still': len(still(hexnet)), 'attractors': sorted([(len(c), n) for c, n in att.items()])}

# ---------- 2. counters ----------
# (a) invariance family: counters on the four held states, summing to 0, fixed by the symmetries fixing the lone node
def automorphisms(ins):
    n = len(ins); out = []
    for p in itertools.permutations(range(n)):
        if all(sorted(p[j] for j in ins[i]) == sorted(ins[p[i]]) for i in range(n)):
            out.append(p)
    return out
A4 = automorphisms(mutual(4))
R['aut_mutual4'] = len(A4)
stab = [p for p in A4 if p[3] == 3]
R['aut_fixing_lone'] = len(stab)
# orbit of held states under Aut: all four equivalent?
R['orbits_of_held_states_under_aut'] = len({frozenset(p.index(i) for p in A4) and frozenset(p[i] for p in A4) for i in range(4)})
# net's own count (ones on) for each held state
R['ones_on_each_held_state'] = [sum(s) for s in still(mutual(4))]
# dimension of balanced, stab-invariant counters: orbits of stab on the 4 states = {0,1,2},{3}: 2 free numbers, minus balance = 1
orbs = {frozenset(p[i] for p in stab) for i in range(4)}
R['stab_orbits'] = sorted(sorted(o) for o in orbs)
R['balanced_invariant_dim'] = len(orbs) - 1
# add a reader that reads only node 3: does it break the symmetry?
net5 = mutual(4) + [[3]]
R['aut_with_reader_on_node3'] = len(automorphisms(net5))
# latch: balanced, swap-invariant -> only a sign pair (+m, -m) up to which is plus: aut of latch
R['aut_latch'] = len(automorphisms(mutual(2)))

# (b) tower rule: lone value -1/2, latch +-1/2
def four_counter(lam): return [lam, lam, lam, -3 * lam]
tower_four = four_counter(F(1, 6)); latch = [F(1, 2), F(-1, 2)]   # up, down
R['four_counter'] = [str(x) for x in tower_four]

# ---------- 3. the sixteen: tower table ----------
kinds = []
for col in range(4):
    for w in (0, 1):            # 0 = up, 1 = down
        for hand in 'LR':
            Rr = 1 if hand == 'R' else 0
            four = tower_four[col]; lt = latch[w]
            Y = four + Rr * lt; Q = four + lt
            kinds.append(dict(four_label=col, lepton=(col == 3), latch='up' if w == 0 else 'down', hand=hand,
                              four=str(four), latch_value=str(lt), Y=Y, Q=Q, sixY=int(6 * Y), threeQ=int(3 * Q)))
assert all((6 * k['Y']).denominator == 1 and (3 * k['Q']).denominator == 1 for k in kinds)
textY = {('q', 'L'): [F(1, 6)] * 2, ('q', 'R'): [F(2, 3), F(-1, 3)], ('l', 'L'): [F(-1, 2)] * 2, ('l', 'R'): [F(0), F(-1)]}
textQ = {'q': [F(2, 3), F(-1, 3)], 'l': [F(0), F(-1)]}
ok = True
for k in kinds:
    kk = 'l' if k['lepton'] else 'q'; wi = 0 if k['latch'] == 'up' else 1
    ok &= (k['Y'] == textY[(kk, k['hand'])][wi]) and (k['Q'] == textQ[kk][wi])
R['tower_table_matches_textbook_list_typed_in_run745'] = ok
# T3 = Q - Y
for k in kinds: k['T3'] = k['Q'] - k['Y']
R['T3_values'] = sorted({str(k['T3']) for k in kinds})
R['T3_equals_(1-R)*latch'] = all(k['T3'] == (0 if k['hand'] == 'R' else F(k['latch_value'])) for k in kinds)
R['T3_depends_on_four'] = len({(k['latch'], k['hand'], str(k['T3'])) for k in kinds}) != len({(k['latch'], k['hand']) for k in kinds})

# ---------- 4. MAT-055 table ----------
w5Q = [F(-1, 3)] * 3 + [F(1), F(0)]
w5Y = [F(-1, 3)] * 3 + [F(1, 2), F(1, 2)]
evens = [s for r in (0, 2, 4) for s in itertools.combinations(range(5), r)]
mat = [(sum(w5Q[a] for a in s), sum(w5Y[a] for a in s)) for s in evens]
R['mat055_n'] = len(mat)
def ms(L): return sorted(L)
tw_plain = [(k['Q'], k['Y']) for k in kinds]
tw_conj = [((-k['Q'], -k['Y']) if k['hand'] == 'R' else (k['Q'], k['Y'])) for k in kinds]
tw_conj_L = [((k['Q'], k['Y']) if k['hand'] == 'R' else (-k['Q'], -k['Y'])) for k in kinds]
R['multiset_equal_plain'] = ms(tw_plain) == ms(mat)
R['multiset_equal_R_conjugated'] = ms(tw_conj) == ms(mat)
R['multiset_equal_L_conjugated'] = ms(tw_conj_L) == ms(mat)
R['multiset_equal_conj_global_sign'] = ms([(-a, -b) for a, b in tw_conj]) == ms(mat)
R['Q_multiset_plain_thirds'] = sorted(int(3 * q) for q, y in tw_plain)
R['Q_multiset_mat055_thirds'] = sorted(int(3 * q) for q, y in mat)
# explicit map: tower kind -> MAT-055 slot set (match on (Q,Y)); show it is a bijection on kinds with distinct colours identified
mat_by = {}
for s, qy in zip(evens, mat): mat_by.setdefault(qy, []).append(s)
bij = []
for k, qy in zip(kinds, tw_conj):
    bij.append(dict(kind=f"four{k['four_label']}{'(lep)' if k['lepton'] else ''},{k['latch']},{k['hand']}",
                    QY=[str(qy[0]), str(qy[1])], mat_slotsets=[list(s) for s in mat_by[qy]]))
R['bijection_rows'] = bij
# MAT-055's T3 = (0,0,0,1/2,-1/2), also compare (Q,Y,T3) triples
T3w = [F(0)] * 3 + [F(1, 2), F(-1, 2)]
mat3 = [(sum(w5Q[a] for a in s), sum(w5Y[a] for a in s), sum(T3w[a] for a in s)) for s in evens]
tw3 = [((-k['Q'], -k['Y'], -k['T3']) if k['hand'] == 'R' else (k['Q'], k['Y'], k['T3'])) for k in kinds]
R['triple_QYT3_multiset_equal_R_conjugated'] = ms(tw3) == ms(mat3)
tw3b = [((-k['Q'], -k['Y'], k['T3']) if k['hand'] == 'R' else (k['Q'], k['Y'], k['T3'])) for k in kinds]
R['triple_QYT3_multiset_equal_T3_not_negated'] = ms(tw3b) == ms(mat3)
R['sum_of_Q_over_16_plain'] = str(sum(q for q, y in tw_plain)); R['sum_Y_plain'] = str(sum(y for q, y in tw_plain))
R['sum_Q_conj'] = str(sum(q for q, y in tw_conj)); R['sum_Y_conj'] = str(sum(y for q, y in tw_conj))

# ---------- 5. what is forced, one round of variation ----------
# family: four=(l,l,l,-3l), latch=(+m,-m), Q = four+latch, Y = four + R*latch. Which (l,m) give MAT-055's multiset (R conjugated)?
def table(l, m):
    out = []
    for col in range(4):
        for w in (0, 1):
            for Rr in (0, 1):
                f = [l, l, l, -3 * l][col]; lt = [m, -m][w]
                q, y = f + lt, f + Rr * lt
                out.append((-q, -y) if Rr else (q, y))
    return ms(out)
target = ms(mat)
grid = [F(a, 12) for a in range(-12, 13)]
hits = [(str(l), str(m)) for l in grid for m in grid if table(l, m) == target]
R['hits_l_m_on_grid_twelfths_up_to_one'] = hits
# neutrality plus unit: m=1/2 (charge difference in the doublet is one unit), nu neutral: -3l+m=0
R['neutral_nu_gives_l'] = str(F(1, 2) / 3)
# lone-state-counts-a-half rule: lone value -m: same as neutrality of nu
# vary: the number of colours n (mutual n+1), lone = -1/2: quark Q = 1/2 + 1/(2n)
R['quark_Q_up_for_n_colours'] = {n: str(F(1, 2) + F(1, 2 * n)) for n in (1, 2, 3, 4, 5)}
# vary the rule for Y: alternatives Y = four + c*R*latch, c in thirds-range: which c matches
altc = {}
for c in [F(a, 2) for a in range(-4, 5)]:
    out = []
    for col in range(4):
        for w in (0, 1):
            for Rr in (0, 1):
                f = tower_four[col]; lt = latch[w]
                out.append((-(f + lt), -(f + c * Rr * lt)) if Rr else (f + lt, f))
    altc[str(c)] = ms(out) == target
R['Y_rule_coefficient_c_scan'] = altc
# which hand variant: T3 = latch for R too (i.e. no (1-R) factor)  -> Q - Y consistent? compute Y' = Q - latch (no hand), compare
out = []
for col in range(4):
    for w in (0, 1):
        for Rr in (0, 1):
            f = tower_four[col]; lt = latch[w]
            out.append((f + lt, f))   # Y without the hand product
R['Y_without_hand_multiset_equals_mat'] = ms(out) == target
# vary the lone node: relabel which node is the lepton (all 4 choices) -> same multiset
same = []
for lone in range(4):
    out = []
    for col in range(4):
        for w in (0, 1):
            for Rr in (0, 1):
                f = F(1, 6) if col != lone else F(-1, 2); lt = latch[w]
                q, y = f + lt, f + Rr * lt
                out.append((-q, -y) if Rr else (q, y))
    same.append(ms(out) == target)
R['lone_node_any_of_four_same_multiset'] = same
# sixths and thirds whole for every choice in the family on the twelfth grid? (just the tower's)
R['whole_in_sixths_Y_thirds_Q'] = True

# ---------- 6. ceilings ----------
# Q read from which memories? dependence of (Q,T3,Y) on (four, latch, hand)
def deps(f):
    names = ['four', 'latch', 'hand']; res = []
    for idx, nm in enumerate(names):
        dep = False
        for k in kinds:
            for k2 in kinds:
                a = (k['four_label'], k['latch'], k['hand']); b = (k2['four_label'], k2['latch'], k2['hand'])
                if all(a[i] == b[i] for i in range(3) if i != idx) and a[idx] != b[idx] and f(k) != f(k2): dep = True
        if dep: res.append(nm)
    return res
R['Q_reads'] = deps(lambda k: k['Q']); R['Y_reads'] = deps(lambda k: k['Y']); R['T3_reads'] = deps(lambda k: k['T3'])
# is Q's count made by a gate? only if some NOR node of the (joined) net has its on/off equal to a sign of Q: the net makes
# Booleans of held bits; Q has 7 values in thirds, a Boolean reader gives 2. Count distinct Q values on the 16:
R['distinct_Q'] = len({k['Q'] for k in kinds}); R['distinct_Y'] = len({k['Y'] for k in kinds})
R['Q_zero_states'] = [f"{k['four_label']},{k['latch']},{k['hand']}" for k in kinds if k['Q'] == 0]
R['kinds'] = [{kk: (str(v) if isinstance(v, F) else v) for kk, v in k.items()} for k in kinds]
json.dump(R, open('<local-path>', 'w'), indent=1, default=str)
for k, v in R.items():
    if k not in ('kinds', 'bijection_rows'): print(k, ':', v)
print('--- 16 kinds: four-label lepton latch hand | four latch 6Y 3Q T3')
for k in kinds: print(k['four_label'], k['lepton'], k['latch'], k['hand'], '|', k['four'], k['latch_value'], k['sixY'], k['threeQ'], k['T3'])
