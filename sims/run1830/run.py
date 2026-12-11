"""Run 1830: reading A ("the full move": forces = the tick's clocks, generations = places on the ring of five) as a scorecard.
Exact where integer/Fraction; spectra of random backgrounds in floats (marked)."""
import sys, os, json, ast, itertools, random
from fractions import Fraction as F
from collections import Counter, defaultdict
import numpy as np
sys.path.insert(0, '<local-path>'); sys.path.insert(0, '<local-path>')
import lib_hinge as lh
HERE = os.path.dirname(os.path.abspath(__file__))
FR = json.load(open('<local-path>'))['project']
RB = json.load(open('<local-path>'))['B']['project']
Wm = np.array(FR['Wm'], dtype=np.int64)
LAB = FR['labels']
RT = [tuple(l['root']) for l in LAB]; IDX = {r: i for i, r in enumerate(RT)}
for l in LAB:
    l['tlp'] = ast.literal_eval(l['tl']) if l['tl'] != 'None' else None
    for k in ('Y', 'T3', 'Q'): l[k] = F(l[k])
    l['yF'] = [F(v) for v in l['y']]; l['ypF'] = [F(v) for v in l['yp']]
    l['wF'] = tuple(F(v) for v in l['w'])
RES = {}
def W_of(i): return IDX[tuple(int(v) for v in Wm @ np.array(RT[i]))]
WP = [W_of(i) for i in range(240)]
NEG = [IDX[tuple(-v for v in RT[i])] for i in range(240)]
RES['W_commutes_with_minus1'] = all(WP[NEG[i]] == NEG[WP[i]] for i in range(240))
kinds = Counter(l['kind'] for l in LAB); RES['kinds'] = dict(kinds)

# ---------- 1. counting and chirality
MATK = ('Q', 'u^c', 'd^c', 'L', 'e^c')
mat = [i for i in range(240) if LAB[i]['kind'] in MATK]
mir = [NEG[i] for i in mat]
sing = [i for i in range(240) if LAB[i]['kind'] == 'nu^c/singlet']
RES['n_matter_particle_roots'] = len(mat); RES['n_singlet_roots'] = len(sing)
RES['singlets_closed_under_minus'] = all(NEG[i] in set(sing) for i in sing)
bykind = Counter(LAB[i]['kind'] for i in mat)
RES['matter_by_kind'] = dict(bykind)
RES['mirror_by_kind'] = dict(Counter(LAB[i]['kind'] for i in mir))
# chirality as multiplicity of reps (kind with colour/weak/Y) vs conjugates
rep = lambda l: (l['col'], l['wk'], l['Y'] if l['col'] in ('1', '3', '3b') else None)
cnt = Counter((LAB[i]['col'], LAB[i]['wk'], LAB[i]['Y']) for i in range(240))
RES['rep_multiplicity_closed_under_conj'] = all(cnt[(c, w, y)] == cnt[({'3': '3b', '3b': '3'}.get(c, c), w, -y)] for (c, w, y) in cnt)
# anomalies of the 100 non-singlet matter roots taken as 100 Weyl fermions, per Cartan charges (exact)
def anom(S):
    out = {}
    out['sum_Y'] = str(sum(LAB[i]['Y'] for i in S)); out['sum_Y3'] = str(sum(LAB[i]['Y'] ** 3 for i in S))
    # SU(2)^2 Y : weak doublets count T3^2 ; SU(3)^2 Y: colour triplets (index 1/2): count by dimension
    out['SU2sq_Y'] = str(sum(LAB[i]['Y'] for i in S if LAB[i]['wk'] == '2') / 2)  # index 1/2 per doublet, times 1 per state pair: sum Y over doublet members /2
    out['SU3sq_Y'] = str(sum(LAB[i]['Y'] for i in S if LAB[i]['col'] in ('3', '3b')) / 3 / 2 * 3 / 3)
    out['SU3sq_Y_triplet_states_sumY_over3'] = str(sum(LAB[i]['Y'] for i in S if LAB[i]['col'] in ('3', '3b')) / 3)
    out['SU3_cubed'] = sum((1 if LAB[i]['col'] == '3' else -1) for i in S if LAB[i]['col'] in ('3', '3b')) // 3
    return out
RES['anomaly_matter_half_100'] = anom(mat)
RES['anomaly_matter_plus_mirror_200'] = anom(mat + mir)
RES['anomaly_all_240'] = anom(list(range(240)))
# per one ten and per one five-bar
# (still, ring) type of the 200 non-A4 roots: still part type from y, ring part type from yp
def ptype(v):
    nz = [x for x in v]; s = sorted(nz)
    # c-coordinates y = <alpha, c_i>: single object +-: values (4/5,-1/5x4) or (-4/5,1/5x4); pair: (3/5,3/5,-2/5x3) etc.
    if all(x == 0 for x in v): return '0'
    if sorted(v) == sorted([F(4, 5)] + [F(-1, 5)] * 4): return '5'
    if sorted(v) == sorted([F(-4, 5)] + [F(1, 5)] * 4): return '5bar'
    if sorted(v) == sorted([F(3, 5)] * 2 + [F(-2, 5)] * 3): return '10'
    if sorted(v) == sorted([F(-3, 5)] * 2 + [F(2, 5)] * 3): return '10bar'
    return 'root/other'
tt = Counter((ptype(LAB[i]['yF']), ptype(LAB[i]['ypF']), LAB[i]['kind']) for i in range(240))
RES['still_ring_types_by_kind'] = {str(k): v for k, v in sorted(tt.items())}
# sixteens (k,j): ten at j, five-bar at pair {j,k}, singlet root: object-pair (j,k) read from tl 'r'
def tl(i): return LAB[i]['tlp']
tens = defaultdict(list); fives = defaultdict(list); sings = defaultdict(list)
for i in mat:
    t = tl(i); k = LAB[i]['kind']
    if k in ('Q', 'u^c', 'e^c'): tens[t[1]].append(i)
    else: fives[tuple(sorted(t[1]))].append(i)
for i in sing:
    t = tl(i); sings[(t[1], t[2])].append(i)
RES['n_tens_objects'] = len(tens); RES['ten_states_each'] = sorted({len(v) for v in tens.values()})
RES['n_fivebar_pairs'] = len(fives); RES['fivebar_states_each'] = sorted({len(v) for v in fives.values()})
RES['n_singlet_ordered'] = len(sings)
sixteens = {}
for k in range(5):
    for j in range(5):
        if j != k:
            sixteens[(k, j)] = tens[j] + fives[tuple(sorted((j, k)))] + sings[(j, k)]
RES['sixteens_all_16_roots'] = all(len(v) == 16 for v in sixteens.values())
RES['sixteen_content'] = dict(Counter(LAB[i]['kind'] for i in sixteens[(0, 1)]))
RES['sixteens_contents_equal'] = len({tuple(sorted(Counter(LAB[i]['kind'] for i in v).items())) for v in sixteens.values()}) == 1
RES['union_size'] = len({i for v in sixteens.values() for i in v})
# the tick on tl: shift by +1?
def shift_ok():
    sh = Counter()
    for i in range(240):
        a, b = tl(i), tl(WP[i])
        if a is None or b is None:
            sh['none' if a is None and b is None else 'mismatch'] += 1; continue
        if a[0] != b[0]: sh['kindchange'] += 1; continue
        def sh1(x): return (x + 1) % 5
        if a[0] == '1': sh['ok' if (b[1] == sh1(a[1]) and b[2] == a[2]) else 'bad'] += 1
        elif a[0] == '2': sh['ok' if (tuple(sorted(map(sh1, a[1]))) == tuple(sorted(b[1])) and b[2] == a[2]) else 'bad'] += 1
        else: sh['ok' if (b[1] == sh1(a[1]) and b[2] == sh1(a[2])) else 'bad'] += 1
    return dict(sh)
RES['tick_shifts_ring_label_by_plus1'] = shift_ok()
# tick on sixteens: (k,j) -> (k+1,j+1)?
S16 = {frozenset(v): kj for kj, v in sixteens.items()}
ok = 0; tot = 0
for kj, v in sixteens.items():
    img = frozenset(WP[i] for i in v); tot += 1
    if S16.get(img) == ((kj[0] + 1) % 5, (kj[1] + 1) % 5): ok += 1
RES['tick_sends_kj_to_k1_j1'] = [ok, tot]
# does the tick tell a root from its opposite: act on matter and mirror alike? (linear part commutes with -1: above)
# translation part: b -> -b. Y'(r) = f/6 flips with r -> -r; the tick's fixed vector is b, -1 maps b to -b (by hand: the affine tick's translation by -b is reversed)
# matter/mirror per kind equal numbers
RES['chiral_counts_equal'] = RES['matter_by_kind'] == {k: v for k, v in RES['mirror_by_kind'].items() if k in MATK} or None
# ---------- 2. three out of five: every ring-label set, exact
ring = {}
ring['sixteens_ring_distance_of_j_from_k'] = dict(Counter(min((j - k) % 5, (k - j) % 5) for (k, j) in sixteens))
ring['sixteens_forward_distance_j_minus_k'] = dict(Counter((j - k) % 5 for (k, j) in sixteens))
ring['phase_left_out_object_at_tick_t'] = [(t, t % 5) for t in range(6)]
nodes = {int(k): v for k, v in RB['nodes_1_8_labels'].items()}
ring['node_turning_labels'] = {k: v['tl'] for k, v in nodes.items()}
ring['theta'] = RB['theta']['tl']; ring['alpha7'] = RB['alpha7_alpha8_labels']['alpha7']['tl']; ring['alpha8'] = RB['alpha7_alpha8_labels']['alpha8']['tl']
ring['beta_k'] = {k: (v['kind'], v['tl'], v['f']) for k, v in RB['beta_k'].items()}
ring['stack_root_X'] = RB.get('X_label_part_tau3_minus_tau4', {}).get('tl')
def objs(t):
    t = ast.literal_eval(t) if isinstance(t, str) else t
    if t is None: return set()
    if t[0] == '1': return {t[1]}
    if t[0] == '2': return set(t[1])
    return {t[1], t[2]}
ring['objects_touched_by_beta_1_2_3'] = sorted(set().union(*[objs(v['tl']) for v in RB['beta_k'].values()]))
ring['objects_by_beta'] = {k: sorted(objs(v['tl'])) for k, v in RB['beta_k'].items()}
ring['objects_touched_by_nodes_5_to_8_and_theta'] = sorted(set().union(*[objs(nodes[k]['tl']) for k in (5, 6, 7, 8)], objs(RB['theta']['tl'])))
ring['objects_by_node'] = {k: sorted(objs(v['tl'])) for k, v in nodes.items()}
# seats: turning part coefficients = yp (exact), ring objects with nonzero coefficient
ring['seat_turning_coefficients_on_c_prime'] = {s: v['yp'] for s, v in RB['seats'].items()}
ring['seat_objects_nonzero'] = {s: [a for a, x in enumerate(v['yp']) if F(x) != 0] for s, v in RB['seats'].items()}
ring['seat_still_coefficients'] = {s: v['y'] for s, v in RB['seats'].items()}
# decomposition: E1 = (c'0 + c'4)/2, E2 = (c'4 - c'0)/2, E3 = -(c'0+c'4)/2 check by formula coefficients -> yp
def yp_of(coef):  # v = sum coef_a c'_a ; <v, c'_b> = coef_b - sum(coef)/5
    s = sum(coef); return [c - s / 5 for c in coef]
chk = {'E1': yp_of([F(1, 2), 0, 0, 0, F(1, 2)]), 'E2': yp_of([F(-1, 2), 0, 0, 0, F(1, 2)]), 'E3': yp_of([F(-1, 2), 0, 0, 0, F(-1, 2)])}
ring['seat_decomposition_check'] = {k: [str(x) for x in v] == RB['seats'][k]['yp'] for k, v in chk.items()}
# ring adjacency: tick sends object a to a+1, so objects 4 and 0 are neighbours
# the 4 copies for k: distances
RES['three_of_five'] = ring
# the 12 pair-sum Higgs roots at objects: tau'_a coordinates; and which sixteens contain a given root: counts
RES['tens_in_sixteens'] = dict(Counter(sum(i in v for v in sixteens.values()) for i in mat if LAB[i]['kind'] in ('Q', 'u^c', 'e^c')))
RES['fivebars_in_sixteens'] = dict(Counter(sum(i in v for v in sixteens.values()) for i in mat if LAB[i]['kind'] in ('d^c', 'L')))
RES['singlets_in_sixteens'] = dict(Counter(sum(i in v for v in sixteens.values()) for i in sing))
# a ring structure that picks 3 of 5 given k: the set j!=k has four objects; stabiliser of k in the ring (Z5 rotations fix none; dihedral reflection about k): 2+2 by distance
RES['ring_group_note'] = 'Z5 rotations; reflection about k swaps distance-1 pair and distance-2 pair separately: 2+2, never 3+1 (by hand)'

# ---------- 3. masses from E8's bracket
HP = [i for i in range(240) if LAB[i]['kind'] == 'Lbar' and LAB[i]['Q'] == 0]   # Y' = +1/2 neutral
HM = [i for i in range(240) if LAB[i]['kind'] == 'L' and LAB[i]['Q'] == 0]      # Y' = -1/2 neutral
RES['n_higgs_shaped'] = [len(HP), len(HM)]
RES['higgs_pairs_plus'] = sorted(tuple(sorted(LAB[i]['tlp'][1])) for i in HP) == sorted(itertools.combinations(range(5), 2)) or sorted(LAB[i]['tlp'] for i in HP)[:3]
RES['higgs_plus_tl'] = sorted(str(LAB[i]['tlp']) for i in HP)
RES['higgs_minus_are_negatives'] = {NEG[i] for i in HP} == set(HM)
def Nij(h, m):
    s = lh.e8.add(RT[h], RT[m])
    if s not in lh.ROOT_SET: return 0, None
    return lh.bracket_N(RT[h], RT[m]), IDX[s]
def block(Hset, S, T, coef):
    Sx = {i: n for n, i in enumerate(S)}; Tx = {i: n for n, i in enumerate(T)}
    M = np.zeros((len(T), len(S)), dtype=complex); Smat = np.zeros((len(T), len(S), len(Hset)), dtype=int)
    for hn, h in enumerate(Hset):
        for m in S:
            n, t = Nij(h, m)
            if n != 0 and t in Tx:
                M[Tx[t], Sx[m]] += coef[hn] * n; Smat[Tx[t], Sx[m], hn] = n
    return M, Smat
def sel(kind, Q, colw=None):
    return [i for i in range(240) if LAB[i]['kind'] == kind and LAB[i]['Q'] == Q and (colw is None or LAB[i]['wF'] == colw)]
def key_tl(i): return str(LAB[i]['tlp'])
colours = sorted({LAB[i]['wF'] for i in range(240) if LAB[i]['kind'] == 'Q'})
col0 = colours[0]
def sv(M): return [round(float(x), 6) for x in np.linalg.svd(M, compute_uv=False)]
rng = np.random.default_rng(1830)
def spectra(Hset, S, T, label):
    out = {'shape': [len(T), len(S)]}
    # support: which Higgs roots give non-zero, number per entry
    _, Sm = block(Hset, S, T, np.ones(len(Hset)))
    out['entries_nonzero'] = int((np.abs(Sm).sum(axis=2) != 0).sum()); out['max_higgs_per_entry'] = int((np.abs(Sm) != 0).sum(axis=2).max())
    out['nonzero_per_column'] = sorted(Counter(int((np.abs(Sm)[:, c, :].sum(axis=1) != 0).sum()) for c in range(len(S))).items())
    out['nonzero_per_row'] = sorted(Counter(int((np.abs(Sm)[r, :, :].sum(axis=1) != 0).sum()) for r in range(len(T))).items())
    cases = {}
    cases['uniform'] = sv(block(Hset, S, T, np.ones(len(Hset)))[0])
    # single root: all equivalent by ring symmetry? do each and collect distinct spectra
    sing_ = set()
    for hn in range(len(Hset)):
        c = np.zeros(len(Hset)); c[hn] = 1; sing_.add(tuple(sv(block(Hset, S, T, c)[0])))
    cases['single_root_distinct_spectra'] = [list(s) for s in sing_]
    cases['generic_real'] = sv(block(Hset, S, T, rng.normal(size=len(Hset)))[0])
    cases['generic_complex'] = sv(block(Hset, S, T, rng.normal(size=len(Hset)) + 1j * rng.normal(size=len(Hset)))[0])
    out['spectra'] = cases
    return out, Sm
mass = {}
Se = sel('L', F(-1)); Te = sel('ebar', F(-1)); mass['lepton_5x10 (ebar <- L_{Q=-1} by H- = L neutral)'], Sm_e = spectra(HM, Se, Te, 'e')
mass['lepton_with_H+'] = spectra(HP, Se, Te, 'e+')[0]['entries_nonzero']
Tu = [i for i in range(240) if LAB[i]['kind'] == 'ubar(u)' and LAB[i]['wF'] is not None]
Su = [i for i in sel('Q', F(2, 3))]
mass['up_all_colours (H+)'] = spectra(HP, Su, Tu, 'u')[0]['entries_nonzero']; mass['up_all_colours (H-)'] = spectra(HM, Su, Tu, 'u-')[0]['entries_nonzero']
# per colour: Q up with colour weight col0 and ubar roots of the matching colour (ubar colour = same weight w)
def per_colour(S, T, c):
    return [i for i in S if LAB[i]['wF'] == c], T
Su0 = [i for i in Su if LAB[i]['wF'] == col0]
Tu0 = [i for i in Tu]
# which targets are reached from Su0 by H+:
reach = set()
for h in HP:
    for m in Su0:
        n, t = Nij(h, m)
        if n and t is not None and LAB[t]['kind'] == 'ubar(u)': reach.add(t)
Tu0 = sorted(reach)
mass['up_one_colour (H+): Q(Q=2/3) -> ubar'], Sm_u = spectra(HP, Su0, Tu0, 'u0')
Sd = sel('Q', F(-1, 3)); Sd0 = [i for i in Sd if LAB[i]['wF'] == col0]
Td = [i for i in range(240) if LAB[i]['kind'] == 'dbar']
reach = set()
for h in HM:
    for m in Sd0:
        n, t = Nij(h, m)
        if n and t is not None and LAB[t]['kind'] == 'dbar': reach.add(t)
Td0 = sorted(reach)
mass['down_one_colour (H-): Q(Q=-1/3) -> dbar'], Sm_d = spectra(HM, Sd0, Td0, 'd0')
mass['down_with_H+ entries'] = spectra(HP, Sd0, Td, 'dH+')[0]['entries_nonzero']
# colour blocks identical?
def blk_cols(S, Hs, kind_t):
    res = []
    for c in colours:
        Sc = [i for i in S if LAB[i]['wF'] == c]
        reach = set()
        for h in Hs:
            for m in Sc:
                n, t = Nij(h, m)
                if n and t is not None and LAB[t]['kind'] == kind_t: reach.add(t)
        coef = np.arange(1, 11)
        res.append(tuple(sv(block(Hs, Sc, sorted(reach), coef)[0])))
    return res
mass['up_three_colours_same_spectrum'] = len(set(blk_cols(Su, HP, 'ubar(u)'))) == 1
mass['down_three_colours_same_spectrum'] = len(set(blk_cols(Sd, HM, 'dbar'))) == 1
# structure: row/col ring objects, sign pattern for up (5x5): M[e,b] = N*h_{be}; test s_eb*s_be
objU = lambda i: LAB[i]['tlp'][1]
Sl = sorted(Su0, key=objU); Tl = sorted(Tu0, key=objU)
Mu, Smu = block(HP, Sl, Tl, np.ones(10))
hk = [str(LAB[h]['tlp']) for h in HP]
prod = {}
for r in range(5):
    for c in range(5):
        v = Smu[r, c]; nzv = [(hk[n], int(v[n])) for n in range(10) if v[n]]
        if nzv: prod[(c, r)] = nzv                                        # (source object, target object): [(higgs pair, N)]
mass['up_5x5_entries (source object, target object): [(Higgs tl, N)]'] = {str(k): v for k, v in prod.items()}
# invariants of up matrix: diag zero?; s_ab * s_ba
sgn = {}
for (c, r), v in prod.items():
    sgn[(c, r)] = v[0][1]
mass['up_diag_zero'] = all(c != r for (c, r) in prod)
mass['up_pair_sign_products_s_ab_s_ba'] = dict(Counter(sgn[(a, b)] * sgn[(b, a)] for (a, b) in sgn if a < b and (b, a) in sgn))
# is each row/col object index set equal ( source objects 5, target objects 5 )
mass['up_source_target_objects'] = [sorted({LAB[i]['tlp'][1] for i in Sl}), sorted({LAB[i]['tlp'][1] for i in Tl}), sorted({LAB[i]['tlp'][2] for i in Sl}), sorted({LAB[i]['tlp'][2] for i in Tl})]
# gauge invariance of skew/sym: check M = D1 A D2 with A skew: singular values come in equal pairs (test with random complex and real)
def pair_test(M):
    s = np.linalg.svd(M, compute_uv=False); return [round(float(x), 6) for x in s]
# Hermitian background: H+ coefficient c, H- coefficient conj(c)
cc = rng.normal(size=10) + 1j * rng.normal(size=10)
Mu_h = block(HP, Sl, Tl, cc)[0]
Sdl = sorted(Sd0, key=objU)
Tdl = sorted(Td0, key=lambda i: str(LAB[i]['tlp']))
# H- coefficient on the root -h
negmap = {NEG[h]: n for n, h in enumerate(HP)}
cm = np.array([np.conj(cc[negmap[h]]) for h in HM])
Md_h = block(HM, Sdl, Tdl, cm)[0]
Ml_h = block(HM, sorted(Se, key=lambda i: str(LAB[i]['tlp'])), sorted(Te, key=lambda i: LAB[i]['tlp'][1]), cm)[0]
mass['hermitian_background_up_5x5'] = pair_test(Mu_h)
mass['hermitian_background_down_10x5'] = pair_test(Md_h)
mass['hermitian_background_lepton_5x10'] = pair_test(Ml_h)
# up vs down/lepton relation from the same h: up uses c_p on h; lepton uses conj on -h
Ml_same = block(HM, sorted(Se, key=lambda i: str(LAB[i]['tlp'])), sorted(Te, key=lambda i: LAB[i]['tlp'][1]), np.array([cc[negmap[h]] for h in HM]))[0]
mass['lepton_same_c_not_conj_spectrum'] = pair_test(Ml_same)
# the lepton and down matrices: pair {b,c} x object a nonzero iff a not in {b,c}: entries per Higgs-complement
supp = {}
Mlep, Sml = block(HM, sorted(Se, key=lambda i: str(LAB[i]['tlp'])), sorted(Te, key=lambda i: LAB[i]['tlp'][1]), np.ones(10))
cols = sorted(Se, key=lambda i: str(LAB[i]['tlp'])); rows = sorted(Te, key=lambda i: LAB[i]['tlp'][1])
bad = 0
for r in range(5):
    for c in range(10):
        a = LAB[rows[r]]['tlp'][1]; pr = set(LAB[cols[c]]['tlp'][1])
        hs = [n for n in range(10) if Sml[r, c, n]]
        if hs:
            hp = set(LAB[HM[hs[0]]]['tlp'][1])
            if not (a not in pr and hp == set(range(5)) - pr - {a}): bad += 1
mass['lepton_entry_rule_a_notin_pair_and_higgs_is_complement_violations'] = bad
mass['lepton_rank_uniform'] = int(np.linalg.matrix_rank(Mlep)); mass['lepton_massless_left_states'] = 10 - int(np.linalg.matrix_rank(block(HM, cols, rows, rng.normal(size=10))[0]))
# distinct nonzero masses for generic coefficients and for ring-symmetric
for nm_, M in (('lepton', Ml_h), ('down', Md_h), ('up', Mu_h)):
    s = np.linalg.svd(M, compute_uv=False); nz = [x for x in s if x > 1e-9]
    mass['distinct_nonzero_generic_hermitian_' + nm_] = [len(nz), len({round(x, 6) for x in nz}), len(s) - len(nz)]
# real generic up: skew?
mass['up_generic_real_spectrum'] = pair_test(block(HP, Sl, Tl, rng.normal(size=10))[0])
# Pfaffian-type test: is some D1,D2 sign gauge with M skew? M_ab = s_ab h_ab (h symmetric in labels, since Higgs at unordered pair {a,b}): compute exact matrix with integer sign pattern
S5 = np.zeros((5, 5), dtype=int)
for (c, r), v in prod.items(): S5[LAB[Tl[0]]['tlp'][1] * 0 + r, c] = v[0][1]
mass['up_sign_matrix_rows_target_cols_source'] = S5.tolist()
ev = np.linalg.eigvals(S5.astype(float))
mass['up_uniform_sign_matrix_singular'] = [round(float(x), 6) for x in np.linalg.svd(S5.astype(float), compute_uv=False)]
RES['mass'] = mass

# ---------- 4. what the tick keeps
tk = {}
def kept(fn, power):
    P = list(range(240))
    for _ in range(power): P = [WP[x] for x in P]
    return sum(fn(i) == fn(P[i]) for i in range(240))
fns = {'f(=6Y)': lambda i: LAB[i]['f'], 'colour_weights': lambda i: LAB[i]['wF'], 'T3': lambda i: LAB[i]['T3'], 'Q': lambda i: LAB[i]['Q'], 'colour_dim': lambda i: LAB[i]['col'],
       'weak_dim': lambda i: LAB[i]['wk'], '|T3|': lambda i: abs(LAB[i]['T3']), 'ring_label': lambda i: LAB[i]['tl'], 'kind': lambda i: LAB[i]['kind']}
tk['kept_of_240_by_power'] = {n: [kept(fn, p) for p in (1, 2, 3, 5, 6, 10, 15, 30)] for n, fn in fns.items()}
tk['powers'] = [1, 2, 3, 5, 6, 10, 15, 30]
# orbit lengths
def olen(i):
    n, x = 1, WP[i]
    while x != i: x = WP[x]; n += 1
    return n
tk['orbit_length_hist'] = dict(Counter(olen(i) for i in range(240)))
tk['orbit_length_by_kind'] = {k: dict(Counter(olen(i) for i in range(240) if LAB[i]['kind'] == k)) for k in kinds}
# first power at which label is kept for all roots
def first_all(fn):
    for p in range(1, 31):
        P = list(range(240))
        for _ in range(p): P = [WP[x] for x in P]
        if all(fn(i) == fn(P[i]) for i in range(240)): return p
tk['first_power_label_kept_for_all'] = {n: first_all(fn) for n, fn in fns.items()}
# linear functionals kept: fixed space of W^T on the 8-dim lattice: rank of (W - 1)
import sympy as sp
tk['dim_fixed_space_of_W'] = 8 - sp.Matrix(Wm.tolist()).subs({}).rank() if False else int(8 - np.linalg.matrix_rank(Wm - np.eye(8, dtype=np.int64)))
# the electron orbit: L with Q=-1
e_r = [i for i in range(240) if LAB[i]['kind'] == 'L' and LAB[i]['Q'] == -1][0]
orb = [e_r]
while WP[orb[-1]] != e_r: orb.append(WP[orb[-1]])
tk['electron_orbit_len'] = len(orb); tk['electron_orbit_Q'] = [str(LAB[i]['Q']) for i in orb]; tk['electron_orbit_T3'] = [str(LAB[i]['T3']) for i in orb]; tk['electron_orbit_tl'] = [LAB[i]['tl'] for i in orb]
n = len(orb)
Ws = np.zeros((n, n), dtype=complex)
for t in range(n): Ws[(t + 1) % n, t] = 1
Qd = np.diag([float(LAB[i]['Q']) for i in orb]); Td3 = np.diag([float(LAB[i]['T3']) for i in orb])
ev_, V = np.linalg.eig(Ws)
res = []
for m in range(n):
    v = np.array([np.exp(-2j * np.pi * m * t / n) for t in range(n)]) / np.sqrt(n)        # W v = exp(2 pi i m/n) v
    assert np.allclose(Ws @ v, np.exp(2j * np.pi * m / n) * v)
    qe = float(np.real(v.conj() @ Qd @ v)); qv = float(np.real(v.conj() @ Qd @ Qd @ v) - qe ** 2)
    res.append(dict(m=m, phase_over_2pi=str(F(m, n)), ring_momentum_mod5=m % 5, weak_parity=m % 2, Q_expect=round(qe, 6), Q_var=round(qv, 6), T3_expect=round(float(np.real(v.conj() @ Td3 @ v)), 6), electron_prob=round(float(abs(v[[t for t in range(n) if LAB[orb[t]]['Q'] == -1]]).__pow__(2).sum()), 6)))
tk['electron_orbit_eigenstates'] = res
# does an eigenvector have definite Q? Q W != W Q:
tk['Q_commutes_with_W_on_orbit'] = bool(np.allclose(Qd @ Ws, Ws @ Qd)); tk['Q_commutes_with_W^2'] = bool(np.allclose(Qd @ Ws @ Ws, Ws @ Ws @ Qd))
# even/odd: W^2 eigenstates with definite Q? W^2 has two orbits of length 5 each of constant Q
tk['W2_orbits_Q'] = [sorted({str(LAB[orb[t]]['Q']) for t in range(s, n, 2)}) for s in (0, 1)]
RES['tick'] = tk

# ---------- 5. the second five
dk = {}
car = [i for i in range(240) if LAB[i]['tlp'] is not None and LAB[i]['tlp'][0] == 'r']
dk['carrier_roots'] = len(car); dk['carriers_equal_singlet_kind'] = set(car) == set(sing)
dk['all_labels_zero'] = all(LAB[i]['f'] == 0 and LAB[i]['Q'] == 0 and LAB[i]['col'] == '1' and LAB[i]['wk'] == '1' for i in car)
dk['roots_with_zero_still_part'] = sum(all(v == 0 for v in LAB[i]['yF']) for i in range(240))
orbs = []; seen = set()
for i in car:
    if i in seen: continue
    o = [i]
    while WP[o[-1]] != i: o.append(WP[o[-1]])
    seen.update(o); orbs.append(len(o))
dk['tick_orbits_on_carriers'] = orbs
# carriers move ring labels but not force labels: for each carrier c_ab = c'_a - c'_b and each matter root m with m + c a root: kind preserved? counts
move = Counter(); tot = 0
for c in car:
    for m in mat:
        s = lh.e8.add(RT[c], RT[m])
        if s in lh.ROOT_SET:
            j = IDX[s]; tot += 1
            move[(LAB[m]['kind'] == LAB[j]['kind'], LAB[m]['Q'] == LAB[j]['Q'] and LAB[m]['wF'] == LAB[j]['wF'] and LAB[m]['f'] == LAB[j]['f'])] += 1
dk['carrier_acting_on_matter_pairs'] = tot; dk['kind_and_all_force_labels_kept'] = {str(k): v for k, v in move.items()}
# which ring label changes: tens at object b -> object a (carrier (a,b))
ch = Counter()
for c in car:
    for m in tens_all if False else [i for i in mat if LAB[i]['kind'] in ('Q', 'u^c', 'e^c')]:
        s = lh.e8.add(RT[c], RT[m])
        if s in lh.ROOT_SET:
            j = IDX[s]; ch[(LAB[m]['tlp'][1], LAB[j]['tlp'][1], LAB[c]['tlp'][1:])] += 1
dk['ten_at_b_to_ten_at_a_by_carrier_ab'] = {str(k): v for k, v in sorted(ch.items())[:12]}
dk['ten_move_n_distinct'] = len(ch)
dk['ten_move_consistent_with_a_to_b_rule'] = all(k[2] == (k[1], k[0]) or k[2] == (k[0], k[1]) for k in ch)
dk['carrier_pairs_connect_all_ordered_object_pairs'] = len({k[2] for k in ch}) == 20
RES['dark'] = dk
json.dump(RES, open(os.path.join(HERE, 'results.json'), 'w'), indent=1, default=str)
print(json.dumps(RES, indent=1, default=str)[:30000])

# ---------- extra checks on the mass spectra
ex = {}
rr = np.random.default_rng(7); rel = []
for _ in range(6):
    c = rr.normal(size=10) + 1j * rr.normal(size=10)
    cmv = np.array([np.conj(c[negmap[h]]) for h in HM])
    sl = np.linalg.svd(block(HM, cols, rows, cmv)[0], compute_uv=False)
    su = np.linalg.svd(block(HP, Sl, Tl, c)[0], compute_uv=False)
    tot = float((abs(c) ** 2).sum())
    rel.append(dict(lep=[round(float(x), 6) for x in sl], up=[round(float(x), 6) for x in su], sum_abs_c2=round(tot, 6), s0sq=round(float(sl[0] ** 2), 6), s1sq_plus_s2sq=round(float(sl[1] ** 2 + sl[3] ** 2), 6),
                    up_pairs_equal_lepton_pairs=bool(np.allclose(sorted(su[:4]), sorted(sl[1:])))))
ex['s0^2 = s1^2 + s2^2 = sum |c|^2 ; up (s1,s1,s2,s2,0) shares s1,s2 with lepton (s0,s1,s1,s2,s2)'] = rel
# skew gauge for the up 5x5 sign matrix: exists d1,d2 in {+-1}^5 with d1_r S[r,c] d2_c = -(d1_c S[c,r] d2_r)?
found = []
for d1 in itertools.product((1, -1), repeat=5):
    for d2 in itertools.product((1, -1), repeat=5):
        A = np.array([[d1[r] * S5[r, c] * d2[c] for c in range(5)] for r in range(5)])
        if (A == -A.T).all(): found.append((d1, d2))
ex['up_sign_matrix_skew_after_signs_D1_S_D2'] = len(found)
ex['up_sign_matrix_sym_after_signs'] = sum(1 for d1 in itertools.product((1, -1), repeat=5) for d2 in itertools.product((1, -1), repeat=5) if (np.array([[d1[r] * S5[r, c] * d2[c] for c in range(5)] for r in range(5)]) == np.array([[d1[r] * S5[r, c] * d2[c] for c in range(5)] for r in range(5)]).T).all())
# D1 = D2 only (same field redefinition on both sides)?
ex['up_skew_with_D1=D2'] = sum(1 for d1 in itertools.product((1, -1), repeat=5) if (np.array([[d1[r] * S5[r, c] * d1[c] for c in range(5)] for r in range(5)]) == -np.array([[d1[r] * S5[r, c] * d1[c] for c in range(5)] for r in range(5)]).T).all())
RES['mass_extra'] = ex
json.dump(RES, open(os.path.join(HERE, 'results.json'), 'w'), indent=1, default=str)
print(json.dumps(ex, indent=1, default=str))
