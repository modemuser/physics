"""Run 1267: NOR nets and their still states; the tower's memories; E8's first fair test (stage 3).

Machine: plain gates firing together each tick (engine.py). Every count is over ALL starts. No random numbers.
Usage: .venv/bin/python sims/run1267/run.py
"""
import json, os, sys, itertools, time
from fractions import Fraction
from collections import Counter, defaultdict

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, os.path.dirname(os.path.dirname(HERE)))
sys.path.insert(0, HERE)
from sims.params import var, variables_used
from physics.engine import Net, analyse, summary, is_kernel, thirds_anywhere, share_set

FLOOR_RING = var('FLOOR_RING')       # 3: the colour triangle
ROOF_RING = var('ROOF_RING')         # 8
E8_RANK = var('E8_RANK')             # 8
E8_CHORD_SKIP = var('E8_CHORD_SKIP') # 1
COLOUR_PAIR = var('COLOUR_PAIR')     # 2
MUTUAL_FOUR = var('MUTUAL_FOUR')     # 4
GENERATIONS = var('GENERATIONS')     # 3 (only to name the three phases)
ON_SHARE = var('ON_SHARE')           # 1/3 (the tower's, to compare)
SHARE_PRODUCT = var('SHARE_PRODUCT') # 2/9 (the tower's, to compare)

OUT = {}
F = Fraction


def ring(n, offset=0):
    """W1 ring: gate i reads gate i-1."""
    return [[offset + (i - 1) % n] for i in range(n)]


def from_arrows(n, arrows):
    ins = [[] for _ in range(n)]
    for u, v in arrows:
        ins[v].append(u)
    return ins


def undirected(n, edges):
    ins = [[] for _ in range(n)]
    for u, v in edges:
        ins[v].append(u); ins[u].append(v)
    return ins


# ---------------------------------------------------------------- Part A
def part_A():
    A = {}
    # A1: still states = kernels, checked on EVERY digraph on 1-3 nodes with self-loops and on 4 nodes without.
    checked = 0; bad = 0
    for n, loops in ((1, True), (2, True), (3, True), (4, False)):
        pairs = [(u, v) for u in range(n) for v in range(n) if loops or u != v]
        for mask in range(1 << len(pairs)):
            arrows = [p for k, p in enumerate(pairs) if mask >> k & 1]
            for kind in ('NOR', 'NAND'):
                net = Net(from_arrows(n, arrows), [kind] * n)
                T = net.table()
                full = (1 << n) - 1
                for s in range(1 << n):
                    fixed = T[s] == s
                    ker = is_kernel(net, s if kind == 'NOR' else full ^ s)
                    checked += 1
                    bad += fixed != ker
    A['A1_check'] = dict(what='still (NOR) <-> kernel; still (NAND) <-> complement is a kernel; every digraph on 1-3 nodes '
                              '(self-loops allowed) and on 4 nodes (no self-loops), both gate kinds, every state',
                         states_checked=checked, disagreements=bad)
    # A3 rings: one-input ring (W1) and both-neighbours ring: still-state counts
    one_way = {n: summary(analyse(Net(ring(n))))['n_still'] for n in range(2, 13)}
    both = {}
    for n in range(3, 17):
        net = Net(undirected(n, [(i, (i + 1) % n) for i in range(n)]))
        r = analyse(net)
        both[n] = dict(still=summary(r)['n_still'], periods=sorted({c['period'] for c in r['cycles']}))
    perrin = {0: 3, 1: 0, 2: 2}
    for k in range(3, 17):
        perrin[k] = perrin[k - 2] + perrin[k - 3]
    A['A3_rings'] = dict(one_way_still=one_way, both_neighbours=both,
                         perrin=[perrin[n] for n in range(3, 17)],
                         both_match_perrin=all(both[n]['still'] == perrin[n] for n in range(3, 17)))
    # Undirected (symmetric) NOR nets: periods only 1 or 2 (Goles-Olivos, textbook). Every graph on <= 5 nodes.
    per = Counter(); graphs = 0
    for n in range(1, 6):
        pairs = list(itertools.combinations(range(n), 2))
        for mask in range(1 << len(pairs)):
            edges = [p for k, p in enumerate(pairs) if mask >> k & 1]
            r = analyse(Net(undirected(n, edges)))
            graphs += 1
            for c in r['cycles']:
                per[c['period']] += 1
    A['A_symmetric_periods'] = dict(graphs=graphs, cycles_by_period=dict(per))
    # A2: E8's diagram, every orientation of its 7 edges: settles, within how many ticks
    e8 = [(1, 3), (3, 4), (2, 4), (4, 5), (5, 6), (6, 7), (7, 8)]
    e8 = [(u - 1, v - 1) for u, v in e8]
    worst = 0; still_counts = Counter(); thirds = 0
    for mask in range(1 << 7):
        arrows = [(u, v) if mask >> k & 1 else (v, u) for k, (u, v) in enumerate(e8)]
        r = analyse(Net(from_arrows(8, arrows)))
        s = summary(r)
        still_counts[(s['n_cycles'], s['n_still'])] += 1
        worst = max(worst, r['max_leadin'])
        thirds += thirds_anywhere(r)
    A['A2_E8_orientations'] = dict(orientations=128, cycles_and_still=str(dict(still_counts)),
                                   longest_leadin=worst, with_thirds=thirds)
    # run 743: the diagram closed roof to floor (a wire between node 8 and node 1), every orientation, both closings
    res = Counter(); thirds = 0; share_sets = Counter()
    for mask in range(1 << 8):
        arrows = [(u, v) if mask >> k & 1 else (v, u) for k, (u, v) in enumerate(e8 + [(7, 0)])]
        r = analyse(Net(from_arrows(8, arrows)))
        periods = tuple(sorted({c['period'] for c in r['cycles']}))
        res[periods] += 1
        thirds += thirds_anywhere(r)
        share_sets[tuple(str(x) for x in share_set(r))] += 1
    A['A2_run743_closed'] = dict(nets=256, period_sets=str(dict(res)), with_thirds=thirds,
                                 share_sets=str(dict(share_sets)))
    # same, both-ways wiring (each node reads its neighbours), open and closed
    for name, edges in (('open', e8), ('closed', e8 + [(7, 0)])):
        r = analyse(Net(undirected(8, edges)))
        A['A2_E8_both_ways_' + name] = summary(r)
        A['A2_E8_both_ways_' + name].pop('cycles')
        A['A2_E8_both_ways_' + name]['shares'] = [str(x) for x in share_set(r)]
    # the mutual three and four, the latch
    for name, n in (('latch', 2), ('mutual_three', 3), ('mutual_four', 4), ('mutual_five', 5)):
        ins = [[u for u in range(n) if u != v] for v in range(n)]
        A[name] = summary(analyse(Net(ins)), keep_states=True)
    return A


# ---------------------------------------------------------------- smallest net with a third
def smallest_third():
    found = {}
    for n in (1, 2, 3):
        pairs = [(u, v) for u in range(n) for v in range(n)]
        hits = []
        for mask in range(1 << len(pairs)):
            arrows = [p for k, p in enumerate(pairs) if mask >> k & 1]
            r = analyse(Net(from_arrows(n, arrows)))
            for c in r['cycles']:
                if any(p in (F(1, 3), F(2, 3)) for p in c['shares']):
                    hits.append(dict(inputs=from_arrows(n, arrows), period=c['period'], basin=c['basin'],
                                     shares=[str(p) for p in c['shares']]))
                    break
        found[n] = dict(nets=1 << len(pairs), nets_with_a_third=len(hits), examples=hits[:6])
        if hits:
            break
    return found


# ---------------------------------------------------------------- Part B
def phase_of(s, nodes):
    on = [v for v in nodes if s >> v & 1]
    return tuple(on)


def generation_latch():
    """Mutual three (wheel + its mirror read as both one-way triangles) a0 a1 a2 = 0 1 2, latch l0 l1 = 3 4,
    every set of wires between the latch and triangle node a0 (by symmetry one triangle node will do)."""
    base = [[1, 2], [0, 2], [0, 1], [4], [3]]
    wires = [(3, 0), (4, 0), (0, 3), (0, 4)]  # (from, to)
    rows = []
    for mask in range(1, 16):
        ins = [list(x) for x in base]
        used = []
        for k, (u, v) in enumerate(wires):
            if mask >> k & 1:
                ins[v].append(u); used.append('%s->%s' % ('a0 a1 a2 l0 l1'.split()[u], 'a0 a1 a2 l0 l1'.split()[v]))
        r = analyse(Net(ins))
        # starts by the triangle's end phase (on a still state: which triangle node is on)
        by_phase = Counter()
        for s in range(32):
            c = r['cycles'][r['cyc_id'][s]]
            if c['period'] == 1:
                by_phase['still a' + ''.join(str(v) for v in phase_of(c['states'][0], [0, 1, 2])) +
                         ' l' + ''.join(str(v - 3) for v in phase_of(c['states'][0], [3, 4]))] += 1
            else:
                by_phase['cycle of %d' % c['period']] += 1
        tri = Counter()
        for s in range(32):
            c = r['cycles'][r['cyc_id'][s]]
            if c['period'] == 1:
                tri[phase_of(c['states'][0], [0, 1, 2])] += 1
        rows.append(dict(wires=used, by_end=dict(sorted(by_phase.items())),
                         triangle_phase_counts={'a' + ''.join(map(str, k)): v for k, v in sorted(tri.items())}))
    return rows


def generation_latch_ring_reading():
    """Second reading: the wheel is the one-way triangle (W1 ring of 3), its mirror the same ring read the
    other way round; joined node to node: a_i reads a_{i-1} and m_i reads m_{i+1}, and a_i also reads m_i and
    m_i reads a_i (face to face both ways), NOR on the wheel, NAND on the mirror (the tower's 'mirror' of
    run 702 is NAND). Then one latch l0 l1 with every set of wires to a0."""
    rows = []
    for mirror_kind in ('NOR', 'NAND'):
        for face in ('both', 'wheel_reads_mirror', 'mirror_reads_wheel'):
            base = [[2], [0], [1], [4], [5], [3]]  # a0..a2 = 0..2 (a_i <- a_{i-1}); m0..m2 = 3..5 (m_i <- m_{i+1})
            for i in range(3):
                if face in ('both', 'wheel_reads_mirror'):
                    base[i].append(3 + i)
                if face in ('both', 'mirror_reads_wheel'):
                    base[3 + i].append(i)
            kinds = ['NOR'] * 3 + [mirror_kind] * 3
            r = analyse(Net(base, kinds))
            s = summary(r)
            still = [c for c in r['cycles'] if c['period'] == 1]
            rows.append(dict(mirror=mirror_kind, face=face, no_latch=dict(
                n_still=len(still), basins=[c['basin'] for c in sorted(r['cycles'], key=lambda c: -c['basin'])],
                periods=s['starts_by_period'])))
    return rows


def chorded(a, b, reading, forward=True):
    """Two loops of a and b gates sharing a chord (a + b - 2 nodes).
    theta: two one-way loops through the same one-way chord c1 -> c0; reversed = every arrow reversed.
    rim: a one-way rim of a + b - 2 gates (i -> i+1) with a one-way chord between node 0 and node a - 1;
         forward: 0 -> a-1 (closes the b-loop), else a-1 -> 0 (closes the a-loop).
    both: each gate reads all its neighbours (rim and chord)."""
    m = a + b - 2
    if reading == 'theta':
        # c0 = 0, c1 = 1, loop A extra nodes 2 .. a-1, loop B extra nodes a .. m-1
        A = list(range(2, a)); B = list(range(a, m))
        arrows = [(1, 0)]
        for chain in (A, B):
            seq = [0] + chain + [1]
            arrows += [(seq[i], seq[i + 1]) for i in range(len(seq) - 1)]
        if not forward:
            arrows = [(v, u) for u, v in arrows]
        return from_arrows(m, arrows)
    rim = [(i, (i + 1) % m) for i in range(m)]
    if reading == 'rim':
        chord = (0, a - 1) if forward else (a - 1, 0)
        return from_arrows(m, rim + [chord])
    if reading == 'both':
        return undirected(m, rim + [(0, a - 1)])
    raise ValueError(reading)


def cycle_report(r, top=None):
    out = []
    for c in sorted(r['cycles'], key=lambda c: (-c['basin'], c['period'])):
        out.append(dict(period=c['period'], basin=c['basin'], basin_share=str(F(c['basin'], r['starts'])),
                        shares=[str(p) for p in c['shares']],
                        products=sorted({str(q) for q in c['products']}),
                        all_nodes_third=all(p in (F(1, 3), F(2, 3)) for p in c['shares'])))
    return out[:top] if top else out


def part_B():
    B = {}
    B['latch_W1'] = summary(analyse(Net([[1], [0]])), keep_states=True)
    B['latch_W1_one_to_one'] = len(set(Net([[1], [0]]).table())) == 4
    # triangle with a latch, unjoined: two readings of the triangle
    B['triangle_ring_plus_latch'] = summary(analyse(Net([[2], [0], [1], [4], [3]])))
    B['mutual_three_plus_latch'] = summary(analyse(Net([[1, 2], [0, 2], [0, 1], [4], [3]])))
    for k in ('triangle_ring_plus_latch', 'mutual_three_plus_latch'):
        B[k].pop('cycles')
    # the generation latch
    B['generation_latch_mutual_three'] = generation_latch()
    B['generation_latch_wheel_and_mirror_rings'] = generation_latch_ring_reading()
    # the E8 shape: hexagon with a chord skipping one node (3 + 5), and two squares (4 + 4)
    shapes = {}
    for (a, b) in ((3, 5), (4, 4), (3, 3), (3, 4), (3, 6), (4, 5), (3, 7), (4, 6), (5, 5)):
        for reading in ('theta', 'rim', 'both'):
            for fw in ((True, False) if reading != 'both' else (True,)):
                r = analyse(Net(chorded(a, b, reading, fw)))
                s = summary(r)
                key = '%d+%d %s %s' % (a, b, reading, 'fwd' if fw else 'rev')
                shapes[key] = dict(nodes=a + b - 2, starts=s['starts'], starts_by_period=s['starts_by_period'],
                                   share_period_above_2=s['share_period_above_2'], share_still=s['share_still'],
                                   share_period_6=str(F(sum(c['basin'] for c in r['cycles'] if c['period'] == 6), s['starts'])),
                                   n_still=s['n_still'], largest_basin=str(F(max(c['basin'] for c in r['cycles']), s['starts'])),
                                   product_classes=sorted({str(q) for c in r['cycles'] if c['period'] > 1 for q in c['products']}),
                                   cycles=cycle_report(r, top=8))
    B['chorded'] = shapes
    # two squares with one wire into a latch (run 696): latch l0 l1 = nodes 6, 7; one wire from node w into l0
    tw = []
    for reading in ('theta', 'rim', 'both'):
        for fw in ((True, False) if reading != 'both' else (True,)):
            for w in range(6):
                ins = [list(x) for x in chorded(4, 4, reading, fw)] + [[7, w], [6]]
                r = analyse(Net(ins))
                ends = Counter()
                for s in range(256):
                    c = r['cycles'][r['cyc_id'][s]]
                    lat = {(c['states'][t] >> 6) & 3 for t in range(c['period'])}
                    ends['l=' + ','.join(format(x, '02b')[::-1] for x in sorted(lat))] += 1
                tw.append(dict(reading=reading, fw=fw, wire_from=w, latch_ends=dict(ends)))
    B['two_squares_with_latch'] = tw
    # the listening drawing (NandLoop, our wiring of runs 679-680): triangle a0..a2, pentagon b0..b4
    # with b0 = NOR(b4, a2); one-way (listen) and with a0 = NOR(a2, b4) (talk back)
    lst = {}
    for tb in (False, True):
        ins = [[2] + ([7] if tb else []), [0], [1], [7, 2], [3], [4], [5], [6]]
        r = analyse(Net(ins))
        s = summary(r)
        lst['talk_back' if tb else 'listen'] = dict(starts_by_period=s['starts_by_period'], n_still=s['n_still'],
                                                     cycles=cycle_report(r))
    B['E8_listen_drawing'] = lst
    return B


# ---------------------------------------------------------------- Part C: drawing rules
def rule_R1(n, talk_back):
    """Loops joined at the triangle (runs 665-669): storey of n nodes = colour triangle + a ring of n - 3 NOT
    gates whose first gate also reads a2 (listen); talk back: a0 also reads the ring's last gate.
    n = 1: one NOR reading itself; n = 2: the latch; n = 3: the triangle; n = 4: the hanging node."""
    if n == 1:
        return [[0]]
    if n == 2:
        return [[1], [0]]
    ins = [[2], [0], [1]]
    k = n - 3
    if k == 0:
        return ins
    if k == 1:
        ins.append([2])
        if talk_back:
            ins[0].append(3)
        return ins
    ins.append([3 + k - 1, 2])
    for i in range(1, k):
        ins.append([3 + i - 1])
    if talk_back:
        ins[0].append(3 + k - 1)
    return ins


def tree_canon(n, edges):
    adj = defaultdict(list)
    for u, v in edges:
        adj[u].append(v); adj[v].append(u)
    # centres
    deg = {v: len(adj[v]) for v in range(n)}
    leaves = [v for v in range(n) if deg[v] <= 1]
    left = n; removed = set()
    while left > 2:
        new = []
        for l in leaves:
            removed.add(l); left -= 1
            for w in adj[l]:
                if w not in removed:
                    deg[w] -= 1
                    if deg[w] == 1:
                        new.append(w)
        leaves = new
    centres = [v for v in range(n) if v not in removed]

    def enc(v, p):
        return '(' + ''.join(sorted(enc(w, v) for w in adj[v] if w != p)) + ')'
    return min(enc(c, -1) for c in centres)


def all_trees(n):
    seen = {}
    for seq in itertools.product(range(n), repeat=n - 2):
        degree = [1] * n
        for x in seq:
            degree[x] += 1
        edges = []
        s = list(seq)
        for x in s:
            for v in range(n):
                if degree[v] == 1:
                    edges.append((v, x)); degree[v] -= 1; degree[x] -= 1
                    break
        u, w = [v for v in range(n) if degree[v] == 1]
        edges.append((u, w))
        c = tree_canon(n, edges)
        if c not in seen:
            seen[c] = edges
    return seen


def rule_R3(n, edges):
    """Arm loops (the scheduler shape of runs 650-652, read as a rule): every arm (a path of degree-2 nodes
    from a branch node, degree >= 3, out to a leaf) is wired one way hub -> ... -> leaf and closed by a wire
    leaf -> hub. Paths between two branch nodes: both ways (each end reads the other side). A path graph
    (no branch node) is closed end to end into one one-way ring. An isolated node: a gate with no input.
    Put in throughout."""
    adj = defaultdict(set)
    for u, v in edges:
        adj[u].add(v); adj[v].add(u)
    branch = [v for v in range(n) if len(adj[v]) >= 3]
    arrows = set()
    if not branch:
        # each component is a path (or a single node): close it into a one-way ring
        done = set()
        for v in range(n):
            if v in done:
                continue
            if len(adj[v]) == 0:
                done.add(v); continue
            if len(adj[v]) == 1:
                path = [v]; prev = None; cur = v
                while True:
                    nxt = [w for w in adj[cur] if w != prev]
                    if not nxt:
                        break
                    prev, cur = cur, nxt[0]; path.append(cur)
                done.update(path)
                for i in range(len(path) - 1):
                    arrows.add((path[i], path[i + 1]))
                arrows.add((path[-1], path[0]))
        return from_arrows(n, sorted(arrows))
    for h in branch:
        for w in adj[h]:
            path = [h, w]; prev, cur = h, w
            while len(adj[cur]) == 2:
                nxt = [x for x in adj[cur] if x != prev][0]
                prev, cur = cur, nxt; path.append(cur)
            if len(adj[cur]) == 1:  # an arm
                for i in range(len(path) - 1):
                    arrows.add((path[i], path[i + 1]))
                arrows.add((path[-1], h))
            else:  # a path to another branch node: both ways
                for i in range(len(path) - 1):
                    arrows.add((path[i], path[i + 1])); arrows.add((path[i + 1], path[i]))
    return from_arrows(n, sorted(arrows))


def signature(r):
    s = summary(r)
    return dict(starts_by_period=s['starts_by_period'], n_still=s['n_still'],
                share_period_above_2=s['share_period_above_2'],
                shares=[str(x) for x in share_set(r)], thirds=thirds_anywhere(r),
                all_third_cycle=any(all(p in (F(1, 3), F(2, 3)) for p in c['shares']) for c in r['cycles']),
                products=sorted({str(q) for c in r['cycles'] if c['period'] > 1 for q in c['products']}))


E8_EDGES = [(0, 2), (2, 3), (1, 3), (3, 4), (4, 5), (5, 6), (6, 7)]  # Bourbaki 1-3, 3-4, 2-4, 4-5, 5-6, 6-7, 7-8
A8_EDGES = [(i, i + 1) for i in range(7)]
D8_EDGES = [(0, 1), (1, 2), (2, 3), (3, 4), (4, 5), (5, 6), (5, 7)]


def part_C():
    C = {}
    # R1 on n = 1..8 (it reads only n), listen and talk back, against the tower's column of runs 665-669
    r1 = {}
    for n in range(1, 9):
        for tb in (False, True):
            r = analyse(Net(rule_R1(n, tb)))
            sig = signature(r)
            r1['E%d %s' % (n, 'talk back' if tb else 'listen')] = sig
    C['R1_loops_at_triangle'] = r1
    # R2: a ring of r gates (the single-ring drawing; stage 1) for r = 3..8
    C['R2_single_ring'] = {r: signature(analyse(Net(ring(r)))) for r in range(3, 9)}
    # the storeys of E8 as diagrams (first n Bourbaki nodes), and R3 and direct both-ways wiring on them
    storeys = {}
    for n in range(1, 9):
        edges = [(u, v) for u, v in E8_EDGES if u < n and v < n]
        storeys['E%d' % n] = dict(edges=edges,
                                  R3=signature(analyse(Net(rule_R3(n, edges)))),
                                  direct_both_ways=signature(analyse(Net(undirected(n, edges)))))
    C['E8_storeys'] = storeys
    # all trees on 8 nodes
    trees = all_trees(8)
    C['n_trees_8'] = len(trees)
    canon_E8 = tree_canon(8, E8_EDGES); canon_A8 = tree_canon(8, A8_EDGES); canon_D8 = tree_canon(8, D8_EDGES)
    rows = []
    for c, edges in sorted(trees.items()):
        name = {canon_E8: 'E8', canon_A8: 'A8', canon_D8: 'D8'}.get(c, '')
        degs = sorted(Counter(x for e in edges for x in e).values(), reverse=True)
        rows.append(dict(tree=c, name=name, degrees=degs, edges=edges,
                         R3=signature(analyse(Net(rule_R3(8, edges)))),
                         direct_both_ways=signature(analyse(Net(undirected(8, edges))))))
    C['trees_8'] = rows
    # which trees share E8's signature, rule by rule
    e8row = [r for r in rows if r['name'] == 'E8'][0]
    for rule in ('R3', 'direct_both_ways'):
        same = [r['tree'] for r in rows if r[rule] == e8row[rule] and r['name'] != 'E8']
        thirds = [r['name'] or r['tree'] for r in rows if r[rule]['thirds']]
        allthird = [r['name'] or r['tree'] for r in rows if r[rule]['all_third_cycle']]
        still = Counter(r[rule]['n_still'] for r in rows)
        C['verdict_' + rule] = dict(trees_with_E8_signature=same, trees_with_a_third=thirds,
                                    trees_with_a_cycle_all_thirds=allthird,
                                    E8_n_still=e8row[rule]['n_still'],
                                    trees_with_same_n_still=[r['name'] or r['tree'] for r in rows
                                                             if r[rule]['n_still'] == e8row[rule]['n_still']],
                                    E8_share_period_above_2=e8row[rule]['share_period_above_2'],
                                    trees_same_tick_share=[r['name'] or r['tree'] for r in rows
                                                           if r[rule]['share_period_above_2'] == e8row[rule]['share_period_above_2']])
    # R3 is the T(p, q, r) shape for star-like trees: E8 = T(2,3,5) loops 2, 3, 5 through a hub
    return C


# ---------------------------------------------------------------- Part D: a latch from the lossless gate
def part_D():
    """SR latch Q = NOR(R, Qb), Qb = NOR(S, Q), each gate made lossless by a keep (WAL-143).
    keep3 (GateHeat): nothing on (0,0), a value on each of the three inputs that hand on a tick.
    line-keep (the other admissible choice): nothing when the line (S or R) is 0; when the line is 1, keep the
    partner's bit. Both satisfy keep_lossless_iff. Count keeps holding something, per tick."""
    def keep3(p, line):
        return None if (p, line) == (0, 0) else (p, line)

    def keepline(p, line):
        return None if line == 0 else p
    assert len({(int(not (p or l)), keepline(p, l)) for p in (0, 1) for l in (0, 1)}) == 4
    assert len({(int(not (p or l)), keep3(p, l)) for p in (0, 1) for l in (0, 1)}) == 4

    def run(schedule, start, keep):
        Q, Qb = start
        log = []
        for S, R in schedule:
            kq = keep(Qb, R); kqb = keep(Q, S)
            Q, Qb = int(not (R or Qb)), int(not (S or Q))
            log.append(dict(S=S, R=R, Q=Q, Qb=Qb, kept=(kq is not None) + (kqb is not None)))
        return log
    D = {}
    for kname, keep in (('keep3', keep3), ('line_keep', keepline)):
        hold = run([(0, 0)] * 6, (1, 0), keep)
        write = run([(0, 1), (0, 1), (0, 0), (0, 0)], (1, 0), keep)   # reset a held 1: two ticks of R
        rewrite = run([(1, 0), (1, 0), (0, 0)], (1, 0), keep)         # set a held 1 again
        one_tick = run([(0, 1), (0, 0), (0, 0), (0, 0)], (1, 0), keep)
        D[kname] = dict(hold_kept_per_tick=[x['kept'] for x in hold],
                        write_kept=[x['kept'] for x in write], write_states=[(x['Q'], x['Qb']) for x in write],
                        rewrite_kept=[x['kept'] for x in rewrite],
                        one_tick_pulse_states=[(x['Q'], x['Qb']) for x in one_tick])
    # the W1 latch (two NOTs): one-to-one, nothing to keep
    D['W1_latch_one_to_one'] = sorted(Net([[1], [0]]).table())
    return D


def part_D_loop():
    """The tower's closed loop as wired in TopDown/Floor/NandLoop (our wiring, runs 679-680; full loop, NAND valve):
    a0 = NOR(a2, l1), a1 = NOT a0, a2 = NOT a1, b0 = NOR(b4, a2), b1..b4 = NOT of the one before,
    l0 = NAND(l1, b4), l1 = NOT l0. Where is information lost? Globally: the image of the whole state space
    shrinks tick by tick; bits lost at tick k (uniform starts) = log2(|S_k| / |S_k+1|). Locally: every group of
    states merged by one tick differs only at some nodes; list which. A node read by a NOT gate cannot hide a
    difference (NOT is one-to-one), so only nodes read solely by two-input gates can."""
    import math
    names = 'a0 a1 a2 b0 b1 b2 b3 b4 l0 l1'.split()
    D = {}
    for valve in ('NAND', 'NOR'):
        ins = [[2, 9], [0], [1], [7, 2], [3], [4], [5], [6], [9, 7], [8]]
        kinds = ['NOR'] * 8 + [valve, 'NOR']
        net = Net(ins, kinds); T = net.table()
        S = set(range(1024)); sizes = [len(S)]; merged_at = Counter(); ticks = []
        for k in range(40):
            groups = defaultdict(list)
            for x in S:
                groups[T[x]].append(x)
            for g in groups.values():
                if len(g) > 1:
                    diff = 0
                    for x in g:
                        diff |= x ^ g[0]
                    merged_at[' '.join(names[v] for v in range(10) if diff >> v & 1)] += 1
            S2 = set(groups)
            if len(S2) == len(S):
                break
            ticks.append(round(math.log2(len(S) / len(S2)), 4))
            S = S2; sizes.append(len(S))
        r = analyse(net)
        on_cycles_one_to_one = all(len([y for y in S if T[y] == x]) == 1 for x in S)
        # per gate: ticks on the cycles where a two-input gate sees inputs other than (0,0) (keep3 holds something)
        per_gate = Counter(); cyc_ticks = 0
        for c in r['cycles']:
            for st in c['states']:
                cyc_ticks += c['basin']
                for v in (0, 3, 8):
                    if any(st >> u & 1 for u in ins[v]):
                        per_gate[names[v]] += c['basin']
        D[valve] = dict(image_sizes=sizes, bits_lost_per_tick=ticks, total_bits_lost=round(math.log2(1024 / len(S)), 4),
                        states_on_cycles=len(S), map_one_to_one_on_cycles=on_cycles_one_to_one,
                        merges_by_differing_nodes=dict(merged_at),
                        keep3_nonempty_share_on_cycles={g: str(F(n, cyc_ticks)) for g, n in per_gate.items()})
    return D


def basin_421_search():
    """Every set of wires between one latch (l0, l1) and the three-phase memory, for two readings of the
    memory; counts of starts by the memory's end phase (still states only, latch state summed over).
    Asks: for how many wirings are the three phase counts in the ratio 4 : 2 : 1 (in some order)?"""
    out = {}
    def scan(base, tri, lat, n, kinds=None):
        wires = [(l, a) for l in lat for a in tri] + [(a, l) for l in lat for a in tri]
        hits = []; total = 0; ratios = Counter()
        for mask in range(1, 1 << len(wires)):
            ins = [list(x) for x in base]
            for k, (u, v) in enumerate(wires):
                if mask >> k & 1:
                    ins[v].append(u)
            r = analyse(Net(ins, kinds))
            cnt = Counter()
            for st in range(1 << n):
                c = r['cycles'][r['cyc_id'][st]]
                if c['period'] == 1:
                    ph = tuple(v for v in tri if c['states'][0] >> v & 1)
                    if len(ph) == 1:
                        cnt[ph[0]] += 1
            vals = sorted((cnt[v] for v in tri), reverse=True)
            total += 1
            g = vals[2]
            key = ':'.join(str(x) for x in vals)
            ratios[key] += 1
            if g and vals[0] == 4 * g and vals[1] == 2 * g:
                hits.append(dict(wires=[(u, v) for k, (u, v) in enumerate(wires) if mask >> k & 1], counts=vals,
                                 of_starts=1 << n))
        return dict(wirings=total, hits_421=len(hits), examples=hits[:5],
                    commonest_count_patterns=ratios.most_common(12))
    # reading 1: mutual three (0,1,2) + latch (3,4); every subset of the 12 wires
    out['mutual_three'] = scan([[1, 2], [0, 2], [0, 1], [4], [3]], [0, 1, 2], [3, 4], 5)
    # reading 2: NOR wheel (a_i <- a_{i-1}) and NOR mirror ring (m_i <- m_{i+1}) face to face both ways, phases
    # read on the wheel a0..a2; latch 6, 7 with every subset of wires to and from a0 and m0 (8 wires)
    base = [[2, 3], [0, 4], [1, 5], [4, 0], [5, 1], [3, 2], [7], [6]]
    wires_nodes = [0, 3]
    def scan2():
        wires = [(l, a) for l in (6, 7) for a in wires_nodes] + [(a, l) for l in (6, 7) for a in wires_nodes]
        hits = []; ratios = Counter()
        for mask in range(1, 1 << len(wires)):
            ins = [list(x) for x in base]
            for k, (u, v) in enumerate(wires):
                if mask >> k & 1:
                    ins[v].append(u)
            r = analyse(Net(ins))
            cnt = Counter()
            for st in range(256):
                c = r['cycles'][r['cyc_id'][st]]
                if c['period'] == 1:
                    ph = tuple(v for v in (0, 1, 2) if c['states'][0] >> v & 1)
                    cnt[ph] += 1
            vals = sorted(cnt.values(), reverse=True)
            ratios[':'.join(map(str, vals))] += 1
            if len(vals) == 3 and vals[0] == 4 * vals[2] and vals[1] == 2 * vals[2]:
                hits.append(dict(wires=[(u, v) for k, (u, v) in enumerate(wires) if mask >> k & 1], counts=vals))
        return dict(wirings=(1 << len(wires)) - 1, hits_421=len(hits), examples=hits[:5],
                    commonest_count_patterns=ratios.most_common(12))
    out['wheel_and_mirror_rings'] = scan2()
    return out


def chorded_all():
    """R2b, the chorded drawing in the rim reading (which reproduces runs 692-693 and 707-708 exactly):
    every split a + b = r, 3 <= a <= b, r = 6 .. 12, both chord directions. Which have a cycle with every
    node on a third or two thirds, and which have any node on a third?"""
    out = {}
    for r in range(6, 13):
        for a in range(3, r // 2 + 1):
            b = r - a
            for fw in (True, False):
                res = analyse(Net(chorded(a, b, 'rim', fw)))
                allthird = sum(c['basin'] for c in res['cycles'] if all(p in (F(1, 3), F(2, 3)) for p in c['shares']))
                out['%d+%d %s' % (a, b, 'fwd' if fw else 'rev')] = dict(
                    rank=r, nodes=a + b - 2, directed_loops=sorted({a + b - 2, (b if fw else a)}),
                    thirds_anywhere=thirds_anywhere(res), starts_on_all_third_cycles=str(F(allthird, res['starts'])),
                    products=sorted({str(q) for c in res['cycles'] if c['period'] > 1 for q in c['products']}))
    return out


if __name__ == '__main__':
    t0 = time.time()
    OUT['A'] = part_A(); print('A', time.time() - t0, flush=True)
    OUT['smallest_third'] = smallest_third(); print('third', time.time() - t0, flush=True)
    OUT['B'] = part_B(); print('B', time.time() - t0, flush=True)
    OUT['C'] = part_C(); print('C', time.time() - t0, flush=True)
    OUT['B421'] = basin_421_search()
    OUT['C_chorded_all'] = chorded_all()
    OUT['D'] = part_D()
    OUT['D_loop'] = part_D_loop()
    OUT['variables_used'] = variables_used()
    json.dump(OUT, open(os.path.join(HERE, 'results.json'), 'w'), indent=1, default=str)
    print('done', time.time() - t0)
