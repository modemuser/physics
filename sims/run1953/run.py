"""Run 1953: events cause events.  AN EXPLORATION: a play-through under rules fixed in lab_notes.md before running.
Exact integers (Python ints); floats only for logarithms, the factor lambda and the ratios through the wall."""
import sys
sys.dont_write_bytecode = True
import os, json, math, time
from collections import Counter, defaultdict
from fractions import Fraction as Fr
import numpy as np

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, os.path.dirname(os.path.dirname(HERE)))
from physics import e8, tick, labels, hinge  # noqa: E402

OUT = open(os.path.join(HERE, "out.txt"), "w")
RES = {}


def say(*a):
    s = " ".join(str(x) for x in a)
    print(s)
    OUT.write(s + "\n")
    OUT.flush()


ROOTS = e8.ROOTS
IDX = e8.INDEX
NR = 240
THETA = tuple(e8.THETA)
ORDER = tick.STANDARD_ORDER
W = tick.tick_matrix()
G = (e8.ROOT_ARRAY @ e8.CARTAN @ e8.ROOT_ARRAY.T).astype(int)          # all products
PERM = [IDX[e8.act(W, r)] for r in ROOTS]                               # i -> index of W r_i
ITH, INTH = IDX[THETA], IDX[e8.neg(THETA)]
NEGI = [IDX[e8.neg(r)] for r in ROOTS]
DOT = [-int(G[PERM[i], ITH]) for i in range(NR)]                         # d = <L a, theta> = -<W a, theta>
KIND = [labels.tick_frame_label(r).kind for r in ROOTS]
CLASS = [tick.counts(r) for r in ROOTS]
SUM = {}
for i in range(NR):
    for j in range(NR):
        if G[i, j] == -1:
            SUM[(i, j)] = IDX[tuple(a + b for a, b in zip(ROOTS[i], ROOTS[j]))]
PAIRS = sorted((i, j) for (i, j) in SUM if i < j)
A1 = (1, 0, 0, 0, 0, 0, 0, 0)
U2 = (1, 2, 2, 3, 2, 2, 1, 1)
STARTS = {"alpha_1": A1, "theta": THETA, "u2": U2}

# ------------------------------------------------------------------------------------------------ facts
say("RUN 1953: events cause events. AN EXPLORATION (a play-through; rules in lab_notes.md).  Exact integers.\n")
say("FACTS")
row = Counter(int(x) for x in G[0])
allrows = all(Counter(int(x) for x in G[i]) == row for i in range(NR))
say(f"(F1) products of one root with the 240: {dict(sorted(row.items()))}; the same for every root: {allrows}")
ok_sum = all(tuple(a + b for a, b in zip(ROOTS[i], ROOTS[j])) in IDX for i in range(NR) for j in range(NR) if G[i, j] == -1)
ok_dif = all(tuple(a - b for a, b in zip(ROOTS[i], ROOTS[j])) in IDX for i in range(NR) for j in range(NR) if G[i, j] == 1)
no0 = not any(tuple(a + b for a, b in zip(ROOTS[i], ROOTS[j])) in IDX for i in range(NR) for j in range(NR) if G[i, j] == 0)
say(f"     product -1: the sum is a root: {ok_sum}; +1: the difference is a root: {ok_dif}; 0: the sum is no root: {no0}")
say(f"     unordered pairs with product -1: {len(PAIRS)} (= 240 x 56 / 2); closed triples a + b + c = 0: {len(PAIRS) // 3}")
NODE_ROOT = {k: (THETA if k == 0 else tuple(int(x) for x in e8.I8[k - 1])) for k in range(9)}


def word_products(r):
    """the nine products along the word, and the chi after each reflection"""
    a, out = np.array(r, dtype=np.int64), []
    for k in ORDER:
        p = int(a @ e8.CARTAN @ np.array(NODE_ROOT[k], dtype=np.int64))
        out.append((k, p))
        a = a - p * np.array(NODE_ROOT[k], dtype=np.int64)
    return out, tuple(int(x) for x in a)


okw = all(word_products(r)[1] == ROOTS[PERM[i]] for i, r in enumerate(ROOTS))
okd = all(word_products(r)[0][-1][1] == DOT[i] for i, r in enumerate(ROOTS))
say(f"(F2) the tick as nine meetings in a row gives W on all 240: {okw}; the ninth product is d = <L a, theta> = -<W a, theta>: {okd}")
vals = Counter(p for r in ROOTS for _, p in word_products(r)[0])
say(f"     products met along the word, all roots x nine nodes: {dict(sorted(vals.items()))}")
marks = [1, 2, 3, 4, 5, 6, 4, 2, 3]
say(f"(F3) marks {marks}: sum {sum(marks)}, squares {sum(m * m for m in marks)}")
dth = []
i = ITH
for s in range(30):
    dth.append(DOT[i]); i = PERM[i]
say(f"     theta's own dots along its ring, d_s (age s = 0..29): {dth}")
say(f"     number of dots {sum(1 for d in dth if d)}, sum |d| = {sum(abs(d) for d in dth)}, sum d = {sum(dth)} (= -f(theta) = {-tick.day_sum(THETA)}); "
    f"theta is of kind {KIND[ITH]}, class {CLASS[ITH]}")
ring_th = set(); i = ITH
for s in range(30):
    ring_th.add(i); i = PERM[i]
say(f"     -theta on theta's ring: {INTH in ring_th}")


def kinds_of(idxs):
    return dict(sorted(Counter(KIND[i] for i in idxs).items()))


# ------------------------------------------------------------------------------------------------ rule set 1
say("\nRULE SET 1 (joining only, parents stay)")
RES["rule1"] = {}


def rule1(c, by_head, tmax, cap=None):
    n = [0] * NR
    n[IDX[c]] += 1; n[IDX[e8.neg(c)]] += 1
    born = {i: 0 for i in range(NR) if n[i]}
    rows = []
    for t in range(1, tmax + 1):
        dots = sum(n[i] for i in range(NR) if DOT[i])
        tot = sum(n)
        m = [0] * NR
        for i in range(NR):
            m[PERM[i]] = n[i]
        n = m
        add = [0] * NR
        ev = 0
        for (i, j) in PAIRS:
            if n[i] and n[j]:
                k = n[i] * n[j] if by_head else 1
                add[SUM[(i, j)]] += k; ev += k
        evr = 0
        for i in range(NR):
            if n[i] and G[i, ITH] == -1:
                k = n[i] if by_head else 1
                add[SUM[(i, ITH)]] += k; evr += k
        newk = []
        for i in range(NR):
            if add[i]:
                if n[i] == 0 and i not in born:
                    born[i] = t; newk.append(i)
                n[i] += add[i]
        rows.append(dict(t=t, distinct=sum(1 for x in n if x), N=sum(n), ev_pairs=ev, ev_reader=evr, omega=Fr(dots, tot), new=newk))
        if cap and sum(n) > cap:
            break
    return rows, born


for name, c in STARTS.items():
    for by_head in (False, True):
        rows, born = rule1(c, by_head, 60 if not by_head else 40, cap=None if not by_head else 10 ** 60)
        tag = "1b (by head)" if by_head else "1a (by kind)"
        say(f"  {tag}, start {{c, -c}}, c = {name} = {c}:")
        first = next((r["t"] for r in rows if r["ev_pairs"] + r["ev_reader"]), None)
        sat = next((r["t"] for r in rows if r["distinct"] == 240), None)
        say(f"    first event at tick {first}; all 240 kinds present at tick {sat}; distinct roots by tick: {[r['distinct'] for r in rows[:16]]}")
        if not by_head:
            for r in rows[:sat or 12]:
                if r["new"]:
                    say(f"      tick {r['t']:2d}: born {len(r['new'])}: {kinds_of(r['new'])}" + (f"  first: {ROOTS[r['new'][0]]}" if len(r['new']) <= 2 else ""))
            say(f"    count N by tick: {[r['N'] for r in rows[:14]]} ...; events a tick late: pairs {rows[-1]['ev_pairs']}, reader {rows[-1]['ev_reader']}; "
                f"N(t) - N(t-1) at t = 40..60 constant: {len(set(rows[k]['N'] - rows[k - 1]['N'] for k in range(39, 60))) == 1} ({rows[59]['N'] - rows[58]['N']} a tick)")
            say(f"    omega_w late (ticks 31..60, exact): {sorted(set(str(r['omega']) for r in rows[30:]))[:6]} mean {float(sum(r['omega'] for r in rows[30:]) / 30):.6f}")
        else:
            say(f"    log10 N by tick: {[round(math.log10(r['N']), 2) for r in rows]}")
            pm = next((r["t"] for r in rows if r["N"] > 10 ** 6), None)
            say(f"    N passes 10^6 at tick {pm}; the last ratios ln N(t)/ln N(t-1): {[round(math.log(rows[k]['N']) / math.log(rows[k - 1]['N']), 3) for k in range(len(rows) - 4, len(rows))]}")
        RES["rule1"][f"{name}_{'1b' if by_head else '1a'}"] = dict(first_event=first, saturation=sat, distinct=[r["distinct"] for r in rows[:20]],
                                                                   log10N=[round(math.log10(r["N"]), 4) for r in rows])

# ------------------------------------------------------------------------------------------------ rule set 2a (counts)
say("\nRULE SET 2a (every dot emits a theta; nothing else): N(t) = N(t-1) + sum |d|")


def rule2a(c, tmax):
    n = [0] * NR
    n[IDX[c]] += 1; n[IDX[e8.neg(c)]] += 1
    rows = [dict(t=0, N=2, dotted=0, emitted=0, distinct=sum(1 for x in n if x), nth=n[ITH], nnth=n[INTH])]
    for t in range(1, tmax + 1):
        dotted = sum(n[i] for i in range(NR) if DOT[i])
        ep = sum(n[i] * DOT[i] for i in range(NR) if DOT[i] > 0)
        em = sum(-n[i] * DOT[i] for i in range(NR) if DOT[i] < 0)
        tot = sum(n)
        m = [0] * NR
        for i in range(NR):
            m[PERM[i]] = n[i]
        m[ITH] += ep; m[INTH] += em
        n = m
        rows.append(dict(t=t, N=sum(n), dotted=dotted, emitted=ep + em, omega=Fr(dotted, tot), distinct=sum(1 for x in n if x), nth=n[ITH], nnth=n[INTH]))
    return rows, n


coef = [1] + [-abs(d) for d in dth]
coef[-1] -= 1                                                         # x^30 - sum |d_s| x^(29-s) - 1
rts = np.roots(coef)
lam = max(r.real for r in rts if abs(r.imag) < 1e-9)
lam2 = sorted((abs(r) for r in rts), reverse=True)[1]
say(f"  the factor per tick: largest root of x^30 - 1 = sum_s |d_s| x^(29-s): lambda = {lam:.12f}; ln lambda = {math.log(lam):.10f}; "
    f"doubling time {math.log(2) / math.log(lam):.6f} ticks; next root in size {lam2:.6f}")
# limiting shares from the stable age distribution: weight of age s is lambda^-s
wts = [lam ** (-s) for s in range(30)]
om_lim = sum(w for w, d in zip(wts, dth) if d) / sum(wts)
two_lim = sum(w for w, d in zip(wts, dth) if abs(d) == 2) / sum(wts)
say(f"  limiting share of chi with a dot omega_w = {om_lim:.12f}; share at a dot of size two {two_lim:.3e}; lambda - 1 = omega_w + that = {om_lim + two_lim:.12f}")
say(f"  against 19/40 = {19 / 40}, 16/30 = {16 / 30:.6f}, 17/30 = {17 / 30:.6f}")
RES["rule2a"] = dict(lam=lam, ln_lam=math.log(lam), doubling=math.log(2) / math.log(lam), omega_limit=om_lim, theta_dots=dth, starts={})
R2A = {}
for name, c in STARTS.items():
    rows, n = rule2a(c, 300)
    R2A[name] = rows
    first = next(r["t"] for r in rows[1:] if r["emitted"])
    say(f"  start c = {name}: first dot in tick {first}; N at ticks 0..24: {[r['N'] for r in rows[:25]]}")
    say(f"    distinct roots in the world: tick 30: {rows[30]['distinct']}, tick 300: {rows[300]['distinct']} "
        f"(kinds at 300: {kinds_of([i for i in range(NR) if n[i]])}; classes {dict(Counter(CLASS[i] for i in range(NR) if n[i]))})")
    say(f"    N(t)/N(t-1) at t = 5, 10, 20, 30, 60, 120, 300: {[round(rows[t]['N'] / rows[t - 1]['N'], 9) for t in (5, 10, 20, 30, 60, 120, 300)]}")
    say(f"    omega_w at t = 1..12: {[str(rows[t]['omega']) for t in range(1, 13)]}")
    say(f"    omega_w at t = 20, 30, 60, 120, 300: {[round(float(rows[t]['omega']), 9) for t in (20, 30, 60, 120, 300)]}; "
        f"alpha_w at 300: {1 - float(rows[300]['omega']):.9f}")
    say(f"    theta against -theta just made, (n_theta - n_-theta)/(n_theta + n_-theta) at 30, 60, 120, 300: "
        f"{[round((rows[t]['nth'] - rows[t]['nnth']) / max(1, rows[t]['nth'] + rows[t]['nnth']), 6) for t in (30, 60, 120, 300)]}")
    pm = next(r["t"] for r in rows if r["N"] > 3 * 10 ** 6)
    say(f"    N passes 3 million in tick {pm}; log10 N(300) = {math.log10(rows[300]['N']):.3f}; N(613) would be 10^{613 * math.log10(lam):.1f}; 10^61 at tick {61 / math.log10(lam):.1f}; 10^183 (a volume of 10^61 cubed) at tick {183 / math.log10(lam):.1f}")
    RES["rule2a"]["starts"][name] = dict(first_dot=first, N=[str(r["N"]) for r in rows[:61]], pass_3e6=pm,
                                         omega=[float(r["omega"]) for r in rows[1:]], distinct300=rows[300]["distinct"])

# ------------------------------------------------------------------------------------------------ rule set 3
say("\nRULE SET 3 (each of the nine reflections emits its node's root)")
EM = np.zeros((NR, NR), dtype=object)                                   # EM[target, source]
cnt = []
for i, r in enumerate(ROOTS):
    wp, _ = word_products(r)
    c = 0
    for k, p in wp:
        if p:
            tgt = IDX[NODE_ROOT[k]] if p > 0 else NEGI[IDX[NODE_ROOT[k]]]
            EM[tgt, i] += abs(p); c += abs(p)
    cnt.append(c)
say(f"  chi emitted per tick by a root, sum_k |<a_(k-1), r_k>|: distribution over the 240: {dict(sorted(Counter(cnt).items()))}; mean {Fr(sum(cnt), NR)} = {sum(cnt) / NR:.4f}")
bykind = defaultdict(list)
for i in range(NR):
    bykind[KIND[i]].append(cnt[i])
say("  by kind (tick's-frame labels): " + "; ".join(f"{k}: mean {Fr(sum(v), len(v))}" for k, v in sorted(bykind.items())))
daycnt = []
for i in range(NR):
    j, s = i, 0
    for _ in range(30):
        s += cnt[j]; j = PERM[j]
    daycnt.append(s)
say(f"  per day along a root's ring: {dict(sorted(Counter(daycnt).items()))}")
M3 = np.zeros((NR, NR))
for i in range(NR):
    M3[PERM[i], i] += 1
M3 += EM.astype(float)
ev3 = np.linalg.eigvals(M3)
lam3 = max(e.real for e in ev3 if abs(e.imag) < 1e-9)
say(f"  the factor per tick (largest eigenvalue of the 240 x 240 table): lambda_3 = {lam3:.10f}; doubling time {math.log(2) / math.log(lam3):.5f} ticks; against 1 + 87/20 = 5.35")
src = set()
for k in range(9):
    for s in (IDX[NODE_ROOT[k]], NEGI[IDX[NODE_ROOT[k]]]):
        j = s
        for _ in range(30):
            src.add(j); j = PERM[j]
say(f"  roots that can ever be present from emission (rings of the plus and minus node roots): {len(src)} of 240; kinds: {kinds_of(src)}")
say(f"    missing kinds: {kinds_of(set(range(NR)) - src)}")
RES["rule3"] = dict(lam=lam3, mean_emission=str(Fr(sum(cnt), NR)), reachable=len(src), starts={})
for name, c in STARTS.items():
    n = [0] * NR
    n[IDX[c]] += 1; n[IDX[e8.neg(c)]] += 1
    Ns, om = [2], []
    for t in range(1, 61):
        tot = sum(n)
        om.append(Fr(sum(n[i] for i in range(NR) if DOT[i]), tot))
        m = [0] * NR
        for i in range(NR):
            if n[i]:
                m[PERM[i]] += n[i]
                for tgt in np.nonzero(EM[:, i])[0]:
                    m[tgt] += int(EM[tgt, i]) * n[i]
        n = m
        Ns.append(sum(n))
    top = sorted(range(NR), key=lambda i: -n[i])[:6]
    say(f"  start {name}: N at ticks 0..8: {Ns[:9]}; N(t)/N(t-1) at 10, 30, 60: {[round(Ns[t] / Ns[t - 1], 8) for t in (10, 30, 60)]}; distinct roots at 60: {sum(1 for x in n if x)}; "
        f"omega_w at 60: {float(om[-1]):.6f}; passes 3 million in tick {next(t for t in range(61) if Ns[t] > 3e6)}")
    say(f"    the six most numerous at 60 (share, root, kind): {[(round(n[i] / Ns[60], 4), ROOTS[i], KIND[i]) for i in top]}")
    simple_share = sum(n[IDX[NODE_ROOT[k]]] + n[NEGI[IDX[NODE_ROOT[k]]]] for k in range(9)) / Ns[60]
    say(f"    share of the world that is a plus or minus node root just made or passing: {simple_share:.4f}; share by kind: "
        + ", ".join(f"{k}: {v:.3f}" for k, v in sorted(((k, sum(n[i] for i in range(NR) if KIND[i] == k) / Ns[60]) for k in set(KIND)), key=lambda x: -x[1])))
    RES["rule3"]["starts"][name] = dict(N=[str(x) for x in Ns[:20]], omega60=float(om[-1]))

# ------------------------------------------------------------------------------------------------ causal graph (2a)
say("\nTHE CAUSAL GRAPH (rule set 2a, start {alpha_1, -alpha_1}; a node is an event; an edge is a chi going from one event to its next)")
TG = 22
chis = [dict(root=IDX[A1], last=0), dict(root=IDX[e8.neg(A1)], last=1)]     # 'last' = node id of the chi's last event
nodes = [dict(id=0, t=0, kind="start", depth=0, d=0, indeg=0), dict(id=1, t=0, kind="start", depth=0, d=0, indeg=0)]
edges = []
for t in range(1, TG + 1):
    newc = []
    for ch in chis:
        d = DOT[ch["root"]]
        if d:
            nid = len(nodes)
            nodes.append(dict(id=nid, t=t, kind=KIND[ch["root"]], depth=nodes[ch["last"]]["depth"] + 1, d=d, indeg=1))
            edges.append((ch["last"], nid))
            ch["last"] = nid
            for _ in range(abs(d)):
                newc.append(dict(root=ITH if d > 0 else INTH, last=nid))
        ch["root"] = PERM[ch["root"]]
    chis.extend(newc)
outdeg = Counter(a for a, b in edges)
per_t = Counter(n["t"] for n in nodes if n["kind"] != "start")
say(f"  events per tick (layers by tick), ticks 1..{TG}: {[per_t.get(t, 0) for t in range(1, TG + 1)]}")
say(f"    ratio of consecutive layers at ticks 12..{TG}: {[round(per_t[t] / per_t[t - 1], 3) for t in range(12, TG + 1)]} (lambda = {lam:.4f}; not 2)")
per_d = Counter(n["depth"] for n in nodes)
say(f"  events by depth (longest path from the start), depth 0..: {[per_d[d] for d in range(max(per_d) + 1)]}")
say(f"    depth of the deepest event after {TG} ticks: {max(per_d)}; the longest chain can gain at most one event a tick; theta's ring has 16 events in 30 ticks, its longest run of ticks without one: "
    f"{max(len(s) for s in ''.join('1' if d else '0' for d in dth + dth).split('1'))}")
old = [n for n in nodes if 0 < n["t"] <= TG - 8]
od = Counter(outdeg[n["id"]] for n in old)
ok_od = all(outdeg[n["id"]] == 1 + abs(n["d"]) for n in old)
say(f"  in-degree of every event: 1 (the chi; 2 if the reader's root is counted as coming in). out-degree of events at ticks 1..{TG - 8} (all their chi have reached a next event): {dict(od)}; "
    f"equal to 1 + |d| for each: {ok_od}")
say(f"    so with the reader counted: two in (the chi, the reader's root), two out (the chi turned, the root set free); three out at a dot of size two")
tot_chi = len(chis)
say(f"  chi at tick {TG}: {tot_chi} (the count law gives {R2A['alpha_1'][TG]['N']}); events so far {len(nodes) - 2}; events = chi - 2 - (extra chi of size-two dots {sum(1 for n in nodes if abs(n['d']) == 2)})")
# branching by generation: a chi's children
say(f"  as a family tree: each chi sets free sum |d| = 17 chi a day, for ever; the tree has no layers that double: a mother keeps bearing")
RES["graph"] = dict(per_tick=[per_t.get(t, 0) for t in range(1, TG + 1)], per_depth=[per_d[d] for d in range(max(per_d) + 1)], outdeg={str(k): v for k, v in od.items()})
# page: the first six layers by depth
keep = [n for n in nodes if n["depth"] <= 6 and n["t"] <= 14]
kid = {n["id"] for n in keep}
PAGE_GRAPH = dict(nodes=[[n["id"], n["t"], n["depth"], n["kind"], n["d"]] for n in keep], edges=[[a, b] for a, b in edges if a in kid and b in kid])
say(f"  for the page: events of depth 0..6 up to tick 14: {len(keep)} nodes, {len(PAGE_GRAPH['edges'])} edges")

# ------------------------------------------------------------------------------------------------ pixels
say("\nPIXELS (rule set 2; reading (S): the dot is a hop of -d along link (t - 1) mod 4; a theta set free stays at the pixel of the meeting)")
E4 = [(1, 1, 1), (1, -1, -1), (-1, 1, -1), (-1, -1, 1)]


def space(c):
    return tuple(sum(c[i] * E4[i][k] for i in range(4)) for k in range(3))


def stats(world):
    """world: dict (c tuple) -> dict root -> n.  exact moments of the space position and of lattice time"""
    N = 0; S = [0, 0, 0]; Q = [[0] * 3 for _ in range(3)]; ST = 0; QT = 0
    for c, d in world.items():
        n = sum(d.values()); x = space(c); T = sum(c)
        N += n; ST += n * T; QT += n * T * T
        for a in range(3):
            S[a] += n * x[a]
            for b in range(3):
                Q[a][b] += n * x[a] * x[b]
    cov = [[Fr(Q[a][b], N) - Fr(S[a], N) * Fr(S[b], N) for b in range(3)] for a in range(3)]
    return N, [Fr(s, N) for s in S], cov, Fr(ST, N), Fr(QT, N) - Fr(ST, N) ** 2


def step_pixels(world, t, join):
    j = (t - 1) % 4
    new = defaultdict(lambda: defaultdict(int))
    dots = 0; emitted = 0
    for c, d in world.items():
        for i, n in d.items():
            dd = DOT[i]
            if dd:
                dots += n; emitted += abs(dd) * n
                new[c][ITH if dd > 0 else INTH] += abs(dd) * n
                c2 = list(c); c2[j] -= dd; c2 = tuple(c2)
            else:
                c2 = c
            new[c2][PERM[i]] += n
    joins = 0
    if join:
        for c, d in new.items():
            if len(d) < 2:
                continue
            keys = sorted(d)
            changed = True
            while changed:                                  # greedy, in the order of the root list, until no pair is left
                changed = False
                keys = sorted(k for k in d if d[k])
                for a in keys:
                    if not d.get(a):
                        continue
                    for b in keys:
                        if b <= a or not d.get(b) or G[a, b] != -1:
                            continue
                        k = min(d[a], d[b])
                        d[a] -= k; d[b] -= k; d[SUM[(a, b)]] = d.get(SUM[(a, b)], 0) + k
                        joins += k; changed = True
                        if not d[a]:
                            break
            for k in [k for k in d if not d[k]]:
                del d[k]
    return {c: dict(d) for c, d in new.items() if d}, dots, emitted, joins


def run_pixels(c, join, tmax, state_cap, n_cap=None, keep_clouds=False):
    world = {(0, 0, 0, 0): {IDX[c]: 1}}
    world[(0, 0, 0, 0)][IDX[e8.neg(c)]] = 1
    rows, clouds = [], {}
    for t in range(0, tmax + 1):
        if t:
            world, dots, emitted, joins = step_pixels(world, t, join)
        else:
            dots = emitted = joins = 0
        N, mean, cov, mT, vT = stats(world)
        nstates = sum(len(d) for d in world.values())
        sp = defaultdict(int)
        for cc, d in world.items():
            sp[space(cc)] += sum(d.values())
        var = [cov[a][a] for a in range(3)]
        evals = sorted(np.linalg.eigvalsh(np.array([[float(x) for x in r] for r in cov])))
        rows.append(dict(t=t, N=N, dots=dots, emitted=emitted, joins=joins, pixels4=len(world), pixels3=len(sp), states=nstates,
                         r2=sum(var), var=var, evals=evals, mean=mean, mT=mT, vT=vT,
                         distinct=len({i for d in world.values() for i in d})))
        if keep_clouds:
            clouds[t] = sp
        if nstates > state_cap or (n_cap and N > n_cap):
            break
    return rows, world, clouds


t0 = time.time()
rowsP, worldP, cloudsP = run_pixels(A1, False, 120, 600000, keep_clouds=True)
say(f"  2a on pixels, exact, start alpha_1: carried to tick {rowsP[-1]['t']} (N = {rowsP[-1]['N']}, {rowsP[-1]['states']} occupied (pixel, root) pairs; {time.time() - t0:.0f} s)")
okN = all(r["N"] == R2A["alpha_1"][r["t"]]["N"] for r in rowsP)
say(f"    the count agrees with the count law at every tick: {okN}; N passes 3 million in tick {next((r['t'] for r in rowsP if r['N'] > 3e6), None)}")
say("    tick: N, occupied pixels (3 + 1), occupied points of space, rms radius (half cube sides), sd of each space axis, principal sd, centre, lattice time T mean and sd")
for r in rowsP:
    if r["t"] in (5, 10, 15, 20, 30, 40, 50, 60, 80, 100, 120) or r is rowsP[-1]:
        say(f"    {r['t']:3d}: N = {r['N']}, pixels {r['pixels4']}, points {r['pixels3']}, rms {math.sqrt(float(r['r2'])):.4f}, axes sd {[round(math.sqrt(float(v)), 3) for v in r['var']]}, "
            f"principal sd {[round(math.sqrt(max(e, 0)), 3) for e in r['evals']]}, centre {[round(float(m), 3) for m in r['mean']]}, T {float(r['mT']):.3f} +- {math.sqrt(float(r['vT'])):.3f}")

# exact moments for 300 ticks (the same rule, as sums: count, first and second moments of the link coordinates per root)
say("  the same rule as exact moments (count, sum of positions, sum of squares per root), to tick 300:")


def moments(c, tmax):
    Nn = [0] * NR; S = [[0] * 4 for _ in range(NR)]; Q = [[[0] * 4 for _ in range(4)] for _ in range(NR)]
    Nn[IDX[c]] = 1; Nn[IDX[e8.neg(c)]] = 1
    out = []
    for t in range(0, tmax + 1):
        if t:
            j = (t - 1) % 4
            N2 = [0] * NR; S2 = [[0] * 4 for _ in range(NR)]; Q2 = [[[0] * 4 for _ in range(4)] for _ in range(NR)]
            for i in range(NR):
                if not Nn[i]:
                    continue
                d = DOT[i]; p = PERM[i]
                if d:
                    tg = ITH if d > 0 else INTH; k = abs(d)
                    N2[tg] += k * Nn[i]
                    for a in range(4):
                        S2[tg][a] += k * S[i][a]
                        for b in range(4):
                            Q2[tg][a][b] += k * Q[i][a][b]
                N2[p] += Nn[i]
                for a in range(4):
                    S2[p][a] += S[i][a] - (d * Nn[i] if a == j else 0)
                    for b in range(4):
                        q = Q[i][a][b]
                        if d:
                            if a == j:
                                q -= d * S[i][b]
                            if b == j:
                                q -= d * S[i][a]
                            if a == j and b == j:
                                q += d * d * Nn[i]
                        Q2[p][a][b] += q
            Nn, S, Q = N2, S2, Q2
        N = sum(Nn)
        St = [sum(S[i][a] for i in range(NR)) for a in range(4)]
        Qt = [[sum(Q[i][a][b] for i in range(NR)) for b in range(4)] for a in range(4)]
        cov4 = [[Fr(Qt[a][b], N) - Fr(St[a], N) * Fr(St[b], N) for b in range(4)] for a in range(4)]
        cov3 = [[sum(E4[a][k] * E4[b][l] * cov4[a][b] for a in range(4) for b in range(4)) for l in range(3)] for k in range(3)]
        vT = sum(cov4[a][b] for a in range(4) for b in range(4))
        mean3 = [sum(E4[a][k] * Fr(St[a], N) for a in range(4)) for k in range(3)]
        out.append(dict(t=t, N=N, r2=sum(cov3[k][k] for k in range(3)), cov3=cov3, vT=vT, mT=Fr(sum(St), N), mean3=mean3))
    return out


MOM = moments(A1, 300)
okm = all(MOM[r["t"]]["r2"] == r["r2"] and MOM[r["t"]]["N"] == r["N"] for r in rowsP)
say(f"    agrees exactly with the pixel play at every tick it reached: {okm}")
for t in (30, 60, 120, 180, 240, 300):
    m = MOM[t]
    ev = sorted(np.linalg.eigvalsh(np.array([[float(x) for x in r] for r in m["cov3"]])))
    say(f"    tick {t:3d}: rms radius {math.sqrt(float(m['r2'])):.4f}; r^2/t = {float(m['r2']) / t:.5f}; principal variances over their mean {[round(e * 3 / float(m['r2']), 4) for e in ev]}; "
        f"centre {[round(float(x), 3) for x in m['mean3']]}; T mean {float(m['mT']):.3f}, sd {math.sqrt(float(m['vT'])):.3f}")
ts = np.array(range(60, 301)); r2 = np.array([float(MOM[t]["r2"]) for t in ts])
slope = np.polyfit(np.log(ts), np.log(r2), 1)[0] / 2
lin = np.polyfit(ts, r2, 1)
say(f"    rms radius ~ t^p over ticks 60..300: p = {slope:.4f}; r^2 = {lin[0]:.5f} t + {lin[1]:.4f} (a diffusion: the squared radius grows by a fixed amount a tick)")
RES["cloud"] = dict(power=float(slope), r2_per_tick=float(lin[0]), reached=rowsP[-1]["t"],
                    rows=[dict(t=r["t"], N=str(r["N"]), pixels4=r["pixels4"], pixels3=r["pixels3"], rms=math.sqrt(float(r["r2"]))) for r in rowsP])

# density profile at the last exact tick
last = rowsP[-1]; sp = cloudsP[last["t"]]
mean = [float(m) for m in last["mean"]]
r2s = float(last["r2"])
rad = [(math.sqrt(sum((x[k] - mean[k]) ** 2 for k in range(3))), n) for x, n in sp.items()]
Ntot = last["N"]
m4 = sum(n * r ** 4 for r, n in rad) / Ntot
say(f"  density profile at tick {last['t']} (space; about the centre): <r^4>/<r^2>^2 = {m4 / r2s ** 2:.4f} (a Gaussian ball: 5/3 = 1.6667; a uniform ball 25/21 = 1.19; a thin shell 1)")
sig = math.sqrt(r2s / 3)
edges_r = [0, 0.5, 1, 1.5, 2, 2.5, 3, 4, 99]
prof = []
for a, b in zip(edges_r[:-1], edges_r[1:]):
    frac = sum(n for r, n in rad if a * sig <= r < b * sig) / Ntot
    ga = math.erf(b / math.sqrt(2)) - math.sqrt(2 / math.pi) * b * math.exp(-b * b / 2) - (math.erf(a / math.sqrt(2)) - math.sqrt(2 / math.pi) * a * math.exp(-a * a / 2))
    prof.append((a, b, round(frac, 4), round(ga, 4)))
say(f"    share of the chi between a and b sigma (found, Gaussian ball): {prof}")
occ_r = max(r for r, n in rad)
say(f"    the farthest occupied point is at {occ_r:.2f} half cube sides ({occ_r / sig:.1f} sigma); the hull grows by hops (at most one a tick), the bulk by diffusion")
fw = sum(sum(d.values()) for c, d in worldP.items() if sum(c) > 0); bw = sum(sum(d.values()) for c, d in worldP.items() if sum(c) < 0)
say(f"    lattice time T = sum c: share with T > 0: {fw / Ntot:.4f}, T < 0: {bw / Ntot:.4f}, T = 0: {1 - (fw + bw) / Ntot:.4f}")
big = max(sp.values())
say(f"    the fullest point of space holds {big / Ntot:.4f} of all chi; the origin holds {sp.get((0, 0, 0), 0) / Ntot:.5f}")
RES["cloud"]["kurt"] = m4 / r2s ** 2

# 2b
say("\nRULE SET 2b (2a on pixels, and chi at one pixel with product -1 are replaced by their sum; greedy in the root list's order: an added choice)")
RES["rule2b"] = {}
R2B = {}
for name, c in STARTS.items():
    t0 = time.time()
    rowsB, worldB, _ = run_pixels(c, True, 80, 400000, n_cap=3 * 10 ** 6)
    R2B[name] = rowsB
    lr = rowsB[-1]
    say(f"  start {name}: carried to tick {lr['t']} (N = {lr['N']}; {lr['states']} (pixel, root) pairs; {time.time() - t0:.0f} s)")
    say(f"    N by tick: {[r['N'] for r in rowsB[:26]]}")
    say(f"    joins by tick: {[r['joins'] for r in rowsB[:26]]}")
    tl = lr["t"]
    say(f"    N(t)/N(t-1) over the last ten ticks: {[round(rowsB[t]['N'] / rowsB[t - 1]['N'], 4) for t in range(tl - 9, tl + 1)]}; mean factor over the last 20: {(rowsB[tl]['N'] / rowsB[tl - 20]['N']) ** (1 / 20):.5f}")
    say(f"    joins/dots over the last ten ticks: {[round(rowsB[t]['joins'] / max(1, rowsB[t]['dots']), 4) for t in range(tl - 9, tl + 1)]}; omega_w: {[round(rowsB[t]['dots'] / rowsB[t - 1]['N'], 4) for t in range(tl - 4, tl + 1)]}")
    kinds = Counter()
    for cc, d in worldB.items():
        for i, n in d.items():
            kinds[KIND[i]] += n
    say(f"    distinct roots at the end: {lr['distinct']}; share by kind: " + ", ".join(f"{k}: {v / lr['N']:.4f}" for k, v in kinds.most_common()))
    say(f"    rms radius at ticks 10, 20, 30, last: {[round(math.sqrt(float(rowsB[t]['r2'])), 3) for t in (10, 20, 30, tl) if t <= tl]}; occupied pixels at last: {lr['pixels4']}; "
        f"principal sd {[round(math.sqrt(max(e, 0)), 3) for e in lr['evals']]}")
    RES["rule2b"][name] = dict(reached=tl, N=[str(r["N"]) for r in rowsB], joins=[r["joins"] for r in rowsB],
                               factor=(rowsB[tl]["N"] / rowsB[tl - 20]["N"]) ** (1 / 20), distinct=lr["distinct"])

# ------------------------------------------------------------------------------------------------ through the wall
say("\nTHROUGH THE WALL (rule set 2a, start alpha_1; a reading: the world's shares as one place's shares)")
rows = R2A["alpha_1"]
T = 300
lnN = [math.log(r["N"]) for r in rows]
om = [None] + [float(r["omega"]) for r in rows[1:]]
ev = [0] + [r["dotted"] for r in rows[1:]]
for t in (5, 10, 20, 30, 60, 120, 300):
    o = Fr(rows[t]["omega"]); a = 1 - o
    say(f"  tick {t:3d}: omega_w = {float(o):.6f}, alpha_w = {float(a):.6f}, u = {float(o - a):+.6f}, clock N = alpha/omega = {float(a / o):.6f}, ruler (2 omega)^2 = {float(4 * o * o):.6f}")
say(f"  the shares settle (limit omega_w = {om_lim:.6f}): the ruler and the clock stop changing: by the ruler there is no expansion after the first day")


def Dk(lna, dtau, lo, hi):
    """H = d ln a / d tau, D = (dH/d tau)/H^2, k = -d ln H / d ln a, by central differences in ticks; means over ticks lo..hi"""
    H = {t: (lna[t + 1] - lna[t - 1]) / 2 / dtau[t] for t in range(2, T - 1)}
    Ds, ks = [], []
    for t in range(max(lo, 3), min(hi, T - 3) + 1):
        dH = (H[t + 1] - H[t - 1]) / 2 / dtau[t]
        Ds.append(dH / H[t] ** 2)
        dlna = (lna[t + 1] - lna[t - 1]) / 2
        ks.append(-(math.log(abs(H[t + 1])) - math.log(abs(H[t - 1]))) / 2 / dlna if dlna else float("nan"))
    return sum(Ds) / len(Ds), sum(ks) / len(ks)


lnruler = [0, 0] + [math.log(4 * om[t] ** 2) if om[t] else 0 for t in range(2, T + 1)]
lnr = [0] * 6 + [0.5 * math.log(float(MOM[t]["r2"])) for t in range(6, T + 1)]
scales = {"count^(1/3)": [x / 3 for x in lnN], "count": lnN, "cloud's rms radius": lnr}
times = {"ticks": [1.0] * (T + 1), "events per chi (d tau = omega_w dt)": [om[t] or 1e-9 for t in range(T + 1)],
         "all events of the world (d tau = events dt)": [float(ev[t]) or 1e-9 for t in range(T + 1)]}
RES["wall"] = {}
for tn, dt in times.items():
    for sn, la in scales.items():
        e = Dk(la, dt, 34, 60); m = Dk(la, dt, 100, 140); l = Dk(la, dt, 240, 296)
        say(f"  time: {tn}; scale: {sn}: D = (dH/dtau)/H^2 at ticks 34..60: {e[0]:+.4f}, 100..140: {m[0]:+.4f}, 240..296: {l[0]:+.4f}; k in H ~ T^k (T ~ 1/scale): {e[1]:+.3f}, {m[1]:+.3f}, {l[1]:+.3f}")
        RES["wall"][f"{tn} | {sn}"] = dict(D=[e[0], m[0], l[0]], k=[e[1], m[1], l[1]])
say("  needed (CRY-1570): D = -2 early (k = 2), -3/2 later, about -0.47 now (a change from slowing to speeding up).")
say(f"  the observer's time in events per chi: tau = sum omega_w: at tick 300: {sum(om[1:]):.3f}; N(tau) = exp({math.log(lam) / om_lim:.5f} tau) late: exponential; per world event the count gains {1 / (om_lim / (lam - 1)):.6f} chi")
say(f"  doublings: 10^61 = 2^{61 / math.log10(2):.1f}; the count doubles every {math.log(2) / math.log(lam):.4f} ticks: 2^203 after {203 * math.log(2) / math.log(lam):.1f} ticks = {203 * math.log(2) / math.log(lam) / 30:.2f} days")

# ------------------------------------------------------------------------------------------------ page data
PT = rowsP[-1]["t"]
clouds = []
for t in range(PT + 1):
    sp = cloudsP[t]
    top = sorted(sp.items(), key=lambda kv: -kv[1])[:500]
    clouds.append([[x[0], x[1], x[2], round(math.log10(n), 2)] for x, n in top])
page = dict(T=PT, lam=lam, omega_lim=om_lim,
            N=[round(math.log10(r["N"]), 4) for r in rows[:PT + 1]],
            EV=[round(math.log10(r["dotted"]), 4) if r.get("dotted") else None for r in rows[:PT + 1]],
            Nraw=[str(r["N"]) for r in rows[:PT + 1]], EVraw=[str(r.get("dotted", 0)) for r in rows[:PT + 1]],
            NB=[round(math.log10(r["N"]), 4) for r in R2B["alpha_1"]],
            om=[None] + [round(float(r["omega"]), 5) for r in rows[1:PT + 1]],
            rms=[round(math.sqrt(float(r["r2"])), 4) for r in rowsP], pix=[r["pixels3"] for r in rowsP], pix4=[r["pixels4"] for r in rowsP],
            graph=PAGE_GRAPH, clouds=clouds)
json.dump(page, open(os.path.join(HERE, "page_data.json"), "w"), separators=(",", ":"))
json.dump(RES, open(os.path.join(HERE, "results.json"), "w"), indent=1, default=str)
say(f"\nwrote page_data.json ({os.path.getsize(os.path.join(HERE, 'page_data.json'))} bytes), results.json")
OUT.close()
