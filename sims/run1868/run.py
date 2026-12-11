#!/usr/bin/env python3
"""Run 1868: tick-invariant chiral sets (unions of W-rings), anomaly-free; W^5, W^6; Fourier modes on the ring of five; reading B; leftovers.
Exact (integers, Fractions). Writes only inside sims/run1868. No Lean, no git."""
import sys, json, collections, itertools, time, io, re, contextlib, math
sys.dont_write_bytecode = True
from pathlib import Path
D = Path(__file__).resolve().parent
ROOTD = "<local-path>"
# ---- reuse the preamble of run 1866 (turns, g0, labels, ring of five); its prints are suppressed
src = open(ROOTD + "/sims/run1866/run.py").read().split('say("\\n== 0. W\'s own ring')[0]
ns = {"__name__": "r66", "__file__": ROOTD + "/sims/run1866/run.py"}
with contextlib.redirect_stdout(io.StringIO()): exec(src, ns)
globals().update({k: v for k, v in ns.items() if not k.startswith('__')})
D = Path(__file__).resolve().parent
OUT = []; RES = {}
def say(*a):
    s = " ".join(str(x) for x in a); print(s, flush=True); OUT.append(s)
T0 = time.time()
LB = ln9.RB['labels']

# ---------------- groups (colour chain a,b; weak root sw; hypercharge vector Y) for readings A and B
def chain(Sx):
    Sx = sorted(Sx); a = Sx[0]; b = [x for x in Sx if PR[a, x] == -1][0]; return a, b
def clockset(M, n):
    Pm = sum(mpow(M, k) for k in range(n)); return [i for i in range(N) if not (Pm @ R[i]).any()]
a_c, b_c = chain(clockset(W, 3))
gam_i = [i for i in range(N) if (W @ R[i] == -R[i]).all()][0]
GA = dict(a=a_c, b=b_c, sw=gam_i, Y=YAv)
a2r = IDX[(0, 1, 0, 0, 0, 0, 0, 0)]; a1r = IDX[(1, 0, 0, 0, 0, 0, 0, 0)]; a3r = IDX[(0, 0, 1, 0, 0, 0, 0, 0)]
YBv = tuple(ln9.RB['Yv'])
GB = dict(a=a1r, b=a3r, sw=a2r, Y=YBv)
def root_data(G):
    out = []
    for i in range(N):
        p = int(PR[i, G['a']]); q = int(PR[i, G['b']])
        x = p + 2 * q; y = fip(R[i], G['Y']); t = int(PR[i, G['sw']])
        out.append(dict(p=p, q=q, x=x, y=y, t=t, rv=tuple(int(v) for v in R[i])))
    return out
FLIP = {'A': True, 'B': False}
def colclass(p, q, flip=False):
    if flip: p, q = -p, -q
    # Dynkin labels of the colour chain a,b are (<r,a>, <r,b>) with <a,b> = -1
    if (p, q) == (0, 0): return '1'
    if (p, q) in ((1, 0), (-1, 1), (0, -1)): return '3'
    if (p, q) in ((0, 1), (1, -1), (-1, 0)): return '3b'
    return '8'
def contrib(d):
    return (Fr(d['x'] ** 3, -6), d['y'] * Fr(d['x'] ** 2, 6), d['y'] * Fr(d['t'] ** 2, 2), d['y'] ** 3, d['y'])   # su3^3, su3^2 Y, su2^2 Y, Y^3, grav
def key_of(d, flip=False):
    cc = colclass(d['p'], d['q'], flip); wk = {0: '1', 1: '2', -1: '2', 2: '3', -2: '3'}.get(d['t'], '?')
    return (cc, wk, d['y'])
CONJC = {'1': '1', '3': '3b', '3b': '3', '8': '8'}
def conj(k): return (CONJC[k[0]], k[1], -k[2])
def canon(k, d=None):
    kc = conj(k)
    if k in SMN and kc not in SMN: return (k, 1)
    if kc in SMN and k not in SMN: return (kc, -1)
    if kc == k:     # self-conjugate class: sign from the root's weight (p, q, t)
        w = tuple(int(v) for v in d['rv']); return (k, 1 if w > tuple(-v for v in w) else -1)
    return (k, 1) if (str(k) <= str(kc)) else (kc, -1)
SMN = {('3', '2', Fr(1, 6)): 'Q', ('3b', '1', Fr(-2, 3)): 'u^c', ('3b', '1', Fr(1, 3)): 'd^c', ('1', '2', Fr(-1, 2)): 'L', ('1', '1', Fr(1)): 'e^c', ('1', '1', Fr(0)): 'nu^c/1', ('3', '2', Fr(-5, 6)): 'X', ('8', '1', Fr(0)): 'gluon', ('1', '3', Fr(0)): 'W3'}
def kname(k):
    if k in SMN: return SMN[k]
    if conj(k) in SMN: return SMN[conj(k)] + 'bar'
    return str(k)
def netname(ck): return kname(ck)

READ = {}
for nm, G in (("A", GA), ("B", GB)):
    dd = root_data(G); READ[nm] = dict(G=G, d=dd, c=[contrib(x) for x in dd], k=[key_of(x, FLIP[nm]) for x in dd])
# check A against the labels of run 1866
assert all(READ['A']['k'][i][2] == LA[i]['Y'] for i in range(N))
chk = collections.Counter((KIND[i], kname(READ['A']['k'][i])) for i in range(N))
say("check reading A: (kind, charge-name) pairs:", dict(chk))
M_B = [i for i in range(N) if (LB[i]['copy'] or 0) > 0]
anomB = [sum(READ['B']['c'][i][j] for i in M_B) for j in range(5)]
say("check reading B: M_B (64 roots) anomaly sums (su3^3, su3^2Y, su2^2Y, Y^3, grav):", [str(x) for x in anomB], "; doublet roots t^2/2 sum:", sum(Fr(READ['B']['d'][i]['t'] ** 2, 2) for i in M_B))
say("   B key names on M_B:", dict(collections.Counter(kname(READ['B']['k'][i]) for i in M_B)))

# ---------------- rings of a turn
def rings_of(p):
    seen = np.zeros(N, bool); out = []
    for i in range(N):
        if seen[i]: continue
        r = []; j = i
        while not seen[j]: seen[j] = True; r.append(j); j = int(p[j])
        out.append(r)
    return out
Wp = perm(W); Hp = perm(H)
RW = rings_of(Wp)
say("\n== 1. the rings of W:", len(RW), "rings; lengths", sorted(len(r) for r in RW))
involved_ = None
Y5 = [[int(5 * v) for v in l['yp']] for l in LA]
def involved(v5):
    a = sorted(set(abs(x) for x in v5))
    if 5 in a: return tuple(i for i in range(5) if abs(v5[i]) == 5)
    if 4 in a: return tuple(i for i in range(5) if abs(v5[i]) == 4)
    if 3 in a: return tuple(i for i in range(5) if abs(v5[i]) == 3)
    return ()
SET = [involved(y) for y in Y5]
okshift = all(set(SET[int(Wp[i])]) == set((a + 1) % 5 for a in SET[i]) for i in range(N) if SET[i])
say("W shifts the place set by +1 (mod 5) on every root that has one:", okshift, "; roots with no place set:", [(KIND[i]) for i in range(N) if not SET[i]].__len__(), dict(collections.Counter(KIND[i] for i in range(N) if not SET[i])))
ringof = {}
for ri, r in enumerate(RW):
    for i in r: ringof[i] = ri
opp = {}
for ri, r in enumerate(RW):
    opp[ri] = ringof[int(NEG[r[0]])]
    assert all(ringof[int(NEG[i])] == opp[ri] for i in r)
selfopp = [ri for ri in range(len(RW)) if opp[ri] == ri]
pairs = sorted(set(tuple(sorted((ri, opp[ri]))) for ri in range(len(RW)) if opp[ri] != ri))
say("self-opposite rings:", selfopp, "; opposite pairs:", pairs)
RINGINFO = []
for ri, r in enumerate(RW):
    kinds = collections.Counter(KIND[i] for i in r)
    fs = collections.Counter(LA[i]['f'] for i in r)
    seq = [SET[i] for i in r[:10]]
    pl = collections.Counter(q for i in r for q in SET[i])
    nm = collections.Counter(kname(READ['A']['k'][i]) for i in r)
    adj = None
    if all(len(SET[i]) == 2 for i in r): adj = collections.Counter('adj' if (SET[i][1] - SET[i][0]) % 5 in (1, 4) else 'nonadj' for i in r)
    RINGINFO.append(dict(ring=ri, length=len(r), kinds=dict(kinds), f=dict(fs), places_hit=dict(pl), first_sets=[list(s) for s in seq], charges=dict(nm), opp=opp[ri], pairtype=None if adj is None else dict(adj)))
    say(f"  ring {ri:2} len {len(r):2} kinds {dict(kinds)} f {dict(fs)} charges {dict(nm)} opp {opp[ri]:2} places(count) {dict(sorted(pl.items()))}" + ("" if adj is None else f" pairs {dict(adj)}") + f" first sets {seq[:6]}")
RES['rings'] = RINGINFO
# orbits of W on the places, pairs, triples
def orbit_sets(k):
    seenS = set(); orbs = []
    for s in itertools.combinations(range(5), k):
        if s in seenS: continue
        o = []; cur = s
        while cur not in seenS: seenS.add(cur); o.append(cur); cur = tuple(sorted((a + 1) % 5 for a in cur))
        orbs.append(o)
    return orbs
for k in (1, 2, 3):
    ob = orbit_sets(k); say(f"orbits of the 5-cycle on {k}-sets of places:", [(len(o), o[0]) for o in ob])
RES['place_orbits'] = {k: [[list(s) for s in o] for o in orbit_sets(k)] for k in (1, 2, 3)}

# ---------------- generic: unions of rings, assignments, anomaly sums
def ring_vec(rl, rd):
    c = [sum(rd['c'][i][j] for i in rl) for j in range(5)]
    wit2 = sum(rd['d'][i]['t'] ** 2 for i in rl)            # = 2 * (sum t^2 / 2)
    net = collections.Counter()
    for i in rl:
        ck, s = canon(rd['k'][i], rd['d'][i])
        if conj(ck) == ck: continue          # self-conjugate classes (gluon, W3, singlets): no net chirality under the SM group
        net[ck] += s
    return c, wit2, net
SMREFL = {nm: [perm(refl(R[x])) for x in (READ[nm]['G']['a'], READ[nm]['G']['b'], READ[nm]['G']['sw'])] for nm in READ}
def closure_blocks(orbits, nm):
    idx = {}
    for oi, o in enumerate(orbits):
        for i in o: idx[i] = oi
    par_ = list(range(len(orbits)))
    def fnd(x):
        while par_[x] != x: par_[x] = par_[par_[x]]; x = par_[x]
        return x
    for pp in SMREFL[nm]:
        for i in range(N):
            a, b = fnd(idx[i]), fnd(idx[int(pp[i])])
            if a != b: par_[a] = b
    bl = collections.defaultdict(list)
    for oi, o in enumerate(orbits): bl[fnd(oi)] += o
    return list(bl.values())
def lcm_den(vals):
    L = 1
    for v in vals: L = L * Fr(v).denominator // math.gcd(L, Fr(v).denominator)
    return L
def build(orbits, rd):
    """orbits: list of root lists closed under W^k; returns pairs [(Ri, Rj)] (opposites; self-opposite listed alone)."""
    idx = {}
    for oi, o in enumerate(orbits):
        for i in o: idx[i] = oi
    opo = {}
    for oi, o in enumerate(orbits): opo[oi] = idx[int(NEG[o[0]])]
    prs = sorted(set(tuple(sorted((oi, opo[oi]))) for oi in range(len(orbits)) if opo[oi] != oi))
    so = [oi for oi in range(len(orbits)) if opo[oi] == oi]
    return prs, so
def pair_table(orbits, prs, rd):
    cols = []
    for (o1, o2) in prs:
        c1, w1, n1 = ring_vec(orbits[o1], rd); c2, w2, n2 = ring_vec(orbits[o2], rd)
        assert all(c1[j] == -c2[j] for j in range(5)), "anomaly of the opposite ring must be minus"
        assert w1 == w2
        assert all(n1[k] == -n2.get(k, 0) for k in set(n1) | set(n2)) 
        cols.append((c1, w1, n1, len(orbits[o1])))
    return cols
def enum_all(orbits, rd, tag, nm='A', closed=True):
    if closed: orbits = closure_blocks(orbits, nm)
    prs, so = build(orbits, rd)
    cols = pair_table(orbits, prs, rd)
    p = len(prs)
    if p == 0:
        say(f"[{tag}] {len(orbits)} blocks after SM closure, no opposite pairs (everything merges into self-opposite blocks): no chiral set"); return dict(rows=[], prs=prs, so=so)
    L = lcm_den([x for c in cols for x in c[0]])
    A = np.array([[int(x * L) for x in c[0]] for c in cols], dtype=np.int64)          # p x 5
    wt = np.array([c[1] for c in cols], dtype=np.int64)
    keys = sorted(set(k for c in cols for k in c[2]), key=str)
    NetM = np.array([[c[2].get(k, 0) for k in keys] for c in cols], dtype=np.int64)    # p x K
    size = np.array([c[3] for c in cols])
    E = np.array(list(itertools.product((0, 1, -1), repeat=p)), dtype=np.int8) if p else np.zeros((1, 0), np.int8)
    an = E.astype(np.int64) @ A
    absE = np.abs(E).astype(np.int64)
    w4 = (absE @ wt) % 4          # sum t^2 mod 4  <=> doublet-count parity
    free = (an == 0).all(axis=1) & (w4 == 0)
    net = E.astype(np.int64) @ NetM
    chiral = (net != 0).any(axis=1)
    sup = absE @ size
    sel = np.where(free & chiral)[0]
    say(f"[{tag}] {len(orbits)} orbits, {len(prs)} opposite pairs, {len(so)} self-opposite; {len(E)} assignments; anomaly-free: {int(free.sum())}; anomaly-free with nonzero net content: {len(sel)}")
    res = collections.defaultdict(list)
    for s in sel:
        res[tuple(int(v) for v in net[s])].append(int(s))
    rows = []
    for nt, lst in sorted(res.items(), key=lambda kv: (sum(abs(x) for x in kv[0]))):
        content = {netname(k): v for k, v in zip(keys, nt) if v}
        rows.append(dict(net=content, n_assign=len(lst), min_roots=int(min(sup[l] for l in lst)), example=[int(x) for x in E[lst[0]]]))
    return dict(prs=prs, so=so, keys=keys, E=E, net=net, free=free, chiral=chiral, sup=sup, rows=rows, A=A, wt=wt, NetM=NetM, size=size)
def show_rows(r, lim=60):
    for row in r['rows'][:lim]:
        say("   net", row['net'], " #assign", row['n_assign'], " min support (roots)", row['min_roots'])
    if len(r['rows']) > lim: say("   ...", len(r['rows']) - lim, "more")
def gens_of(content):
    d = dict(content)
    def g(n, per): return Fr(abs(d.get(n, 0)), per) if (n in d or n + 'bar' in d) else 0
    return d
say("\n== 2. unions of W-rings, reading A (3 options per opposite pair)")
resW = enum_all(RW, READ['A'], "W, A", 'A')
resW_raw = enum_all(RW, READ['A'], "W, A (not SM-closed)", 'A', closed=False)
show_rows(resW)
RES['W_A'] = resW['rows']
# tick-invariance under other clocks: invariance of the chosen sets
def chosen_roots(orbits, r, e):
    ch = []
    for (o1, o2), ev in zip(r['prs'], e):
        if ev == 1: ch += orbits[o1]
        elif ev == -1: ch += orbits[o2]
    return set(ch)
inv_tests = {"W7^4 (E7 clock of 3)": perm(W74), "W6^3 (E6 clock of 2)": perm(W63), "W6^2 (E6 clock of 3)": perm(W62), "H7^4": perm(H74)}
say("\ninvariance of the anomaly-free chiral sets of W-rings under other clocks:")
inv_rows = []
for row in resW['rows']:
    pass
sel_all = np.where(resW['free'] & resW['chiral'])[0]
cnt = collections.Counter()
for s in sel_all:
    ch = chosen_roots(RW, resW, resW['E'][s])
    for nm, pp in inv_tests.items():
        if all(int(pp[i]) in ch for i in ch): cnt[nm] += 1
say("  among", len(sel_all), "anomaly-free chiral assignments, invariant under:", dict(cnt))
RES['W_A_invariance_other_clocks'] = dict(cnt)
# the inverter: image ring of R under c (b -> -b): ring -> opposite ring for 17 rings. Here we test the weaker, relevant thing: is each chosen set's conjugate (the antimatter set) also a union of rings: always. Report that W-ring sets are closed under -1 composition.

# ---------------- W^5 and W^6: unions of their orbits
def orbits_of_perm(p):
    return rings_of(p)
def meet_in_middle(orbits, rd, tag, nm='A', closed=True, cap=6_000_000):
    nraw = len(orbits)
    if closed: orbits = closure_blocks(orbits, nm)
    say(f'   [{tag}] orbits {nraw} -> SM-closed blocks {len(orbits)} (block lengths {dict(sorted(collections.Counter(len(o) for o in orbits).items()))})')
    prs, so = build(orbits, rd); cols = pair_table(orbits, prs, rd)
    L = lcm_den([x for c in cols for x in c[0]])
    keys = sorted(set(k for c in cols for k in c[2]), key=str)
    grp = collections.Counter()
    for c in cols:
        grp[(tuple(int(x * L) for x in c[0]), c[1], tuple(c[2].get(k, 0) for k in keys), c[3])] += 1
    from math import comb
    states = {(tuple([0] * 5), 0, tuple([0] * len(keys))): [1, 0]}
    capped = False
    for (an, w, nt, sz), m in sorted(grp.items(), key=lambda kv: -kv[1]):
        opts = []
        for a_ in range(m + 1):
            for b_ in range(m - a_ + 1):
                e = a_ - b_; nz = a_ + b_
                opts.append((e, nz, comb(m, a_) * comb(m - a_, b_)))
        new = {}
        for (sa, sw_, sn), (cnt, sup) in states.items():
            for e, nz, ways in opts:
                k2 = (tuple(x + e * y for x, y in zip(sa, an)), (sw_ + nz * w) % 4, tuple(x + e * y for x, y in zip(sn, nt)))
                v = new.get(k2)
                sp = sup + nz * sz
                if v is None: new[k2] = [cnt * ways, sp]
                else:
                    v[0] += cnt * ways
                    if sp < v[1]: v[1] = sp
        states = new
        if len(states) > cap: capped = True; break
    say(f"[{tag}] {len(orbits)} orbits, {len(prs)} opposite pairs in {len(grp)} identical-column groups, {len(so)} self-opposite; DP states {len(states)}{' (CAPPED: result invalid)' if capped else ''}")
    res = {}; nfree = 0
    for (sa, sw_, sn), (cnt, sup) in states.items():
        if any(sa) or sw_ != 0: continue
        nfree += cnt
        if any(sn): res[sn] = (cnt, sup)
    say(f"   anomaly-free assignments: {nfree}; with nonzero SM net content: {sum(c for c, _ in res.values())} in {len(res)} distinct net contents")
    rows = []
    for nt, (c, sup) in sorted(res.items(), key=lambda kv: (sum(abs(x) for x in kv[0]), kv[0])):
        rows.append(dict(net={netname(k): v for k, v in zip(keys, nt) if v}, n_assign=c, min_roots=sup))
    return dict(rows=rows, prs=prs, nfree=nfree, capped=capped, keys=keys)
def summarize_gen(row):
    n = row['net']
    return n
for pw in (5, 6):
    Mp = perm(mpow(W, pw)); orbs = orbits_of_perm(Mp)
    say(f"\n== 2b. unions of orbits of W^{pw}: orbit lengths", dict(collections.Counter(len(o) for o in orbs)))
    r = meet_in_middle(orbs, READ['A'], f"W^{pw}, A")
    RES[f'W{pw}_A_n'] = dict(nfree=r['nfree'], n_contents=len(r['rows']), capped=r['capped'])
    # classify contents: Q-count etc
    def gen_pattern(row):
        n = {k: abs(v) for k, v in row['net'].items()}
        return n
    sm_only = [row for row in r['rows'] if set(k.replace('bar', '') for k in row['net']) <= {'Q', 'u^c', 'd^c', 'L', 'e^c', 'nu^c/1'}]
    say(f"   of which SM-matter-only contents (Q, u^c, d^c, L, e^c, singlet; no X, gluon, W3, exotic): {len(sm_only)}")
    full = [row for row in sm_only if (lambda n: len(n) >= 5 and n.get('Q', n.get('Qbar', 0)) != 0 and abs(n.get('Q', n.get('Qbar', 0))) % 6 == 0 and abs(n.get('Q', n.get('Qbar', 0))) // 6 * 3 == abs(n.get('u^c', n.get('u^cbar', 0))) and abs(n.get('Q', n.get('Qbar', 0))) // 6 * 3 == abs(n.get('d^c', n.get('d^cbar', 0))) and abs(n.get('Q', n.get('Qbar', 0))) // 6 * 2 == abs(n.get('L', n.get('Lbar', 0))) and abs(n.get('Q', n.get('Qbar', 0))) // 6 == abs(n.get('e^c', n.get('e^cbar', 0))))(row['net'])]
    gcount = collections.Counter(abs(row['net'].get('Q', row['net'].get('Qbar', 0))) // 6 for row in full)
    say(f"   contents that are g whole generations (6g Q, 3g u^c, 3g d^c, 2g L, g e^c, any singlets), by g:", dict(sorted(gcount.items())))
    for row in full[:12]: say("      ", row['net'], "#assign", row['n_assign'], "min roots", row['min_roots'])
    other_ = [row for row in r['rows'] if row not in full][:15]
    say("   a few other anomaly-free chiral contents (smallest first):")
    for row in other_: say("      ", row['net'], "#assign", row['n_assign'], "min roots", row['min_roots'])
    RES[f'W{pw}_A_gens'] = dict(gcount)
    RES[f'W{pw}_A_rows_first'] = r['rows'][:40]
    RES[f'W{pw}_A_full_gens'] = [dict(net=row['net'], n_assign=row['n_assign'], min_roots=row['min_roots']) for row in full]
say("time", round(time.time() - T0, 1), "s")
# ---------------- 3. Fourier modes
say("\n== 3. Fourier modes of the ring of five")
zeta_classes = {"k=0": [0], "k=+-1": [1, 4], "k=+-2": [2, 3]}
# permutation modules: tens (5 places), pairs (10): adjacent orbit and non-adjacent orbit, each the regular rep of C5
dimT = {c: len(ks) for c, ks in zeta_classes.items()}
dimP_adj = dimT; dimP_non = dimT
# characters: multiplicity of eigenvalue zeta^k in a regular rep = 1
for c in zeta_classes: say(f"  class {c}: tens (Q+u^c+e^c, 10 fermions per place) dim {dimT[c]}; five-bars (d^c + L, 5 fermions per pair): adjacent orbit dim {dimP_adj[c]}, non-adjacent orbit dim {dimP_non[c]}; n_10 - n_5bar over both orbits = {dimT[c] - dimP_adj[c] - dimP_non[c]}")
# per-fermion anomaly of a ten and of a five-bar under (C_A, gamma, Y_A): from a single place / pair
def anom_of(ids):
    out = [sum(READ['A']['c'][i][j] for i in ids) for j in range(5)]; return [str(x) for x in out]
ten0 = [i for i in range(N) if SET[i] == (0,) and KIND[i] in ('Q', 'u^c', 'e^c')]
pr01 = [i for i in range(N) if SET[i] == (0, 1) and KIND[i] in ('d^c', 'L')]
pr02 = [i for i in range(N) if SET[i] == (0, 2) and KIND[i] in ('d^c', 'L')]
say("  a ten at one place:", len(ten0), "roots, anomaly", anom_of(ten0), "; a five-bar on adjacent pair (0,1):", len(pr01), anom_of(pr01), "; on non-adjacent (0,2):", len(pr02), anom_of(pr02))
adjpair = sum(1 for i in range(N) if SET[i] and len(SET[i]) == 2 and KIND[i] in ('d^c', 'L') and (SET[i][1] - SET[i][0]) % 5 in (1, 4))
nonpair = sum(1 for i in range(N) if SET[i] and len(SET[i]) == 2 and KIND[i] in ('d^c', 'L') and (SET[i][1] - SET[i][0]) % 5 in (2, 3))
say("  five-bar roots on adjacent pairs:", adjpair, "; on non-adjacent:", nonpair)
# do the d^c/L of a pair give a full five-bar under SU(5)_still
say("  anomaly (SU(3)^3,...) per mode class = (n_10 - n_5bar) x (anomaly of a ten): class sums:", {c: dimT[c] - 2 * dimP_adj[c] for c in zeta_classes}, "; total over the three classes:", sum(dimT[c] - 2 * dimP_adj[c] for c in zeta_classes), "(= 5 tens - 10 five-bars)")
for adjx in ("adjacent", "non-adjacent", "both"):
    n5 = {"adjacent": 1, "non-adjacent": 1, "both": 2}[adjx]
    say(f"  per class with tens + {adjx} five-bars: n_10 - n_5bar =", {c: dimT[c] - n5 * dimP_adj[c] for c in zeta_classes})
RES['fourier'] = dict(classes=dimT, ten_anomaly=anom_of(ten0), fivebar_adj=anom_of(pr01), fivebar_non=anom_of(pr02))
# do 1 + 2 + 2 give generations: the real class k=0 with one adjacent-orbit zero mode: one ten + one five-bar = one generation (zero mode of the ring of five)
say("  a generation per class: class 0 holds one ten and (per orbit) one five-bar: ONE complete generation of 15 (the Z5-invariant combination); class +-1 and class +-2 each hold two tens and two five-bars per orbit: TWO generations each: 1 + 2 + 2 = 5, with five-bars of one orbit; the second orbit is the surplus of 5 five-bars")

# ---------------- 4. reading B
say("\n== 4. reading B (old labels): rings of H, rings of W, under the old (colour, weak, Y); M_B")
RH = rings_of(Hp)
say("H rings:", len(RH), "lengths", sorted(len(r) for r in RH))
setM = set(M_B); setMm = set(int(NEG[i]) for i in M_B); setM128 = setM | setMm
def union_test(rings, nm):
    inside = [r for r in rings if set(r) <= setM]; meets = [r for r in rings if set(r) & setM and not set(r) <= setM]
    ins128 = [r for r in rings if set(r) <= setM128]; meets128 = [r for r in rings if set(r) & setM128 and not set(r) <= setM128]
    say(f"  {nm}: rings wholly inside M_B(64): {len(inside)} (roots {sum(len(r) for r in inside)}); meeting M_B partly: {len(meets)}; vs M_B u -M_B (128): inside {len(ins128)} ({sum(len(r) for r in ins128)} roots), partly {len(meets128)}")
    return dict(inside64=len(inside), partly64=len(meets), inside128=len(ins128), partly128=len(meets128), roots_inside128=sum(len(r) for r in ins128))
RES['MB_union'] = {'H': union_test(RH, 'H-rings'), 'W': union_test(RW, 'W-rings')}
resHB = enum_all(RH, READ['B'], "H, B (SM_B-closed blocks)", 'B'); show_rows(resHB, 30)
resHBr = enum_all(RH, READ['B'], "H, B (raw rings)", 'B', closed=False); show_rows(resHBr, 30)
resWB = enum_all(RW, READ['B'], "W, B (SM_B-closed blocks)", 'B'); show_rows(resWB, 30)
resWBr = enum_all(RW, READ['B'], "W, B (raw rings)", 'B', closed=False); show_rows(resWBr, 30)
resHA = enum_all(RH, READ['A'], "H, A", 'A'); show_rows(resHA, 12)
RES['H_B'] = resHB['rows']; RES['W_B'] = resWB['rows']; RES['H_A'] = resHA['rows']; RES['H_B_raw'] = resHBr['rows']; RES['W_B_raw'] = resWBr['rows']
# per-ring kinds under B for H rings
for ri, r in enumerate(RH):
    nm = collections.Counter(kname(READ['B']['k'][i]) for i in r); inm = len([i for i in r if i in setM128])
    RES.setdefault('H_ring_B', []).append(dict(len=len(r), in_M128=inm, names=dict(nm)))
say("H rings under B: (len, roots in the 128 matter roots, charge names):", [(len(r), len([i for i in r if i in setM128]), dict(collections.Counter(kname(READ['B']['k'][i]) for i in r))) for r in RH][:23])
# net content of M_B-copies: how many copies in each H ring
ringofH = {}
for ri, r in enumerate(RH):
    for i in r: ringofH[i] = ri
cop = collections.Counter((ringofH[i], LB[i]['copy']) for i in M_B)
say("H-ring x copy occupation of the 64 matter roots:", dict(sorted(cop.items())))
RES['H_ring_copy'] = {str(k): v for k, v in cop.items()}

# ---------------- 5. leftovers of the three-generation set on the triple {0,1,2}
say("\n== 5. leftovers of the 45 (three generations on the triple {0,1,2}, run 1866)")
MAT = [i for i in range(N) if KIND[i] in ('Q', 'u^c', 'd^c', 'L', 'e^c')]
chosen = [i for i in MAT if SET[i] and set(SET[i]) <= {0, 1, 2}]
say("chosen:", len(chosen), dict(collections.Counter(KIND[i] for i in chosen)))
chs = set(chosen); conjs = set(int(NEG[i]) for i in chosen)
left = [i for i in range(N) if i not in chs and i not in conjs]
say("leftover (not chosen, not their conjugates):", len(left), "; closed under -1:", all(int(NEG[i]) in set(left) for i in left))
# groups: SM colour chain (a_c,b_c), weak sw=gamma, turning: SU(3)_fam on places 0,1,2: roots r01,r12; SU(2)' on 3,4: r34
r01, r12, r34 = RRW[(0, 1)], RRW[(1, 2)], RRW[(3, 4)]
def fam(i): return (int(PR[i, r01]), int(PR[i, r12]), int(PR[i, r34]))
def Zch(i): return Fr(sum(Y5[i][a] for a in range(3)), 5)    # 5*... sum of yp over the triple (U(1)')
simple_refl = [refl(R[x]) for x in (a_c, b_c, gam_i, r01, r12, r34)]
Pm = [perm(m) for m in simple_refl]
# multiplets: connected components under the reflections in SM colour, weak, family, SU(2)'
par = list(range(N))
def find(x):
    while par[x] != x: par[x] = par[par[x]]; x = par[x]
    return x
for pp in Pm:
    for i in range(N):
        a, b = find(i), find(int(pp[i]))
        if a != b: par[a] = b
comps = collections.defaultdict(list)
for i in left: comps[find(i)].append(i)
def label_comp(c):
    ks = collections.Counter(kname(READ['A']['k'][i]) for i in c); fs = collections.Counter(tuple(abs(v) for v in fam(i)[:2]) for i in c)
    return dict(size=len(c), SM=dict(ks), fam_su3_weights_abs=dict(fs), su2p=sorted(set(abs(fam(i)[2]) for i in c)), Y=sorted(set(str(READ['A']['d'][i]['y']) for i in c)), Zp=sorted(set(str(Zch(i)) for i in c)))
cl = [label_comp(c) for c in comps.values()]
cl.sort(key=lambda d: (-d['size'], str(d)))
say("leftover multiplets (components under SM colour, weak, family and SU(2)' reflections): ", len(cl))
for d in cl: say("  ", d)
RES['leftover_components'] = cl
# opposite of each component: pairs vector-like?
compid = {}
for ci, c in enumerate(comps.values()):
    for i in c: compid[i] = ci
oppc = collections.Counter()
for ci, c in enumerate(comps.values()): oppc[(ci, compid[int(NEG[c[0]])])] += 1
say("each leftover multiplet's conjugate multiplet is another (or the same) leftover multiplet: pairs (self-conjugate count / paired count):", sum(1 for (a, b) in oppc if a == b), sum(1 for (a, b) in oppc if a != b))
# anomalies of the chosen 45: SM six sums; SU(3)_fam^3
an45 = [sum(READ['A']['c'][i][j] for i in chosen) for j in range(5)]
say("45: SM anomalies (su3^3, su3^2Y, su2^2Y, Y^3, grav):", [str(x) for x in an45], "; doublets t^2/2:", sum(Fr(READ['A']['d'][i]['t'] ** 2, 2) for i in chosen))
def su3fam(ids):
    tot = Fr(0)
    for i in ids:
        a, b, _ = fam(i); x = a + 2 * b; tot += Fr(x ** 3, -6)
    return tot
say("45: SU(3)_family^3 anomaly sum:", su3fam(chosen), "; of the leftover 150:", su3fam(left), "; of the 55 matter roots outside the triple:", su3fam([i for i in MAT if i not in chs]))
fam_content = collections.Counter((kname(READ['A']['k'][i]), tuple(fam(i)[:2])) for i in chosen)
say("45 by (SM name, family SU(3) Dynkin labels):", dict(sorted(fam_content.items(), key=str)))
RES['an45'] = [str(x) for x in an45]
say("time", round(time.time() - T0, 1), "s")
(D / "out.txt").write_text("\n".join(OUT) + "\n")
def san(o):
    if isinstance(o, dict): return {str(k): san(v) for k, v in o.items()}
    if isinstance(o, (list, tuple, set)): return [san(v) for v in o]
    if isinstance(o, (np.integer,)): return int(o)
    if isinstance(o, (int, float, str, bool)) or o is None: return o
    return str(o)
json.dump(san(RES), open(D / "results.json", "w"), indent=1)
