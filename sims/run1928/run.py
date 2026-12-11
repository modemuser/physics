"""run 1928: pooling a mass pair (L with its right partner). Machine side, exact integers/Fractions. Setup copied from run 1923/1918."""
import os, sys, itertools, fractions, math, random
sys.dont_write_bytecode = True
import numpy as np
from collections import Counter, defaultdict
HERE = os.path.dirname(os.path.abspath(__file__))
OUT = open(os.path.join(HERE, "out.txt"), "w")
def P(*a):
    s = " ".join(str(x) for x in a); print(s); OUT.write(s + "\n"); OUT.flush()
Fr = fractions.Fraction
edges = [(1,3),(3,4),(4,5),(5,6),(6,7),(7,8),(2,4)]
C = 2*np.eye(8, dtype=np.int64)
for a,b in edges: C[a-1,b-1] = C[b-1,a-1] = -1
I8 = np.eye(8, dtype=np.int64)
def refl(r): r = np.asarray(r, dtype=np.int64); return I8 - np.outer(r, C@r)
S = [None] + [refl(I8[k]) for k in range(8)]
roots = {tuple(I8[k]) for k in range(8)}; fr = list(roots)
while fr:
    new = []
    for r in fr:
        for k in range(1, 9):
            q = tuple(S[k] @ np.array(r))
            if q not in roots: roots.add(q); new.append(q)
    fr = new
ROOTS = np.array(sorted(roots), dtype=np.int64); NR = 240
IDX = {tuple(int(x) for x in r): i for i, r in enumerate(ROOTS)}
ipi = lambda i, j: int(ROOTS[i] @ C @ ROOTS[j])
def rid(v):
    return IDX.get(tuple(int(x) for x in v))
THETA = np.array((2,3,4,6,5,4,3,2)); S_TH = refl(THETA)
SK = [S_TH] + S[1:]
def word(order):
    M = I8.copy()
    for k in order: M = SK[k] @ M
    return M
STD = [4,2,3,5,1,6,7,8,0]
W = word(STD)
G = np.zeros((NR, 30), dtype=np.int64)
X = ROOTS.T.copy()
for t in range(30):
    X = W @ X
    G[:, t] = THETA @ C @ X
E_ = (G == 0).sum(1); Q_ = 30 - E_
CLS = [(int(E_[i]), int(Q_[i])) for i in range(NR)]
NEG = [rid(-ROOTS[i]) for i in range(NR)]
sys.path[:0] = ["<local-path>", "<local-path>", "<local-path>"]
import lib_batch9 as L
labB = [None]*NR; labA = [None]*NR
for l in L.RB["labels"]: labB[rid(l["root"])] = l
for l in L.RA["labels"]: labA[rid(l["root"])] = l
HB = set(L.RB["higgs_plus"]) | set(L.RB["higgs_minus"])      # 12 neutral Higgs roots (B)
HBall = {i for i in range(NR) if labB[i]["cls"] == "Higgs_10_6"}   # 24
HA = set(L.RA["higgs_plus"]) | set(L.RA["higgs_minus"])      # 20 (A)
def aw(E, Q): n = E+Q; return Fr(E*Q, n*n)
def pool(idx):
    seq = sum(G[i] != 0 for i in idx) if False else None
    E = sum(CLS[i][0] for i in idx); Qq = sum(CLS[i][1] for i in idx); return E, Qq
def hit(EQ): return EQ[0]*3 in (EQ[0]+EQ[1], 2*(EQ[0]+EQ[1])) and EQ[0]*3 == (EQ[0]+EQ[1])*(1 if EQ[0]*3==(EQ[0]+EQ[1]) else 2)
def is_third(E, Q): return 3*E == (E+Q) or 3*Q == (E+Q)     # shares 1/3 and 2/3 either way
def sgn(idx_pair):
    i, j = idx_pair
    s = G[i] + G[j]; d = G[i] - G[j]
    f = lambda v: (int((v == 0).sum()), int((v != 0).sum()), int((v*v).sum()))
    return f(s), f(d)
P("run 1928. E8 roots", NR, "; class sizes", dict(Counter(CLS)))

# ---------------------------------------------------------------- base rates
allp = list(itertools.combinations(range(NR), 2))
nE40 = sum(1 for i, j in allp if CLS[i][0]+CLS[j][0] == 40); nE20 = sum(1 for i, j in allp if CLS[i][0]+CLS[j][0] == 20)
P("\n== base rates over all", len(allp), "unordered root pairs: pooled E=40:", nE40, "E=20:", nE20, "either:", nE40+nE20, "fraction", (nE40+nE20)/len(allp))
matterB = [i for i in range(NR) if labB[i]["name"] is not None]
mp = list(itertools.combinations(matterB, 2)); nm = sum(1 for i, j in mp if is_third(CLS[i][0]+CLS[j][0], CLS[i][1]+CLS[j][1]) and (CLS[i][0]+CLS[j][0]) in (20, 40))
P("   among", len(mp), "pairs of the 128 matter roots: E in {20,40}:", nm, "fraction", nm/len(mp))
base_matter = nm/len(mp)

# ---------------------------------------------------------------- reading B tables
KINDS = [("e", "e^c"), ("nu", "nu^c"), ("u", "u^c"), ("d", "d^c")]
cell = {}
for i in matterB:
    l = labB[i]
    if l["copy"] > 0: cell.setdefault((l["name"], l["copy"]), []).append(i)
P("\n== (1) READING B (old labels): every kind with a mass pair, every copy, every colour pairing")
P("columns: pair | roots | ip(L,R) | L+R root? (class of joiner h=-(L+R) cls, in Higgs-12 / Higgs-24) | L-R root? | pooled (E,Q) of 60 | aw | u=w-a | N=a/w | signed g_L+g_R (E0,Q,sq) | g_L-g_R")
rows = []
for (Ln, Rn) in KINDS:
    for cp in (1,2,3,4):
        for i in cell[(Ln, cp)]:
            for j in cell[(Rn, cp)]:
                ip = ipi(i, j)
                s = rid(ROOTS[i]+ROOTS[j]); d = rid(ROOTS[i]-ROOTS[j])
                EQ = (CLS[i][0]+CLS[j][0], CLS[i][1]+CLS[j][1])
                sg = sgn((i, j))
                hs = ""
                if s is not None:
                    h = NEG[s]; hs = f"h={labB[h]['cls']}{CLS[h]}{'H12' if h in HB else ''}{'H24' if h in HBall else ''}"
                else: hs = "no-sum-root"
                rows.append(dict(L=Ln, R=Rn, cp=cp, i=i, j=j, ip=ip, s=s, d=d, EQ=EQ, sg=sg))
                cl = f"{labB[i]['name']}{cp}[{CLS[i]}]+{labB[j]['name']}{cp}[{CLS[j]}]"
                P(f" {cl} | col_w {labB[i]['col_w']},{labB[j]['col_w']} | ip {ip} | {hs} | diffroot {'yes '+str(CLS[d]) if d is not None else 'no'} | {EQ} | aw {aw(*EQ)} | u {Fr(EQ[1]-EQ[0],60)} | N {Fr(EQ[0],EQ[1])} | sum{sg[0]} | diff{sg[1]}")
joined = [r for r in rows if r["s"] is not None]
P("\n   diagonal-copy pairs total", len(rows), "; with L+R a root:", len(joined), "; with L+R root AND joiner in the neutral Higgs 12:", sum(1 for r in joined if NEG[r['s']] in HB), "; in Higgs 24:", sum(1 for r in joined if NEG[r['s']] in HBall))
P("   by kind and copy: joined pairs / pairs:", {(r0['L'], r0['cp']): None for r0 in rows[:0]})
byk = defaultdict(lambda: [0,0])
for r in rows:
    byk[(r['L'], r['cp'])][0] += 1
    if r['s'] is not None: byk[(r['L'], r['cp'])][1] += 1
P("  ", {k: tuple(v) for k, v in sorted(byk.items())})

# off-diagonal: how does the pooled hit depend on copy pairing (L copy cL, R copy cR)?
P("\n== (1b) all copy pairings cL, cR (16 per kind): number of root pairs, joined by a root, pooled (E,Q) in {(40,20),(20,40)}")
offt = {}
for (Ln, Rn) in KINDS:
    for cL in (1,2,3,4):
        line = []
        for cR in (1,2,3,4):
            n = nj = nh = nhj = 0; vals = Counter()
            for i in cell[(Ln, cL)]:
                for j in cell[(Rn, cR)]:
                    n += 1; EQ = (CLS[i][0]+CLS[j][0], CLS[i][1]+CLS[j][1]); isj = rid(ROOTS[i]+ROOTS[j]) is not None
                    nj += isj
                    if EQ in ((40,20),(20,40)): nh += 1; nhj += isj
                    vals[EQ] += 1
            offt[(Ln, cL, cR)] = (n, nj, nh, nhj)
            line.append(f"R{cR}: n{n} joined{nj} hit{nh}(joined{nhj})")
        P(f" {Ln}{cL} with {Rn}: " + " | ".join(line))

# which diag pairs hit
hits = [r for r in rows if r["EQ"] in ((40,20),(20,40))]
P("\n== (2) diagonal pairs pooling to (40,20)/(20,40):", len(hits), "of", len(rows))
for r in hits:
    P("   ", r['L'], r['R'], "copy", r['cp'], "roots", r['i'], r['j'], "pooled", r['EQ'], "ip", r['ip'], "joined" if r['s'] is not None else "not joined")
hc = Counter((r['L'], r['cp']) for r in hits)
P("   hits by (kind, copy):", dict(hc), "; cells (kind,copy) total 16 (4 kinds x 4 copies); cells with a hit:", len(hc))
# null: fraction of off-diagonal pairs that hit
tot_off = sum(v[0] for k, v in offt.items() if k[1] != k[2]); hit_off = sum(v[2] for k, v in offt.items() if k[1] != k[2])
tot_d = sum(v[0] for k, v in offt.items() if k[1] == k[2]); hit_d = sum(v[2] for k, v in offt.items() if k[1] == k[2])
P("   off-diagonal copy pairings: pairs", tot_off, "hits", hit_off, "fraction", Fr(hit_off, tot_off), float(Fr(hit_off, tot_off)), "; diagonal: pairs", tot_d, "hits", hit_d, "fraction", float(Fr(hit_d, tot_d)))
P("   matter-matter base rate:", base_matter, "; expected hits among", tot_d, "diag pairs at that rate:", base_matter*tot_d)
# exact binomial tail
def tail(n, k, p): return sum(math.comb(n, m)*p**m*(1-p)**(n-m) for m in range(k, n+1))
P("   P(>= %d hits in %d pairs at the matter base rate) = %.4f" % (hit_d, tot_d, tail(tot_d, hit_d, base_matter)))
# cell-level: per (kind,copy) is there at least one hit; expected cells with a hit
cellp = {}
for (Ln, cL, cR), v in offt.items():
    if cL == cR: cellp[(Ln, cL)] = v
# permutation null: shuffle R copies among cells (permute copy labels of R within a kind) and count (kind,copy) cells with hit
def cells_hit(perm):
    c = 0
    for (Ln, Rn) in KINDS:
        for cL in (1,2,3,4):
            if offt[(Ln, cL, perm[(Ln, cL)])][2] > 0: c += 1
    return c
nulls = Counter()
import itertools as it
allperms = list(it.permutations((1,2,3,4)))
tot = 0
for p0 in allperms:
  for p1 in allperms:
    for p2 in allperms:
      for p3 in allperms:
        perm = {}
        for kn, pp in zip(("e","nu","u","d"), (p0,p1,p2,p3)):
            for cL in (1,2,3,4): perm[(kn, cL)] = pp[cL-1]
        nulls[cells_hit(perm)] += 1; tot += 1
obs = cells_hit({(k, c): c for k in ("e","nu","u","d") for c in (1,2,3,4)})
P("   permutation null (R copy relabelled by any permutation per kind, 24^4 =", tot, "): observed cells with a hit (diag) =", obs, "; null distribution of that count:", dict(sorted(nulls.items())), "; P(>= obs) =", Fr(sum(v for k, v in nulls.items() if k >= obs), tot), float(Fr(sum(v for k, v in nulls.items() if k >= obs), tot)))

# ---------------------------------------------------------------- C4 and P on the hits
P("\n== (2b) the square C4 and the family cycle P on the diagonal pairs")
Pfam = S[7] @ S[8] if False else None
def mat_from_root(i): return refl(ROOTS[i])
# P = s_7 s_8 (as run 1918); C4 from carriers as in run 1918
COPYLAB = {1:(1,0,0),2:(1,1,0),3:(1,1,1),4:(-3,-2,-1)}
cop = {k: [i for i in matterB if labB[i]["copy"] == k] for k in (1,2,3,4)}
CAR = {}
for a in (1,2,3,4):
    for b_ in (1,2,3,4):
        if a == b_: continue
        cand = [ci for ci in range(NR) if all(rid(ROOTS[v]+ROOTS[ci]) is not None and labB[rid(ROOTS[v]+ROOTS[ci])]["copy"] == b_ for v in cop[a])]
        assert len(cand) == 1; CAR[(a,b_)] = cand[0]
M12, M23, M34 = mat_from_root(CAR[(1,2)]), mat_from_root(CAR[(2,3)]), mat_from_root(CAR[(3,4)])
C4 = M34 @ M23 @ M12
Pf = S[7] @ S[8]
for nm_, M in (("P=s7s8", Pf), ("P^-1", Pf.T if False else np.linalg.inv(Pf).astype(np.int64)), ("C4", C4)):
    kc = Counter()
    for r in rows:
        ii, jj = rid(M @ ROOTS[r['i']]), rid(M @ ROOTS[r['j']])
        li, lj = labB[ii], labB[jj]
        EQ = (CLS[ii][0]+CLS[jj][0], CLS[ii][1]+CLS[jj][1])
        kc[(r['L'], r['cp'], '->', li['name'], li['copy'], lj['name'], lj['copy'])] += 0
    # per hit pair
    for r in hits:
        ii, jj = rid(M @ ROOTS[r['i']]), rid(M @ ROOTS[r['j']])
        EQ = (CLS[ii][0]+CLS[jj][0], CLS[ii][1]+CLS[jj][1])
        P(f"   {nm_}: hit {r['L']}{r['cp']}+{r['R']}{r['cp']} -> {labB[ii]['name']}{labB[ii]['copy']} + {labB[jj]['name']}{labB[jj]['copy']} pooled {EQ} {'HIT' if EQ in ((40,20),(20,40)) else ''}")
    # fraction of all diagonal pairs mapped to a diagonal pair of same kind pair
    cnt = 0; cnt_same = 0
    for r in rows:
        ii, jj = rid(M @ ROOTS[r['i']]), rid(M @ ROOTS[r['j']])
        li, lj = labB[ii], labB[jj]
        if li['name'] == r['L'] and lj['name'] == r['R'] and li['copy'] == lj['copy']: cnt += 1
        if (CLS[ii][0]+CLS[jj][0], CLS[ii][1]+CLS[jj][1]) == r['EQ']: cnt_same += 1
    P(f"   {nm_}: diagonal pairs mapped to a diagonal pair of the same kinds: {cnt} of {len(rows)}; pooled counts unchanged: {cnt_same} of {len(rows)}")

# ---------------------------------------------------------------- (3) per copy numbers
P("\n== (3) alpha*omega per copy of the pooled pair (60 ticks); per kind over copies; sum/mean over copies 1-3 and 1-4")
for (Ln, Rn) in KINDS:
    per = {}
    for cp in (1,2,3,4):
        rs = [r for r in rows if r['L'] == Ln and r['cp'] == cp]
        per[cp] = sorted({aw(*r['EQ']) for r in rs})
    P(f"  {Ln}+{Rn}:", {cp: [str(x) for x in v] for cp, v in per.items()})
    # joined pairs only
    perj = {}
    for cp in (1,2,3,4):
        rs = [r for r in rows if r['L'] == Ln and r['cp'] == cp and r['s'] is not None]
        perj[cp] = sorted({aw(*r['EQ']) for r in rs})
    P(f"     joined only:", {cp: [str(x) for x in v] for cp, v in perj.items()})
    # frame pooled: all roots of L kind and R kind over 4 copies, per colour pairing not identified: use all roots
    for cps in ((1,2,3),(1,2,3,4)):
        idx = [i for cp in cps for i in cell[(Ln, cp)]+cell[(Rn, cp)]]
        EQ = pool(idx); P(f"     all roots of {Ln},{Rn} over copies {cps}: n={len(idx)} E={EQ[0]} Q={EQ[1]} of {EQ[0]+EQ[1]} aw={aw(*EQ)} alpha={Fr(EQ[0],EQ[0]+EQ[1])}")
        # per-copy aw of the pooled copy (all roots of kind+partner)
    pc = []
    for cp in (1,2,3,4):
        idx = cell[(Ln, cp)]+cell[(Rn, cp)]; EQ = pool(idx); pc.append((EQ, aw(*EQ)))
    P(f"     per-copy pooled (all roots of {Ln},{Rn} of the copy): {[ (e, str(a)) for e, a in pc]}; sum aw 1-3 {sum(a for _, a in pc[:3])}; sum 1-4 {sum(a for _, a in pc)}; mean 1-3 {sum(a for _, a in pc[:3])/3}; mean 1-4 {sum(a for _, a in pc)/4}")
# ---------------------------------------------------------------- (4) generations pooled
P("\n== (4) a generation pooled (reading B): all 16 roots of copy k (and with the opposites)")
for cp in (1,2,3,4):
    idx = cop[cp]; EQ = pool(idx); EQn = pool(idx + [NEG[i] for i in idx])
    P(f"   copy {cp}: {len(idx)} roots E={EQ[0]} Q={EQ[1]} of {sum(EQ)}: alpha={Fr(EQ[0],sum(EQ))} omega={Fr(EQ[1],sum(EQ))} aw={aw(*EQ)}; with opposites ({len(idx)*2} roots) E={EQn[0]} Q={EQn[1]} aw={aw(*EQn)}; kinds {Counter(labB[i]['name'] for i in idx)}")
idx = [i for cp in (1,2,3,4) for i in cop[cp]]; EQ = pool(idx)
P(f"   four copies (64 roots, 1920 ticks): E={EQ[0]} Q={EQ[1]} alpha={Fr(EQ[0],sum(EQ))} aw={aw(*EQ)}")
idx3 = [i for cp in (1,2,3) for i in cop[cp]]; EQ3 = pool(idx3); P(f"   copies 1-3 (48 roots): E={EQ3[0]} Q={EQ3[1]} alpha={Fr(EQ3[0],sum(EQ3))} aw={aw(*EQ3)}")
EQ = pool(matterB); P(f"   128 matter roots: E={EQ[0]} Q={EQ[1]} alpha={Fr(EQ[0],sum(EQ))} aw={aw(*EQ)}")
EQ = pool(range(NR)); P(f"   240 roots: E={EQ[0]} Q={EQ[1]} alpha={Fr(EQ[0],sum(EQ))} aw={aw(*EQ)}")
P("   by class of ring: the matter kinds in each copy (E,Q) per kind over 30 ticks:", {(n, cp): pool(cell[(n, cp)]) for n in ("e","nu","u","d","e^c","nu^c","u^c","d^c") for cp in (1,)})
# also: per kind (all copies) shares
for n in ("e","nu","u","d","e^c","nu^c","u^c","d^c"):
    for cp in (1,2,3,4):
        pass
P("   per (kind, copy) pooled over its roots [(E,Q), n roots]:")
for n in ("e","e^c","nu","nu^c","u","u^c","d","d^c"):
    P("     ", n, [(pool(cell[(n, cp)]), len(cell[(n, cp)])) for cp in (1,2,3,4)])

# reading A sixteens
P("\n== (4A) reading A: the twenty sixteens (A4's 20 ordered place pairs), pooled counts of each 16 roots")
sx = L.RA["sixteens"]
vals = Counter()
for k, v in sx.items():
    EQ = pool(v); vals[EQ] += 1
P("   pooled (E,Q) over 16 roots (480 ticks), count of sixteens:", dict(vals), "; aw:", {str(aw(*k)): c for k, c in vals.items()})
kc = Counter(labA[i]['kind'] for i in sx[(0,1)]); P("   kinds in a sixteen:", dict(kc))
P("   kind classes in A:", {k: sorted({CLS[i] for i in range(NR) if labA[i]['kind'] == k}) for k in sorted({l['kind'] for l in labA})})

# ---------------------------------------------------------------- reading A mass pairs
P("\n== (1A) READING A (tick's frame): mass pairs = (doublet member x, singlet y) with x+y a root whose negative is a Higgs-type root (the 20 L/Lbar neutral)")
dbl = [i for i in range(NR) if labA[i]['kind'] in ('L','Q')]
sing = [i for i in range(NR) if labA[i]['kind'] in ('e^c','u^c','d^c','nu^c/singlet')]
def akind(i):
    l = labA[i]; return f"{l['kind']}(Q={l['Q']})"
cnt = Counter(); pools = defaultdict(set); allp_A = Counter(); signs = defaultdict(set)
for x in dbl:
    for y in sing:
        s = rid(ROOTS[x]+ROOTS[y]); ipxy = ipi(x, y)
        EQ = (CLS[x][0]+CLS[y][0], CLS[x][1]+CLS[y][1])
        allp_A[(akind(x), akind(y), ipxy)] += 1
        if s is not None:
            h = NEG[s]
            key = (akind(x), akind(y), 'h in Higgs20' if h in HA else f"h={labA[h]['kind']}{CLS[h]}")
            cnt[key] += 1; pools[key].add(EQ); signs[key].add(sgn((x, y))[0] + (CLS[h],))
P("   joined pairs (x+y root) by kinds: count, pooled (E,Q) values, signed-sum (E0,Q,sq,class of joiner):")
for k in sorted(cnt, key=str): P("    ", k, cnt[k], sorted(pools[k]), sorted(signs[k]))
P("   any A pair pooling to (40,20)/(20,40) among ALL doublet x singlet pairs?:", sum(v for kk, v in Counter({(akind(x), akind(y)): 1 for x in dbl for y in sing if (CLS[x][0]+CLS[y][0]) in (20,40)}).items()))
nA = sum(1 for x in dbl for y in sing if (CLS[x][0]+CLS[y][0]) in (20,40)); P("   count of doublet-singlet pairs (all", len(dbl)*len(sing), ") with pooled E in {20,40}:", nA)
P("   inner product histogram of (doublet kind, singlet kind) pairs:")
for k in sorted(allp_A, key=str): P("    ", k, allp_A[k])

# ---------------------------------------------------------------- (5) closed triples, B, diagonal
P("\n== (5) closed Yukawa triples (L, R, h), L+R+h = 0, B, diagonal copies, h in the neutral Higgs 12 (H12) or the 24 (H24)")
tr = []
for r in joined:
    h = NEG[r['s']]
    if h in HBall:
        idx = (r['i'], r['j'], h); EQ = pool(idx)
        # bits cancel tick by tick:
        z = bool(((G[r['i']] + G[r['j']] + G[h]) == 0).all())
        tr.append((r['L'], r['cp'], idx, EQ, z))
        P(f"   {r['L']}{r['cp']}: roots {idx} classes {[CLS[x] for x in idx]} kinds {[labB[x]['cls'] for x in idx]} triple pooled (90 ticks) {EQ} alpha={Fr(EQ[0],90)} omega={Fr(EQ[1],90)} aw={aw(*EQ)} bits cancel tick by tick: {z}")
P("   triples with Higgs-type joiner:", len(tr), "; by kind and copy:", Counter((t[0], t[1]) for t in tr))
P("   triples pooling to a third (E=30 or 60 of 90):", [(t[0], t[1], t[3]) for t in tr if t[3][0] in (30, 60)])
# lepton and quark triple per copy: one per (kind, copy) summary
for (Ln, Rn) in KINDS:
    for cp in (1,2,3,4):
        ts = [t for t in tr if t[0] == Ln and t[1] == cp]
        P(f"     {Ln}{cp}: {len(ts)} Higgs-type triples, pooled triple (E,Q) values {sorted({t[3] for t in ts})}, aw {sorted({str(aw(*t[3])) for t in ts})}")
# whole frame triples
P("   (E,Q) pooled of the three roots over all joined pairs incl. non-Higgs joiner:", Counter((r['L'], tuple(pool((r['i'], r['j'], NEG[r['s']])))) for r in joined))
OUT.close()
