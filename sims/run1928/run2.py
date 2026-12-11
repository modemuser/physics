"""run 1928, part 2: pairs joined by a Higgs-type root (copy-off-diagonal in reading B): the Yukawa triples. Uses run.py's setup by exec of its header."""
import os, sys, re
sys.dont_write_bytecode = True
HERE = os.path.dirname(os.path.abspath(__file__))
src = open(os.path.join(HERE, "run.py")).read().split("# ---------------------------------------------------------------- base rates")[0]
src = src.replace('"out.txt"', '"out2.txt"')
exec(src)
P("\n== (5') reading B: every (L, R) of a mass kind with L+R a root, ANY copies; joiner h=-(L+R); Higgs-type flag; pooled counts of the pair and of the triple")
KINDS = [("e","e^c"),("nu","nu^c"),("u","u^c"),("d","d^c")]
cell = {}
for i in range(NR):
    l = labB[i]
    if l["name"] is not None and l["copy"] > 0: cell.setdefault((l["name"], l["copy"]), []).append(i)
rowsj = []
for (Ln, Rn) in KINDS:
    for cL in (1,2,3,4):
        for cR in (1,2,3,4):
            for i in cell[(Ln,cL)]:
                for j in cell[(Rn,cR)]:
                    s = rid(ROOTS[i]+ROOTS[j])
                    if s is None: continue
                    h = NEG[s]
                    rowsj.append(dict(L=Ln, cL=cL, cR=cR, i=i, j=j, h=h, H12=h in HB, H24=h in HBall, pr=(CLS[i][0]+CLS[j][0], CLS[i][1]+CLS[j][1]), tr=(CLS[i][0]+CLS[j][0]+CLS[h][0], CLS[i][1]+CLS[j][1]+CLS[h][1])))
P("joined pairs, any copies:", len(rowsj), "; joiner in Higgs24:", sum(r['H24'] for r in rowsj), "; in neutral Higgs12:", sum(r['H12'] for r in rowsj), "; joiner classes:", Counter(labB[r['h']]['cls'] for r in rowsj).most_common(8))
hj = [r for r in rowsj if r['H24']]
P("Higgs-joined pairs by kind and (cL,cR):")
c = Counter((r['L'], r['cL'], r['cR']) for r in hj)
for (Ln, Rn) in KINDS:
    P("  ", Ln, {(cl, cr): v for (k, cl, cr), v in sorted(c.items()) if k == Ln})
P("Higgs-joined pairs: pooled-pair (E,Q) values and counts:", sorted(Counter(r['pr'] for r in hj).items()))
P("   hits (40,20)/(20,40) among Higgs-joined pairs:", sum(1 for r in hj if r['pr'] in ((40,20),(20,40))), "of", len(hj))
P("   all joined pairs (any joiner): hits:", sum(1 for r in rowsj if r['pr'] in ((40,20),(20,40))), "of", len(rowsj))
P("   joiner class (E,Q) for Higgs-joined:", Counter(CLS[r['h']] for r in hj))
P("   triple pooled (90 ticks) for Higgs-joined, values:", sorted(Counter(r['tr'] for r in hj).items()), " thirds (E=30 or 60):", sum(1 for r in hj if r['tr'][0] in (30,60)))
P("   per kind: pooled-pair aw values among Higgs-joined:")
for (Ln, Rn) in KINDS:
    vs = sorted({str(aw(*r['pr'])) for r in hj if r['L'] == Ln}); P("    ", Ln, vs)
# the diagonal 2/9 pairs: what joins them? the hit pair e1+e^c1: ip 0. what root classes are e1 + something? Use: is there any root h with e1 + e^c1 + h = 0? no (sum norm 4). Their 'common' links:
P("\n== the hit pairs: what relates them")
for (a, b) in [(194,127),(15,9),(15,21)]:
    P("  roots", a, b, labB[a]['name'], labB[a]['copy'], labB[b]['name'], labB[b]['copy'], "ip", ipi(a,b), "norm of sum", int((ROOTS[a]+ROOTS[b]) @ C @ (ROOTS[a]+ROOTS[b])), "norm of diff", int((ROOTS[a]-ROOTS[b]) @ C @ (ROOTS[a]-ROOTS[b])))
    # roots h with ip(a,h)=-1 and ip(b,h)=-1 etc: roots joining each separately
    ja = [h for h in range(NR) if ipi(a, h) == -1 and ipi(b, h) == 1]
P("\n== (6') pairs (L,R) of the same kind pair in different copies: is the 2/9 pool tied to being NOT joined?")
tot = Counter()
for (Ln, Rn) in KINDS:
    for cL in (1,2,3,4):
        for cR in (1,2,3,4):
            for i in cell[(Ln,cL)]:
                for j in cell[(Rn,cR)]:
                    EQ = (CLS[i][0]+CLS[j][0], CLS[i][1]+CLS[j][1]); jn = rid(ROOTS[i]+ROOTS[j]) is not None
                    tot[(jn, EQ in ((40,20),(20,40)))] += 1
P("  (joined?, hit?) counts over all", sum(tot.values()), "L,R root pairs in any copies:", dict(tot))
OUT.close()

# appended: the triples with E=30 of 90
OUT = open(os.path.join(HERE, "out2.txt"), "a")
P("\n== (5'') the Higgs-joined triples with pooled E=30, Q=60 (shares 1/3, 2/3, aw 2/9 over 90 ticks)")
for r in hj:
    if r['tr'] == (30, 60) or r['tr'] == (60, 30):
        P("  ", r['L'], "copies", r['cL'], r['cR'], "pair", r['pr'], "joiner class", CLS[r['h']], "joiner root", tuple(int(x) for x in ROOTS[r['h']]))
P("   joiner (0,30) occurs for kinds/copies:", Counter((r['L'], r['cL'], r['cR']) for r in hj if CLS[r['h']] == (0,30)))
P("   triples (E,Q) with joiner (0,30): pair values", Counter(r['pr'] for r in hj if CLS[r['h']] == (0,30)))
OUT.close()
