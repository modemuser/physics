"""run 1918, part 2: extra checks on the two, the six, f=0, level ranges. Imports the setup by exec of run.py's first part (copied file read, not executed in place)."""
import os, sys
sys.dont_write_bytecode = True
HERE = os.path.dirname(os.path.abspath(__file__))
src = open(os.path.join(HERE, "run.py")).read().split('P("\\n== 1. who sits')[0]
src = src.replace('OUT = open(os.path.join(HERE, "out.txt"), "w")', 'OUT = open(os.path.join(HERE, "out2.txt"), "w")')
exec(compile(src, "setup", "exec"))
src2 = open(os.path.join(HERE, "run.py")).read()
# pull definitions we need (orbs, closure, comps, typestr, rtype) from the body between markers
start = src2.index("orbit_of = {}"); end = src2.index("def row(i):")
exec(compile(src2[start:end], "orbs", "exec"))
start = src2.index("def vecs(idx)"); end = src2.index("SUB = {}")
exec(compile(src2[start:end], "struct", "exec"))
P("\n== part 2")
two = members[(0,30)]; six = members[(10,20)]; ten = members[(24,6)]
P("the two: roots", [ROOTS[i].tolist() for i in two], " p_k = <a,alpha_k>:", [(ROOTS[i] @ C).tolist() for i in two])
P("the six: p_2, p_4 over the six:", sorted({int((ROOTS[i] @ C)[1]) for i in six}), sorted({int((ROOTS[i] @ C)[3]) for i in six}), "(both zero: every s_2, s_4 fixes each of the six pointwise)")
P("two vs six orthogonal:", all(ip(ROOTS[i], ROOTS[j]) == 0 for i in two for j in six))
f0 = [i for i in range(NR) if F_[i] == 0]
cl = closure(f0); P("roots with f=0:", len(f0), "generated subsystem", len(cl), typestr(f0), "| sum of classes: 2 + 6 + 20 =", len(f0))
f20 = [i for i in members[(18,12)] if F_[i] == 0]
P("the 20 at (18,12) with f=0: type", typestr(f20), "; orthogonal to two and six:", all(ip(ROOTS[i], ROOTS[j]) == 0 for i in f20 for j in two + six))
# ring of nine: U = W s_2 (tick without its flip)
S2 = S[2]
for nm, U in [("W s_2 (apply s_2 first? matrix product W@S2)", W @ S2), ("S2 @ W", S2 @ W)]:
    P(f" {nm}: order {mord(U)}; acts on the six as W does: {all(act(U, i) == act(W, i) for i in six)}; fixes each of the two: {all(act(U, i) == i for i in two)}; two -> classes {dict(Counter(CLS[act(U, i)] for i in two))}; ten -> classes {dict(Counter(CLS[act(U, i)] for i in ten))}")
# W on two: swap?
P("W on the two: W(a) == -a:", [act(W, i) == neg(i) for i in two], " W^2 = id on them:", all(act(Wp[2], i) == i for i in two))
# level ranges: running sum of bits over a day and over a ring
P("running sum (level) range over 30 ticks, and net slope f/30, by class:")
for c in classes:
    rg = set(); 
    for i in members[c]:
        cs = np.cumsum(G[i]); rg.add((int(cs.min()), int(cs.max()), int(F_[i])))
    P(f"  {c}: (min,max,f) {sorted(rg)}; per-ring advance f*ringlen/30: {sorted({Fr(int(F_[i])*len(orbs[orbit_of[i]]),30) for i in members[c]})}")
# alpha*omega = 2/9 exactly the six?
P("alpha*omega = 2/9 roots:", sum(1 for i in range(NR) if Fr(CLS[i][0]*CLS[i][1], 900) == Fr(2, 9)), "; alpha*omega by class", {c: str(Fr(c[0]*c[1], 900)) for c in classes})
# hypercharge in reading A: f = 6Y; class vs |Y| and multiplet
P("reading A: |6Y| = |f| for all:", all(abs(Fr(F_[i]))== abs(6*labA[i]['Y']) for i in range(NR)))
byY = defaultdict(Counter)
for i in range(NR): byY[abs(int(F_[i]))][(CLS[i], kindA(i))] += 1
for k in sorted(byY): P("   |f| =", k, dict(sorted(byY[k].items(), key=str)))
# the 52: rings
P("the 52 by ring length:", dict(Counter(len(orbs[orbit_of[i]]) for i in members[(15,15)])), "; ring 6 or 10 roots overall:", sum(1 for i in range(NR) if len(orbs[orbit_of[i]]) in (6, 10)), "; all in (15,15):", all(CLS[i] == (15,15) for i in range(NR) if len(orbs[orbit_of[i]]) in (6, 10)))
P("ring length by class:", {c: dict(Counter(len(orbs[orbit_of[i]]) for i in members[c])) for c in classes})
# W on a root of the 52: bit positions: ring-10 roots: pattern
i10 = [i for i in members[(15,15)] if len(orbs[orbit_of[i]]) == 10][0]; i6 = [i for i in members[(15,15)] if len(orbs[orbit_of[i]]) == 6][0]
P("example ring-10 root bits over 10 ticks:", G[i10][:10].tolist(), " ring-6 root bits over 6 ticks:", G[i6][:6].tolist())
# Part 7 closing: sum of mark*c_k with c_0 = <-theta,b>
c = {k: ip(I8[k-1], b) for k in range(1, 9)}; c[0] = -ip(THETA, b)
mark = {k: int(THETA[k-1]) for k in range(1, 9)}; mark[0] = 1
P("c_k (k=0 is the affine root -theta):", c, "; sum mark_k c_k =", sum(mark[k]*c[k] for k in range(9)))
P("classes of the nine reflection roots (s_0: theta, -theta):", {k: CLS[IDX[tuple(int(x) for x in (THETA if k == 0 else I8[k-1]))]] for k in range(9)}, "-theta:", CLS[neg(IDX[tuple(int(x) for x in THETA)])])
P("done 2")
