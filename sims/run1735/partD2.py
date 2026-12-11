from lib35 import *
orb=orbA(); lines=orb[:15]
def supp(nodes): return [r for r in ROOTS if all(r[i]==0 for i in range(8) if (i+1) not in nodes)]
col=supp({1,3}); wk=supp({2}); cw=col+wk; fam=supp({7,8})
A5=roots_orth(cw); print("orth(colour+weak):",systype(A5),len(A5))
S28=roots_in_span(lines[13:]); S20p=roots_orth(lines[:5]); S20=roots_in_span(lines[:5])
S11a=roots_in_span(lines[11:]); S11b=roots_orth(lines[11:])
def prof(N,Z): return dict(sorted(Counter(ipn(a,b) for a in N for b in Z).items()))
print("S28 subset of orth(colour+weak):",set(S28)<=set(A5))
print("S28 vs family A2 pairing profile:",prof(S28,fam)," common roots:",len(set(S28)&set(fam)))
print("S28 vs commutant of family A2 (E6):",systype(roots_orth(fam)),"; S28 in it:",set(S28)<=set(roots_orth(fam)))
print("S28 + family A2 generate rank",rank(S28+fam))
# the other A2 at 28 inside the A5: which A2s? count A2 subsystems of A5 orthogonal to S28
print("fam subset of orth(colour+weak):",set(fam)<=set(A5))
# k=20: S20 (A5) vs orth(cw) (A5)
print("k=20: S (A5) vs orth(colour+weak) (A5): common roots",len(set(S20)&set(A5)),"pairing profile",prof(S20,A5))
# S20-perp (A2+A1) components vs colour/weak
cs=[Comp(c) for c in components(S20p)]
for c in cs: print("  S20-perp component",c.type,len(c.roots),"vs colour A2 pairing",prof(c.roots,col),"vs weak A1",prof(c.roots,wk))
# k=11: each A4 vs nodes 1-4 (A4)
n14=supp({1,2,3,4})
print("k=11 S vs A4(nodes1-4) pairing",prof(S11a,n14)," S-perp vs",prof(S11b,n14))
# k=11 : D5 nodes 1-5 contains A4? is any A4 of the pair inside some D5? skip
# relation of split A4 x A4 to colour x weak: colour+weak inside which?
for nm,Z in (("S11",S11a),("S11perp",S11b)):
    print(nm,"contains colour roots:",len(set(Z)&set(col)),"weak:",len(set(Z)&set(wk)))
