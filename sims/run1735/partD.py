from lib35 import *
print("Cartan:\n",Cn)
adj=[(i+1,j+1) for i in range(8) for j in range(i+1,8) if Cn[i][j]!=0]; print("tower e8 edges (1-based):",adj)
orb=orbA(); lines=orb[:15]
SPLITS={11:("Y",11),20:("X",5),28:("Y",13)}
def vecs_of(k):
    nm,r=SPLITS[k]; return lines[:r] if nm=="X" else lines[r:]
E=[tuple(1 if i==j else 0 for i in range(8)) for j in range(8)]
TH=tuple(e8.THETA)
def support_roots(nodes):  # roots whose coordinate support lies in nodes (1-based)
    return [r for r in ROOTS if all(r[i]==0 for i in range(8) if (i+1) not in nodes)]
named={
 "colour A2 (nodes 1,3)":support_roots({1,3}),
 "weak A1 (node 2)":support_roots({2}),
 "nodes 1,2,3 (colour+weak support)":support_roots({1,2,3}),
 "nodes 1-4":support_roots({1,2,3,4}),
 "nodes 1-5 (D5?)":support_roots({1,2,3,4,5}),
 "nodes 1-6":support_roots({1,2,3,4,5,6}),
 "nodes 6,7,8":support_roots({6,7,8}),
 "family A2 (nodes 7,8)":support_roots({7,8}),
 "commutant A3 {e7,e8,-theta}":[r for r in ROOTS if all(ipn(r,x)==0 for x in [E[0],E[1],E[2],E[3],E[4]])],  # roots orthogonal to nodes 1..5 (the D5)
}
for k,v in named.items(): print("  %-38s %3d roots  %s"%(k,len(v),systype(v)))
# colour x weak as a subsystem: union of colour A2 and weak A1 if orthogonal
col=set(named["colour A2 (nodes 1,3)"]); wk=set(named["weak A1 (node 2)"])
print("colour/weak orthogonal? ",all(ipn(a,b)==0 for a in col for b in wk), " weak-colour pairing set:",sorted({ipn(a,b) for a in col for b in wk}))
# the SM-proper (centraliser) systems
colwk=col|wk
for k in (11,20,28):
    S=vecs_of(k); ins=set(roots_in_span(S)); orth=set(roots_orth(S))
    print("=== k=%d  S=%s (%d)  S-perp=%s (%d)"%(k,systype(list(ins)),len(ins),systype(list(orth)),len(orth)))
    for nm,v in list(named.items())+[("colour+weak (union)",list(colwk))]:
        vs=set(v)
        print("   %-38s |S cap|=%3d |Sperp cap|=%3d  equal S: %s  equal Sperp: %s  contained in S: %s  in Sperp: %s"%(nm,len(vs&ins),len(vs&orth),vs==ins,vs==orth,vs<=ins,vs<=orth))
    # W-conjugacy: is S or Sperp conjugate to the named by Weyl group? types agree; test: is there a w with w(named)=S? skip; instead test orthogonal-complement pair (named, its complement)
# complement of colour x weak
cw=list(colwk); oc=roots_orth(cw); print("roots orthogonal to colour+weak:",len(oc),systype(oc))
oc2=roots_orth(list(col)); print("roots orthogonal to colour A2:",len(oc2),systype(oc2))
oc3=roots_orth(list(named["family A2 (nodes 7,8)"])); print("roots orthogonal to family A2:",len(oc3),systype(oc3))
