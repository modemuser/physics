from common import *
out=[]
def say(*a):
    s=" ".join(str(x) for x in a); print(s); out.append(s)
def a3lab(v): return (pair8(unit(8,6),v),pair8(unit(8,7),v),pair8(neg(theta),v))
Mall=[v for v in roots if matter(v)]
cls=defaultdict(list)
for v in Mall: cls[a3lab(v)].append(v)
trip2place={(1,0,0):1,(1,1,0):2,(1,1,1):3,(-3,-2,-1):4}
copy_of={v:trip2place[(v[5],v[6],v[7])] for v in Mall if (v[5],v[6],v[7]) in trip2place}
Mp=[v for v in Mall if v in copy_of]; assert len(Mp)==64
def name(v):
    Q,Y,T=Fr(Q3(v),3),Fr(Y6(v),6),Fr(T2(v),2)
    if T!=0: return {(Fr(2,3),Fr(1,6)):'u',(Fr(-1,3),Fr(1,6)):'d',(Fr(0),Fr(-1,2)):'nu',(Fr(-1),Fr(-1,2)):'e'}[(Q,Y)]
    return {(Fr(-2,3),Fr(-2,3)):'uc',(Fr(1,3),Fr(1,3)):'dc',(Fr(1),Fr(1)):'ec',(Fr(0),Fr(0)):'nuc'}[(Q,Y)]
def S_of(v): return frozenset(i for i,x in enumerate(room(v)) if x>0)
def place_pair(v):
    S=S_of(v)
    return tuple(sorted(S)) if len(S)==2 else tuple(sorted(set(range(5))-S))
Hset=set(higgs)
neutral=defaultdict(dict)   # pair -> {T3sign: root}
for v in higgs:
    if Q3(v)==0: neutral[place_pair(v)][Fr(T2(v),2)]=v
rplus=lambda pr: neutral[pr][Fr(1,2)]; rminus=lambda pr: neutral[pr][Fr(-1,2)]
say("=== joining root by type, as a named root r^{+}_{jk} (T3=+1/2, Y=-1/2) or r^{-}_{jk} (T3=-1/2, Y=+1/2)")
J={}
for e1 in Mp:
    for e2 in Mp:
        s=add(e1,e2)
        if s in Hset and Q3(s)==0:
            J.setdefault((name(e1),copy_of[e1],copy_of[e2]),set()).add(s)
allpairs=[(1,2),(1,3),(2,3),(1,4),(2,4),(3,4)]
ok=True
for typ in ['u','nu','d','e','uc','nuc','dc','ec']:
    desc=[]
    for a in (1,2,3,4):
        for b in (1,2,3,4):
            if a<b:
                s,=J[(typ,a,b)]
                sgn='+' if T2(s)==1 else '-'
                desc.append("%d%d:r%s%s"%(a,b,sgn,''.join(map(str,place_pair(s)))))
    say(" ",typ,desc)
# equalities
for (t1,t2) in (('u','nu'),('d','e'),('u','nuc'),('d','dc'),('e','ec'),('u','uc')):
    same=all(J[(t1,a,b)]==J[(t2,a,b)] for a in (1,2,3,4) for b in (1,2,3,4) if a!=b)
    say("  join root of",t1,"equals that of",t2,"for all a!=b:",same)
# ordered: a->b equals b->a
say("  root a->b equals root b->a for all types:",all(J[(t,a,b)]==J[(t,b,a)] for t in ['u','nu','d','e','uc','nuc','dc','ec'] for a in (1,2,3,4) for b in (1,2,3,4) if a<b))
# the complementary pair
comp={(1,2):(3,4),(3,4):(1,2),(1,3):(2,4),(2,4):(1,3),(2,3):(1,4),(1,4):(2,3)}
say("  up-type (u,nu,uc,nuc) join {a,b} on pair {a,b}:",all(place_pair(list(J[(t,a,b)])[0])==(a,b) for t in ['u','nu','nuc'] for a in (1,2,3,4) for b in (1,2,3,4) if a<b))
say("  down-type (d,e,dc,ec) join {a,b} on the COMPLEMENT pair:",all(place_pair(list(J[(t,a,b)])[0])==comp[(a,b)] for t in ['d','e','dc','ec'] for a in (1,2,3,4) for b in (1,2,3,4) if a<b))
say("  'uc' join root pair: ",sorted({(a,b,place_pair(list(J[('uc',a,b)])[0])) for a in (1,2,3,4) for b in (1,2,3,4) if a<b})[:3],"... equals {a,b}:",all(place_pair(list(J[('uc',a,b)])[0])==(a,b) for a in (1,2,3,4) for b in (1,2,3,4) if a<b))
# relation r+_ab vs r-_cd (the complementary pair)
say("\n=== relations inside a partition {ab|cd} ===")
for pr in [(1,2),(1,3),(1,4)]:
    c=comp[pr]
    rp,rm=rplus(pr),rminus(c)
    s=add(rp,rm); d=add(rp,neg(rm))
    say(" ",pr,c,": <r+_%s, r-_%s> ="%(''.join(map(str,pr)),''.join(map(str,c))),pair8(rp,rm),"; sum root?",s in RS,"diff root?",d in RS, "; <r+_ab, r+_cd> =",pair8(rp,rplus(c)))
say("  pairings among all 12 neutral roots: set of values",sorted({pair8(v,w) for pr in allpairs for v in neutral[pr].values() for pr2 in allpairs for w in neutral[pr2].values() if v!=w}))
# P-equivariance: P = s7 s8 (s8 first) on joining roots
def P(v): return refl_node(6,refl_node(7,v))
def Pcopy(a): return {1:2,2:3,3:1,4:4}[a]
say("\n=== P = s_7 s_8 carries the join roots with the copies ===")
say("  P(copy of e1) = copy of P(e1):",all(copy_of[P(v)]==Pcopy(copy_of[v]) for v in Mp))
say("  P(join root for (type,a,b)) = join root for (type, P a, P b):",all({P(s) for s in J[(t,a,b)]}==J[(t,Pcopy(a),Pcopy(b))] for (t,a,b) in J))
say("  P^3 = identity on roots:",all(P(P(P(v)))==v for v in roots), " order of P on the 24 Higgs-shaped: ring {1,2}->{2,3}->{1,3}, {1,4}->{2,4}->{3,4}")
# Also the turn of 24: eight steps = P^8 = P^2 (reverse)
# Gram of the three up roots and of the three down roots round the triangle
say("  Gram of r+_12,r+_23,r+_13:",[[pair8(rplus(p),rplus(q)) for q in [(1,2),(2,3),(1,3)]] for p in [(1,2),(2,3),(1,3)]])
say("  Gram of r-_{34},r-_{14},r-_{24} (the electron's sides):",[[pair8(rminus(p),rminus(q)) for q in [(3,4),(1,4),(2,4)]] for p in [(3,4),(1,4),(2,4)]])
say("  Gram of r+ on sides to the fourth {1,4},{2,4},{3,4}:",[[pair8(rplus(p),rplus(q)) for q in [(1,4),(2,4),(3,4)]] for p in [(1,4),(2,4),(3,4)]])
# the 6 neutral T3=+1/2 roots: sums
say("\n=== B continued: 256 orders ===")
twenty=[v for v in roots if colourless(v) and Q3(v)==0 and abs(T2(v))==1]
def tw_pair(v):
    S=S_of(v)
    return tuple(sorted(S)) if len(S)==2 else tuple(sorted(set(range(5))-S))
pats=Counter(); restpairs=Counter(); hubset=Counter(); atlas=[]
for e in product((1,-1),repeat=8):
    b=bvec(e)
    rest=sorted({tw_pair(v) for v in twenty if pair8(b,v)==0})
    restpairs[tuple(rest)]+=1
    pat=tuple(pair8(b,rplus(p)) for p in allpairs)
    pats[pat]+=1
    if pat==(-4,-3,-2,-2,-1,0) or tuple(pair8(b,rminus(p)) for p in allpairs)==(-4,-3,-2,-2,-1,0): atlas.append(e)
say("pairs of the twenty at rest (Higgs pairs on 1..4 or neutrino pairs {0,k}) by order:")
for k,v in sorted(restpairs.items(),key=lambda kv:-kv[1]): say("   ",k,v)
say("f of r+ on pairs",allpairs,"hub:",tuple(pair8(Tvec,rplus(p)) for p in allpairs))
say("f of r- hub:",tuple(pair8(Tvec,rminus(p)) for p in allpairs))
say("orders with an f-pattern equal to the atlas's (-4,-3,-2,-2,-1,0) on r+ or r- :",len(atlas),atlas[:4])
say("distinct r+ patterns over 256 orders:",len(pats))
for k,v in sorted(pats.items(),key=lambda kv:(-kv[1],kv[0]))[:12]: say("   ",k,v)
# what do the atlas orders look like: also the 28 invariants
for e in atlas[:2]:
    b=bvec(e); say("atlas-like order",e,"b=",b,"f(r+)=",tuple(pair8(b,rplus(p)) for p in allpairs),"f(r-)=",tuple(pair8(b,rminus(p)) for p in allpairs))
# hub vs outE sign conventions: is the atlas pattern the hub with the weak sign flipped (r- instead of r+)?
open('results2.txt','w').write("\n".join(out))
