from common import *
import json
out=[]
def say(*a):
    s=" ".join(str(x) for x in a); print(s); out.append(s)
def a3lab(v): return (pair8(unit(8,6),v),pair8(unit(8,7),v),pair8(neg(theta),v))
def S_of(v):  # set of places in the room label (size 1,2,3), or None
    r=[x*5 for x in room(v)]
    # indicator minus mean: entries in {k-m, ...}
    m=sum(1 for x in r if x>0)  # number of places with positive entry
    return frozenset(i for i,x in enumerate(r) if x>0), r
def place_pair(v):
    S,_=S_of(v)
    if len(S)==2: return tuple(sorted(S))
    if len(S)==3: return tuple(sorted(set(range(5))-S))
    raise ValueError(S)
# --- copies of M+ : classes with Y(left)=+1/6 sign convention
Mall=[v for v in roots if matter(v)]
cls=defaultdict(list)
for v in Mall: cls[a3lab(v)].append(v)
plusclass=[k for k,g in cls.items() if any((Fr(Q3(v),3),Fr(Y6(v),6),Fr(T2(v),2))==(Fr(-1,3),Fr(1,6),Fr(-1,2)) for v in g)]
plusclass_pos=[k for k in plusclass]
Mp=[v for k in plusclass for v in cls[k]]
say("M+ classes (A3 label):",sorted(plusclass),"; size",len(Mp))
copy_of={}
for k in plusclass:
    g=cls[k]
    # the single place: a member with room label ind_p - 1/5
    ps={tuple(i for i,x in enumerate(room(v)) if x*5==4) for v in g}
    ps={p for p in ps if len(p)==1}
    assert len(ps)==1
    p=ps.pop()[0]
    for v in g: copy_of[v]=p
say("copy -> place:",{p:k for k,p in ((k,copy_of[cls[k][0]]) for k in plusclass)})
def name(v):
    Q,Y,T=Fr(Q3(v),3),Fr(Y6(v),6),Fr(T2(v),2)
    col=''
    if T!=0:
        return {(Fr(2,3),Fr(1,6)):'u',(Fr(-1,3),Fr(1,6)):'d',(Fr(0),Fr(-1,2)):'nu',(Fr(-1),Fr(-1,2)):'e'}[(Q,Y)]
    return {(Fr(-2,3),Fr(-2,3)):'uc',(Fr(1,3),Fr(1,3)):'dc',(Fr(1),Fr(1)):'ec',(Fr(0),Fr(0)):'nuc'}[(Q,Y)]
# check names: Y convention for right members
for v in Mp:
    name(v)
# --- Higgs-shaped 24 by pair of places
say("\n=== A. the 24 Higgs-shaped roots by pair of places ===")
H=defaultdict(list)
for v in higgs: H[place_pair(v)].append(v)
say("pairs:",{k:len(g) for k,g in sorted(H.items())})
def hdesc(v):
    return "Q=%s Y=%s T3=%s"%(Fr(Q3(v),3),Fr(Y6(v),6),Fr(T2(v),2))
for pr,g in sorted(H.items()):
    say(" pair",pr)
    for v in sorted(g,key=lambda v:(Q3(v),Y6(v))):
        S,_=S_of(v)
        say("   ",v,hdesc(v),"shape","A(4 slots, pair)" if len(S)==2 else "B(1 slot, complement+0)")
neutral={pr:[v for v in g if Q3(v)==0] for pr,g in H.items()}
say("neutral per pair:",{pr:[(Fr(Y6(v),6),Fr(T2(v),2)) for v in g] for pr,g in sorted(neutral.items())})
# opposites on same pair?
say("opposite of each neutral is the other neutral on the pair:",all(neg(neutral[p][0])==neutral[p][1] for p in neutral))
# --- joins
say("\n=== A. joins: e1 in M+, e2 in M+ (other copy), e1+e2 neutral colourless Higgs-shaped root ===")
Hset=set(higgs)
join=[]
for e1 in Mp:
    for e2 in Mp:
        s=add(e1,e2)
        if s in Hset and Q3(s)==0:
            join.append((e1,e2,s))
say("number of (e1,e2) with sum a neutral Higgs-shaped root:",len(join))
tab=defaultdict(set)
for e1,e2,s in join:
    a,b=copy_of[e1],copy_of[e2]
    assert a!=b
    tab[(name(e1),a,b)].add((name(e2),place_pair(s),Fr(T2(s),2),Fr(Y6(s),6)))
bad=[k for k,v in tab.items() if len(v)!=1]
say("each (e1 type, copy a, copy b) has exactly one partner/root:",not bad, "; keys",len(tab), "(64 e1 x 3 others / 3 colours of quark types)")
# per e1 (not per type): exactly one partner for each other copy
cnt=Counter((e1,copy_of[e2]) for e1,e2,s in join)
say("per root e1 and other copy exactly one partner:",set(cnt.values())=={1},len(cnt))
# table for left members
say("\nLeft members joining table: (type, a -> b) : partner, pair of places of joining root, T3, Y")
for typ in ['u','d','nu','e']:
    for a in (1,2,3,4):
        for b in (1,2,3,4):
            if a==b: continue
            v=tab[(typ,a,b)]; (p,pr,T,Y),=v
            say("  %-3s %d->%d : partner %-3s root on pair %s  T3=%s Y=%s"%(typ,a,b,p,pr,T,Y))
# is the joining root symmetric in a,b, and does the pair of the root equal {a,b}?
say("joining root's pair equals {a,b} for every case:",all(place_pair(add(e1,e2))==tuple(sorted((copy_of[e1],copy_of[e2]))) for e1,e2,s in join))
types_T3={}
for typ in ['u','d','nu','e','uc','dc','ec','nuc']:
    ts={T for (t,a,b),v in tab.items() if t==typ for (p,pr,T,Y) in v}
    types_T3[typ]=ts
say("T3 of the joining root by type of e1:",types_T3)
# same root for e1 in a to partner in b and e1' (same type) in b to partner in a?
same=True; 
byroot=defaultdict(set)
for typ in ['u','d','nu','e']:
    for a in (1,2,3,4):
        for b in (1,2,3,4):
            if a<b:
                # roots for specific e1 realizations
                r1={s for e1,e2,s in join if name(e1)==typ and copy_of[e1]==a and copy_of[e2]==b}
                r2={s for e1,e2,s in join if name(e1)==typ and copy_of[e1]==b and copy_of[e2]==a}
                byroot[(typ,a,b)]=(len(r1),len(r2),r1==r2, len(r1&r2))
say("for (type, a<b): #roots a->b, #roots b->a, equal sets, overlap (quark types have 3 colours):",dict(byroot))
# the partner of a left member v is the sixteen's massPair? check partner name = right conj: u->uc etc
say("partner types:",Counter((t,p) for (t,a,b),v in tab.items() for (p,pr,T,Y) in v))
# --- P = s7 s8
say("\n=== A. family cycle P = s_7 s_8 on the room's places ===")
def P1(v): return refl_node(6,refl_node(7,v))   # s_7 s_8 : s_8 first
def P2(v): return refl_node(7,refl_node(6,v))   # s_8 s_7
for nm,Pf in (('s7 s8 (s8 first)',P1),('s8 s7 (s7 first)',P2)):
    perm={}
    ok=True
    for p in (0,1,2,3,4):
        imgs={copy_of[Pf(v)] for v in Mp if copy_of[v]==p}
        perm[p]=imgs
    say(nm,"on copies (places):",perm)
    mp={}
    for pr,g in sorted(H.items()):
        imgs={place_pair(Pf(v)) for v in g}
        names_kept=all( (Q3(Pf(v)),Y6(Pf(v)),T2(Pf(v)))==(Q3(v),Y6(v),T2(v)) for v in g)
        mp[pr]=(imgs,names_kept)
    say("  Higgs pairs:",{k:(sorted(v[0]),v[1]) for k,v in mp.items()})
    # P keeps joining relation?
    ok=all(add(Pf(e1),Pf(e2))==Pf(s) for e1,e2,s in join)
    say("  P is linear so maps each joining sum to the joining sum of the images:",ok,"; P(join roots) are neutral Higgs-shaped:",all(Pf(s) in Hset and Q3(Pf(s))==0 for e1,e2,s in join))
# P in terms of the triangle: the cyclic order (0,1),(1,2),(2,0) of CRY-664 vs places
# --- B. frames
say("\n=== B. frames a day, hub orientation Tvec =",Tvec)
fh={v:pair8(Tvec,v) for v in higgs}
say("f distribution on the 24:",sorted(Counter(fh.values()).items()))
say("f on 28 at rest total:",sum(1 for v in roots if pair8(Tvec,v)==0))
say("Higgs-shaped at rest (f=0):")
for v in sorted(higgs):
    if fh[v]==0: say("   ",v,place_pair(v),hdesc(v))
say("\n=== C. table per pair of places (hub orientation) ===")
wk=unit(8,1)  # node 2 root: weak
say("weak root node 2: <b,alpha2> =",pair8(Tvec,wk))
def partner_in_doublet(n):
    cands=[add(n,wk),add(n,neg(wk))]
    c=[x for x in cands if x in Hset]
    assert len(c)==1; return c[0]
rows=[]
for pr,g in sorted(H.items()):
    nu=sorted(neutral[pr],key=lambda v:Fr(T2(v),2))
    row=[]
    for n in nu:
        c=partner_in_doublet(n)
        row.append((Fr(T2(n),2),Fr(Y6(n),6),fh[n],hdesc(c),fh[c],abs(fh[c]-fh[n])))
    say(" pair",pr,"neutral roots (T3,Y,f), charged partner, f, gap:")
    for r in row: say("     T3=%s Y=%s f=%s ; partner %s f=%s ; gap %s"%r)
    rows.append((pr,row))
# 4-frame sums? check shape: neutral T3=+1/2 f = -3 + r_j + r_k
rung={1:-1,2:0,3:1,4:2}
say("neutral T3=+1/2 f == -3 + r_j + r_k with rungs (-1,0,1,2) on places 1..4:",
    all([fh[v] for v in neutral[pr] if T2(v)==1][0]==-3+rung[pr[0]]+rung[pr[1]] for pr in H))
# frame gap between e and nu and between members of weak pair in leptons of copy k
# --- 256 orders
say("\n=== B. 256 orders ===")
res=[]
for e in product((1,-1),repeat=8):
    b=bvec(e)
    f={v:pair8(b,v) for v in higgs}
    rest=[v for v in higgs if f[v]==0]
    nrest=[v for v in rest if Q3(v)==0]
    pairs=sorted({place_pair(v) for v in nrest})
    # pairs for which both neutral roots at rest
    both=[pr for pr in H if all(f[v]==0 for v in neutral[pr])]
    gap=abs(pair8(b,wk))
    res.append((e,len(rest),len(nrest),both,gap,sum(1 for v in roots if pair8(b,v)==0)))
say("distribution of (#Higgs-shaped at rest):",sorted(Counter(r[1] for r in res).items()))
say("distribution of (#neutral Higgs-shaped at rest):",sorted(Counter(r[2] for r in res).items()))
say("distribution of #pairs with the neutral pair at rest:",sorted(Counter(len(r[3]) for r in res).items()))
say("which pair:",sorted(Counter(tuple(r[3]) for r in res).items()))
say("gap |<b,alpha2>| distribution:",sorted(Counter(r[4] for r in res).items()))
say("#roots at rest overall:",sorted(Counter(r[5] for r in res).items()))
# neutrino-type twenty at rest in hub
Z=[v for v in roots if colourless(v) and Q3(v)==0 and abs(T2(v))==1 and Y6(v)!=0 or False]
# twenty: no colour, no charge, weak +-1/2 (Q=0 & T3=+-1/2 & Y=-+1/2)
twenty=[v for v in roots if colourless(v) and Q3(v)==0 and abs(T2(v))==1]
say("twenty size",len(twenty), "; among them at rest (hub):",[ (v,tuple(i for i,x in enumerate(room(v)) if x>0)) for v in twenty if pair8(Tvec,v)==0])
# in every order, the neutral twenty at rest incl. neutrinos
res2=[]
for e in product((1,-1),repeat=8):
    b=bvec(e)
    rest=[v for v in twenty if pair8(b,v)==0]
    res2.append(len(rest))
say("twenty at rest per order, distribution:",sorted(Counter(res2).items()))
# orders with exactly one neutral pair at rest: list of (order,pair)
one=[(r[0],r[3]) for r in res if len(r[3])==1 and r[2]==2]
say("orders with exactly one neutral pair at rest (both signs) and no other neutral Higgs-shaped root at rest:",len(one))
open('results.txt','w').write("\n".join(out))
json.dump([(list(r[0]),r[1],r[2],[list(p) for p in r[3]],str(r[4]),r[5]) for r in res],open('orders256.json','w'))
