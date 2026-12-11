# part 2: type of every tetrahedron in the box by perp determinant in Q(E12); orbits; b-pairing of the six M'' choices; link lists
import runpy, json, itertools, numpy as np
from collections import Counter
ns_=runpy.run_path('<local-path>')
globals().update({k:v for k,v in ns_.items() if not k.startswith('__')})
OUT2={}
OUT2['links_M']={f'n{i+1}':list(map(int,ns[i])) for i in range(4)}
OUT2['links_M2']={'n1':list(map(int,n1)),'n2':list(map(int,n2)),'n1+n2+a':list(map(int,n1+n2+a)),'n1+n2+a2':list(map(int,n1+n2+ap))}
OUT2['A2web_roots_E12coords']=[list(map(int,r)) for r in webroots]
OUT2['p,pp (web) = n3-n1-n2, n4-n1-n2']=[bool(p==n3-n1-n2 or p==n4-n1-n2), bool(pp==n3-n1-n2 or pp==n4-n1-n2)]
# classify all tets in box by perp det in Q
Bmat=B  # columns n1,n2,web1,web2,a,ap-a in E12 coords
def det_perp(t):
    vs=[Bmat*Matrix([int(x) for x in fut[i]]) for i in t]
    K=perp_of(vs); return int(gram(K).det())
cnt=Counter(); cnt_n1=Counter(); cnt_c12=Counter()
for t in tets:
    d=det_perp(t); cnt[d]+=1
    if any((fut[x]==n1v).all() for x in t): cnt_n1[d]+=1
    if t in c12: cnt_c12[d]+=1
OUT2['perp_det_all_tets_in_box']=dict(cnt); OUT2['perp_det_tets_with_n1']=dict(cnt_n1); OUT2['perp_det_tets_with_n1n2']=dict(cnt_c12)
# orbits of the 12 tets containing n1,n2 under W(A2_web) x W(A2_E8) (reflections as maps on Q(E12)), swap n1<->n2 = s_B10
def refl_v(r): return lambda x: x-ip(x,r)*r
gens=[refl_v(r) for r in (list(webroots)+A2E8)]
gens_swap=refl_v(vec(10))
tetsQ=[]
for (_,x),(_,y) in [ (( 'web',x),('web',y)) for x in webroots for y in webroots if ip(x,y)==1 and tuple(x)<tuple(y)]:
    tetsQ.append(frozenset([tuple(n1),tuple(n2),tuple(n1+n2+x),tuple(n1+n2+y)]))
for x in A2E8:
    for y in A2E8:
        if ip(x,y)==1 and tuple(x)<tuple(y): tetsQ.append(frozenset([tuple(n1),tuple(n2),tuple(n1+n2+x),tuple(n1+n2+y)]))
def img(T,g): return frozenset(tuple(g(Matrix(v))) for v in T)
def orbits(Ts,gs):
    seen=set(); orbs=[]
    for T in Ts:
        if T in seen: continue
        orb={T}; fr=[T]
        while fr:
            nf=[]
            for X in fr:
                for g in gs:
                    Y=img(X,g)
                    if Y not in orb: orb.add(Y); nf.append(Y)
            fr=nf
        seen|=orb; orbs.append(len(orb))
    return orbs
OUT2['orbit_sizes_12_tets_under_W(A2)xW(A2)']=orbits(tetsQ,gens)
OUT2['orbit_sizes_with_swap_s_B10']=orbits(tetsQ,gens+[gens_swap])
# s_B10 maps n1<->n2 and keeps A2_web? check s_B10 on web roots
OUT2['s_B10 keeps web roots']=all(tuple(gens_swap(r)) in {tuple(x) for x in webroots} for r in webroots)
OUT2['s_B10 keeps A2E8 roots']=all(tuple(gens_swap(r)) in {tuple(x) for x in A2E8} for r in A2E8)
# six choices of (a,a'): b-pairing of t''=a+a'
ch=[]
for x in A2E8:
    for y in A2E8:
        if ip(x,y)==1 and tuple(x)<tuple(y): ch.append(int(ip(bE,x+y)))
OUT2['b.(a+a2) for the six choices']=sorted(ch)
OUT2['rho=projection of b on A2E8 = a2-a? norm']=int(ip(ap-a,ap-a)); OUT2['b-(a2-a) perp A2E8']=bool(ip(bE-(ap-a),a)==0 and ip(bE-(ap-a),ap)==0)
OUT2['(b-rho)^2']=int(ip(bE-(ap-a),bE-(ap-a)))
# W(E8)-orbit of M'' = E8-type with n1,n2: check via perp det of 20 random E8-type tets
import random
random.seed(1)
pairsE=[(x,y) for x in E8r for y in E8r if ip(x,y)==1]
dets=Counter()
for x,y in random.sample(pairsE,25):
    K=perp_of([n1,n2,n1+n2+x,n1+n2+y]); dets[int(gram(K).det())]+=1
OUT2['perp_det_25_random_E8type']=dict(dets)
# days: S4 actions: s_B10,s_B11,s_B12 on links
for nm,i in (('s10',10),('s11',11),('s12',12)):
    OUT2[nm+' on n1..n4']=[ [j+1 for j in range(4) if refl_v(vec(i))(ns[k])==ns[j]][0] for k in range(4)]
json.dump(OUT2,open('<local-path>','w'),indent=1,default=str)
for k,v in OUT2.items(): print(k,':',v)
