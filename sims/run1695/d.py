import sys, json, numpy as np, itertools
from fractions import Fraction as Fr
sys.path.insert(0,'<local-path>')
from lib70 import *
out={}
# neutral colourless Higgs-shaped roots
def neutral_colourless(h): return CH.electric(h)==0 and tuple(CH.colour(h))==(0,0)
NC=[h for h in H if neutral_colourless(h)]
out['n Higgs-shaped roots (orbit 60)']=len(H); out['n neutral colourless']=len(NC)
ht=lambda r:int(sum(r)); nrm=lambda r:int(r@np.array(r) if False else np.array(r)@G@np.array(r))
out['neutral roots: coords, D5 w, A3 w, height']=[(r,d5w(r),a3w(r),ht(r)) for r in NC]
# pairs
members_of={}
pairs={}  # (e1 idx, e2 idx) -> h
for e1 in Mp:
    for e2 in Mp:
        h=add(e1,e2)
        if h in isroot and h in NC: pairs[(e1,e2)]=h
out['n neutral crossing arcs (e1,e2) both orders']=len(pairs)
# per copy pair: set of roots
cp={}
for (e1,e2),h in pairs.items():
    cp.setdefault((copy_of[e1],copy_of[e2]),set()).add(h)
out['copy pair -> number of distinct roots']={str(k):len(v) for k,v in sorted(cp.items())}
# check each neighbour unique
nb={}
for (e1,e2),h in pairs.items(): nb.setdefault(e1,[]).append(e2)
out['neutral neighbours per point']=sorted(set(len(v) for v in nb.values()))
vec=lambda *rs: tuple(sum(x) for x in zip(*rs))
def ev_of(v): return float(np.sqrt(np.array(v)@G@np.array(v)))
res=[]
tri_results={}
# triangle copies (0,1,2) and all triples
for tri in itertools.combinations(range(4),3):
    i0,i1,i2=tri
    rows=[]
    for m in range(16):
        # a_i = member m, copy i ; b_i = member mate, copy i
        a={}; b={}
        for r in Mp:
            if mem_of[r]==m: a[copy_of[r]]=r
        # mate member via crossing partner of a[i0] at copy i1
        pm=None
        for e2 in nb[a[i0]]:
            if copy_of[e2]==i1: pm=mem_of[e2]
        for r in Mp:
            if mem_of[r]==pm: b[copy_of[r]]=r
        # check all required edges exist
        edges=[(a[i0],b[i1]),(a[i2],b[i1]),(a[i2],b[i0]),(a[i1],b[i0]),(a[i1],b[i2]),(a[i0],b[i2])]
        ok=all(e in pairs for e in edges)
        hs=[pairs[e] for e in edges]
        alt=tuple(np.array(hs[0])-np.array(hs[1])+np.array(hs[2])-np.array(hs[3])+np.array(hs[4])-np.array(hs[5]))
        v3=vec(pairs[(a[i0],b[i1])],pairs[(a[i1],b[i2])],pairs[(a[i2],b[i0])])   # h01+h12+h20 one sense
        v3r=vec(pairs[(a[i0],b[i2])],pairs[(a[i2],b[i1])],pairs[(a[i1],b[i0])])  # other sense
        full=vec(*hs)
        # cocycle loop sign: Frenkel-Kac eps
        def eps(x,y):
            s=0
            for i in range(8):
                for j in range(8):
                    if i==j: s+= x[i]*y[j]
                    elif i<j and G[i,j]==-1: s+= x[i]*y[j]
            return -1 if s%2 else 1
        sign=int(np.prod([eps(*e) for e in edges]))
        rows.append({'member':m,'name':stdname(a[i0]),'edges ok':ok,'alt sum (h1-h2+h3-h4+h5-h6)':alt,'plain 3-sum v (h01+h12+h20)':v3,'v height':ht(v3),'|v|^2':int(np.array(v3)@G@np.array(v3)),'D5 w':d5w(v3),'A3 w':a3w(v3),'v(other sense)':v3r,'|v - v_other|':ev_of(tuple(np.array(v3)-np.array(v3r))),'cocycle loop sign':sign,'neutral?':bool(neutral_colourless(tuple(v3))) if tuple(v3) in isroot else 'not a root'})
    tri_results[str(tri)]=rows
out['triangles']=tri_results
# summary
summ={}
for tri,rows in tri_results.items():
    summ[tri]={'all edges ok':all(r['edges ok'] for r in rows),'alt sums all zero':all(all(x==0 for x in r['alt sum (h1-h2+h3-h4+h5-h6)']) for r in rows),
      'plain v: heights':sorted(set(r['v height'] for r in rows)),'plain v: norms^2':sorted(set(r['|v|^2'] for r in rows)),'distinct v':len(set(r['plain 3-sum v (h01+h12+h20)'] for r in rows)),
      'cocycle loop signs':{s:sum(1 for r in rows if r['cocycle loop sign']==s) for s in (1,-1)},'|v-v_other| set':sorted(set(round(r['|v - v_other|'],6) for r in rows))}
out['summary']=summ
for t,s in summ.items(): print(t,s)
# member dependence detail for triangle (0,1,2)
for r in tri_results['(0, 1, 2)']: print(r['member'],r['name'],r['plain 3-sum v (h01+h12+h20)'],r['v height'],r['|v|^2'],r['D5 w'],r['A3 w'],r['cocycle loop sign'])
# natural xi: Phi = xi.v ; ht pairing
r0=tri_results['(0, 1, 2)'][0]
out['example v']=r0['plain 3-sum v (h01+h12+h20)']
# xi candidates: (2 pi/30) rho^vee -> Phi = 2 pi ht/30
for hh in sorted(set(r['v height'] for r in tri_results['(0, 1, 2)'])):
    out['Phi at xi=(2pi/30)rho^vee, height %d'%hh]=2*np.pi*hh/30
    out['height needed for Phi = 2/3 at that xi']=(2/3)*30/(2*np.pi)
json.dump(out,open('d_results.json','w'),indent=1,default=str)
