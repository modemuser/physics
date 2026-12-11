from rules import *
import itertools
rootset=[tuple(int(x) for x in r) for r in ROOTS]
def orbit_of(v,n=30):
    o=[np.array(v,dtype=np.int64)]
    for _ in range(n-1): o.append(T@o[-1])
    return np.array(o)
seen={}; orbs=[]
starts=[('theta',TH)]+[('a%d'%(i+1),np.eye(8,dtype=np.int64)[i]) for i in range(8)]
for name,v in starts:
    o=orbit_of(v); key=frozenset(tuple(int(x) for x in r) for r in o)
    if key in seen: print(name,'in the orbit of',seen[key]); continue
    seen[key]=name; orbs.append((name,o))
print('orbits found from theta + simple roots:',[n for n,_ in orbs])
# add remaining orbits by scanning roots
allr=set(rootset); cov=set().union(*seen.keys())
for r in rootset:
    if r not in cov:
        o=orbit_of(r); key=frozenset(tuple(int(x) for x in q) for q in o); seen[key]='r%d'%len(orbs); orbs.append(('r%d'%len(orbs),o)); cov|=key
print('total orbits',len(orbs),[ (n,len(o)) for n,o in orbs])
def V(X): return bases(np.array(X)) if len(X)>=8 else Fr(0)
VPk={}
for n,o in orbs:
    VPk[n]={k:V(o[:k]) for k in Ks}
    print(n,'Vp at 11,20,28:',[int(VPk[n][k]) for k in Ks],'ratios mid/e %.3f end/e %.3f'%(float(VPk[n][20]/VPk[n][11]) if VPk[n][11] else float('nan'),float(VPk[n][28]/VPk[n][11]) if VPk[n][11] else float('nan')))
# union windows
print('--- union of first k links of orbit a and first k of orbit b (a<b), k=11,20,28')
U={}
for (na,oa),(nb,ob) in itertools.combinations(orbs,2):
    for k in Ks:
        U[(na,nb,k)]=V(np.vstack([oa[:k],ob[:k]]))
print('--- union of first k//2 of each (k even: 20, 28; 11 -> 5 and 6)')
U2={}
for (na,oa),(nb,ob) in itertools.combinations(orbs,2):
    for k in Ks:
        U2[(na,nb,k)]=V(np.vstack([oa[:k//2],ob[:k-k//2]]))
def ratios(D,label):
    hits=[]
    best=[]
    for (na,nb) in set((a,b) for a,b,k in D):
        v=[D[(na,nb,k)] for k in Ks]
        if v[0]==0: continue
        mid=float(v[1]/v[0]); end=float(v[2]/v[0])
        best.append((abs(mid/GM-1)+abs(end/3477.6-1),na,nb,mid,end,[int(x) for x in v]))
        if abs(mid/GM-1)<0.01 and abs(end/3477.6-1)<0.01: hits.append((na,nb,mid,end))
    best.sort()
    print(label,'pairs with V11>0:',len(best),'; within 1 percent on both:',hits)
    for b in best[:4]: print('  best',b)
ratios(U,'union k+k'); ratios(U2,'union k/2+k/2')
# one k, three orbits: all ordered triples of orbits at k=11..30 whose Vp ratios are within 1 percent of 206.77 and 3477.2 (sorted)
hits=0; tot=0
allv={}
for k in range(8,31):
    for n,o in orbs: allv[(n,k)]=V(o[:k])
cnt=0
for k in range(8,31):
    vals=[(allv[(n,k)],n) for n,o in orbs if allv[(n,k)]>0]
    for a,b,c in itertools.permutations(vals,3):
        if a[0]<b[0]<c[0]:
            tot+=1
            m=float(b[0]/a[0]); e=float(c[0]/a[0])
            if abs(m/206.768283-1)<0.01 and abs(e/3477.2-1)<0.01: hits+=1; print('HIT one k',k,a[1],b[1],c[1],m,e)
print('one k, three orbits: triples tested',tot,'hits within 1 percent on both',hits)
print('spread of Vp_k over 9 orbit starts at k=20:',[ (n,int(allv[(n,20)])) for n,_ in orbs])
json.dump({'orbit_vp':{n:{k:int(v) for k,v in d.items()} for n,d in VPk.items()}},open('partD.json','w'))
