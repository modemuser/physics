import numpy as np, json, math
from collections import Counter, defaultdict
from e8lib import *
S=simple_roots(); R=roots(); Sinv=np.linalg.inv(S)
def ball(maxn, half):
    # doubled coordinates: integer coords y=2x; norm sum y^2/4 <= maxn
    B=4*maxn; parts=np.zeros((1,0),dtype=np.int64); ns=np.zeros(1,dtype=np.int64)
    vals=np.arange(-int(math.isqrt(B)) -1, int(math.isqrt(B))+2)
    vals=vals[(vals%2!=0)] if half else vals[(vals%2==0)]
    for i in range(8):
        newp=[];newn=[]
        for y in vals:
            m=ns+y*y<=B
            if m.any():
                newp.append(np.hstack([parts[m],np.full((m.sum(),1),y)])); newn.append(ns[m]+y*y)
        parts=np.vstack(newp); ns=np.concatenate(newn)
    return parts,ns
vecs=[]
for half in (False,True):
    p,n=ball(16,half)
    x=p/2.0
    ok=(np.rint(x.sum(1)).astype(int)%2==0)
    vecs.append(x[ok])
X=np.vstack(vecs); N2=np.rint((X*X).sum(1)).astype(int)
cnt=Counter(N2.tolist()); print({k:cnt[k] for k in sorted(cnt) if k<=12})
sig3=lambda n: sum(d**3 for d in range(1,n+1) if n%d==0)
theta=[240*sig3(n) for n in range(1,9)]
print('theta pred',theta)
out={'shell_counts':{int(k):int(cnt[k]) for k in sorted(cnt) if 0<k<=16},'theta_pred':{2*(i+1):theta[i] for i in range(8)}}
out['shell_ok']=all(cnt[2*(i+1)]==theta[i] for i in range(8))
# classes mod 4Q
Cc=np.rint(X@Sinv).astype(np.int64)
assert np.allclose(Cc@S,X,atol=1e-9)
key=lambda c:(c%4)@(4**np.arange(8))
K=key(Cc)
order=np.argsort(N2,kind='stable')
best={}
for i in order:
    k=int(K[i])
    if k not in best: best[k]=i
print('classes found',len(best))
# Theta of each class
res=defaultdict(list)
for k,i in best.items():
    v=X[i]; d=np.rint(R@v).astype(int)   # v.e integers
    th=np.cos(2*np.pi*d/4).sum()/240
    res[(round(th,9))].append(int(N2[i]))
rows=[]
for th in sorted(res,reverse=True):
    c=Counter(res[th]); rows.append((th,len(res[th]),dict(sorted(c.items()))))
    print(th,len(res[th]),dict(sorted(c.items())))
out['classes_by_theta']=[(float(a),b,{int(k):int(v) for k,v in c.items()}) for a,b,c in rows]
out['total_classes']=len(best)
# count minimal-norm rep classes by norm
mn=Counter(int(N2[i]) for i in best.values()); out['classes_by_minnorm']=dict(sorted(mn.items()))
print('classes by min norm',dict(sorted(mn.items())))
# Weyl group order from Cartan det chain: compute via orbit-stabiliser: |W|=240 * |W(E7)|; known orders: do by counting
# |W(E8)| = prod of (degrees) = 2*8*12*14*18*20*24*30
deg=[2,8,12,14,18,20,24,30]; out['weyl_order_from_degrees']=int(np.prod(deg))
out['H4_fold_golden']=None
# 120 lines, 2025 frames: count orthogonal 8-cliques
lines=[]; seen=set()
for i,r in enumerate(R):
    if tuple(np.round(-r*2).astype(int)) in seen: continue
    seen.add(tuple(np.round(r*2).astype(int))); lines.append(i)
L=R[lines]; G=np.rint(L@L.T).astype(int); orth=(G==0)
nb=[set(np.nonzero(orth[i])[0]) for i in range(120)]
cnt8=0
def ext(cl,cands):
    global cnt8
    if len(cl)==8: cnt8+=1; return
    for c in sorted(cands):
        if c>cl[-1]: ext(cl+[c],cands&nb[c])
for i in range(120): ext([i],nb[i])
out['n_lines']=120; out['n_frames']=cnt8; print('lines',len(lines),'frames',cnt8)
np.save('lines.npy',L)
json.dump(out,open('results_b.json','w'),indent=1)
