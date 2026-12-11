# Round 2 rules (written after round 1 showed 0 hits and D7 = 84): V' = V - W_j(k), j = 0..8,
# W_j = squared-minor weight of bases with exactly j links among links 0..6 (G8) / among links 0..7 (G9).
from rules import *
import itertools
X=ORB[:30].astype(np.float64)
res={}
for k in (11,20,28):
    W7=np.zeros(9); W8=np.zeros(9)
    combos=itertools.combinations(range(k),8)
    while True:
        ch=list(itertools.islice(combos,200000))
        if not ch: break
        idx=np.array(ch)
        M=X[idx]                      # (n,8,8)
        d=np.rint(np.linalg.det(M)).astype(np.int64)**2
        c7=(idx<7).sum(1); c8=(idx<8).sum(1)
        for j in range(9):
            W7[j]+=d[c7==j].sum(); W8[j]+=d[c8==j].sum()
    res[k]=(W7.astype(int).tolist(),W8.astype(int).tolist())
    print(k,'total',int(W7.sum()),'vp',vp(k),'W7',res[k][0],'W8',res[k][1],flush=True)
json.dump(res,open('round2.json','w'))
V=[vp(k) for k in Ks]
for tag,ix in (('G8',0),('G9',1)):
    for j in range(9):
        vals=[V[i]-res[k][ix][j] for i,k in enumerate(Ks)]
        if vals[0]<=0: print(tag,j,'invalid (V11 -> %s)'%vals[0]); continue
        mid=float(vals[1]/vals[0]); end=float(vals[2]/vals[0])
        dm=mid/GM-1; de=end/3477.6-1
        print(tag,'j=%d'%j,[int(v) for v in vals],'mid %.4f dm %+.2e end %.3f de %+.2e'%(mid,dm,end,de),'HIT' if abs(dm)<1e-4 and abs(de)<1e-4 else '')
