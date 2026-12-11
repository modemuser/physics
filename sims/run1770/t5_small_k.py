from tick import *
np.set_printoptions(precision=4,suppress=True,linewidth=170)
Rp=[R[2],R[0],R[1]]
w1=np.ones(4)
vec=[ -(L[a]@w1) for a in range(3)]                     # three-vector directions in link space
phiP=[np.concatenate([v,v])/np.sqrt(8) for v in vec]      # Rev=+1 vectors
phiM=[np.concatenate([v,-v])/np.sqrt(8) for v in vec]     # Rev=-1 vectors
sP=np.concatenate([w1,w1])/np.sqrt(8); sM=np.concatenate([w1,-w1])/np.sqrt(8)
def S_n(n): return sum(n[a]*D2((L[a]-Rp[a])/2) for a in range(3))
def Sl_n(n): return sum(n[a]*D2(L[a]/2) for a in range(3))
def Sr_n(n): return sum(-n[a]*D2(Rp[a]/2) for a in range(3))
def run(n,kappa):
    n=np.array(n,float); n/=np.linalg.norm(n); k=kappa*n
    V=Vs(k); w,v=np.linalg.eig(V)
    C=np.prod(np.cos(k/2)); Pi=np.prod(np.cos(k)); th=np.arccos(Pi)/2; om=np.arccos(C)
    targets=[("e^{+i th}  (Rev~-1)",np.exp(1j*th)),("e^{+i om}  (Rev~-1)",np.exp(1j*om)),("-e^{-i th} (Maxwell,+freq-stripped)",-np.exp(-1j*th)),
             ("e^{-i th}  (Rev~-1)",np.exp(-1j*th)),("e^{-i om}  (Rev~-1)",np.exp(-1j*om)),("-e^{+i th} (Maxwell)",-np.exp(1j*th)),("+1",1),("-1",-1)]
    print(f"== n={np.round(n,3)} kappa={kappa}  th={th:.5f} om={om:.5f} (K/2={kappa/2:.5f})")
    H=1j*S_n(n); Hl=1j*Sl_n(n); Hr=1j*Sr_n(n)
    for nm,t in targets:
        i=np.argmin(abs(w-t)); 
        if abs(w[i]-t)>1e-8: print(nm,"no match",abs(w[i]-t)); continue
        # degenerate? 
        if np.sum(abs(w-t)<1e-8)>1: print(nm,"degenerate"); 
        x=v[:,i]; x=x/np.linalg.norm(x)
        ex=lambda O: (x.conj()@O@x).real
        Fp=np.array([p@x for p in phiP]); Fm=np.array([p@x for p in phiM])
        wv=(np.linalg.norm(Fp)**2+np.linalg.norm(Fm)**2); ws=abs(sP@x)**2+abs(sM@x)**2
        long_=abs(n@Fp)**2+abs(n@Fm)**2
        print(f"{nm:38s} Rev {ex(Rev):+.3f} h={ex(H):+.3f} (hL {ex(Hl):+.3f} hR {ex(Hr):+.3f}) var(h) {ex(H@H)-ex(H)**2:.3f} | vector wt {wv:.3f} scalar wt {ws:.3f} longit.frac of vector {long_/max(wv,1e-30):.3f}")
for n in [(1,0,0),(1,1,0),(1,1,1),(1,2,3)]:
    for kap in [0.3,0.02]:
        run(n,kap)
