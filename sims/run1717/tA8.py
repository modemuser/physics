from lib17 import *
import json
rng=np.random.default_rng(3)
fam={'I xyz':lambda k:TI(k,(0,1,2)),'IIa xyz d1':lambda k:TII(k,(0,1,2),1),'IIa xyz d0':lambda k:TII(k,(0,1,2),0),'IIb xyz d0':lambda k:TIIb(k,(0,1,2),0,'fwd')}
# frozen bands and degeneracies at generic k
for nm,f in fam.items():
    nfz=0; degs=[]
    for _ in range(200):
        k=rng.uniform(-3,3,3); ph=np.angle(np.linalg.eigvals(f(k))); nfz+=int(sum((abs(ph)<1e-6)|(abs(abs(ph)-np.pi)<1e-6)))
        pp=np.sort(ph[ph>1e-9]); gaps=np.diff(pp); degs.append(int(sum(gaps<1e-8)))
    print(nm,'frozen bands (phase 0 or pi) over 200 random k:',nfz,'; degenerate positive-phase pairs per k (max,min):',max(degs),min(degs))
# helicity of each band, k along x and (1,1,1), K=0.05: helicity operator (i/2) khat.L on the left index of both blocks (complexified)
def hel(f,khat,K):
    khat=np.array(khat,float); khat/=np.linalg.norm(khat); k=K*khat
    T=f(k); ew,vv=np.linalg.eig(T); Lk=sum(khat[a]*np.kron(np.eye(2),L3[a]) for a in range(3)); H=0.5j*Lk
    # group degenerate eigenvalues
    ph=np.angle(ew); order=np.argsort(ph); out=[]; i=0
    while i<8:
        j=i
        while j+1<8 and abs(ph[order[j+1]]-ph[order[i]])<1e-6: j+=1
        idx=order[i:j+1]; Vs=vv[:,idx]; Q,_=np.linalg.qr(Vs); out.append((round(float(ph[order[i]]),4),len(idx),round(float(np.real(np.trace(Q.conj().T@H@Q)/len(idx))),4))); i=j+1
    return out
for nm,f in fam.items():
    for kh in ([1,0,0],[1,1,1]):
        print(nm,'helicity per band at k along',kh,hel(f,kh,0.3))
