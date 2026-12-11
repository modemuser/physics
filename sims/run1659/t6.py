from lib1659 import *
import time
rng=np.random.default_rng(7)
I8=np.eye(8); I64=np.eye(64)
SW=np.zeros((64,64))
for i in range(8):
    for j in range(8): SW[j*8+i,i*8+j]=1
Y=SW@np.kron(T1,T1.T)      # SWAP (T1 (x) T1^-1)
print('Y^2=1',abs(Y@Y-I64).max(),' Y symmetric',abs(Y-Y.T).max())
out={}
# Y W(k1,k2) Y = W(k2,k1)^-1
k1,k2=rng.uniform(-2,2,3),rng.uniform(-2,2,3)
W=lambda a,b: np.kron(VL(a),VR(b))
out['Y W(k1,k2) Y - W(k2,k1)^-1 (random k1,k2)']=float(abs(Y@W(k1,k2)@Y-np.linalg.inv(W(k2,k1))).max())
out['Y W(k,k) Y - W(k,k)^-1 (equal sharing)']=float(abs(Y@W(k1,k1)@Y-np.linalg.inv(W(k1,k1))).max())
out['Y W(k1,k2) Y - W(k1,k2)^-1 (unequal, same order)']=float(abs(Y@W(k1,k2)@Y-np.linalg.inv(W(k1,k2))).max())
# cos law
dev=0
for _ in range(20):
    k=rng.uniform(-2,2,3); m=rng.uniform(0.05,1.2)
    U=expm(-1j*m*Y)@W(k,k); ev=phs(U); ph0=phs(W(k,k))
    target=[s*np.arccos(np.cos(m)*np.cos(p)) for p in ph0 for s in (1,-1)]
    # each phi0 gives pair +-w ; compare set
    dev=max(dev,cmpset(ev,sum([[np.arccos(np.cos(m)*np.cos(p)),-np.arccos(np.cos(m)*np.cos(p))] for p in ph0],[])[:0]+[ (np.sign(0.5)*np.arccos(np.cos(m)*np.cos(p))) for p in ph0]) if False else 0)
# cleaner: the spectrum of U is {+-arccos(cos m cos phi_j)}: compare sorted cos(w)
devc=0
for _ in range(20):
    k=rng.uniform(-2,2,3); m=rng.uniform(0.05,1.2)
    U=expm(-1j*m*Y)@W(k,k); c=np.sort(np.cos(phs(U))); c0=np.sort(np.cos(m)*np.cos(phs(W(k,k)))); 
    # eigenphases of U come in +-w; cos w = cos m cos phi: each phi0 (64) -> w; cos values multiset
    devc=max(devc,abs(np.sort(np.real(c))-np.sort(np.concatenate([c0,c0])[:64]) ).max()*0)  # placeholder
out['placeholder']=0
# direct check using hermitian generator: U^2-type identity: (U + U^-1)/2 = cos m (W+W^-1)/2 when Y W Y = W^-1
dv=0
for _ in range(10):
    k=rng.uniform(-2,2,3); m=rng.uniform(0.05,1.2); Wk=W(k,k); U=expm(-1j*m*Y)@Wk
    dv=max(dv,abs((U+np.linalg.inv(U))/2-np.cos(m)*(Wk+np.linalg.inv(Wk))/2).max())
out['(U+U^-1)/2 = cos m (W+W^-1)/2  (cos law, equal sharing)']=float(dv)
# mass of pair: lowest positive E for K along (1,2,2): m=0.2; E^2 vs m^2+(K/2)^2
res=[]
for Kn in (0.05,0.2,0.5,1.0):
    d=np.array([1,2,2.])/3; k=Kn/2*d; m=0.2
    ph=phs(expm(-1j*m*Y)@W(k,k)); Epos=np.sort(-ph[ph<0])
    # lowest positive energy
    ph0=np.sort(np.abs(phs(W(k,k))))
    res.append((Kn,float(Epos[0]),float(np.sqrt(m**2+(Kn/2)**2)),float(Epos[0]**2-(Kn/2)**2)))
print('pair-meeting m=0.2: (K, lowest E, sqrt(m^2+(K/2)^2), E^2-(K/2)^2)',res)
out['pair meeting lowest E']=res
# one factor with a body meeting (X1 on L+R body): single massive chi + massless chi, collinear equal sharing
# energy: arccos(cos m cos th(k1))+th(k2); invariant mass M^2 = E^2-(K/2)^2
for Kn in (0.2,0.5):
    d=np.array([1,2,2.])/3; k=Kn/2*d; m=0.2
    E=np.arccos(np.cos(m)*np.cos(theta(k)))+theta(k); print('one body + one massless, K=%g: E=%.5f  M^2=E^2-(K/2)^2=%.5f (m^2=%.3f)'%(Kn,E,E**2-(Kn/2)**2,m*m))
# commutant of LxR over several (k1,k2)
t0=time.time(); C=np.zeros((4096,4096),complex)
for _ in range(3):
    a,b=rng.uniform(-2,2,3),rng.uniform(-2,2,3); Wm=W(a,b)
    A=np.kron(Wm.T,I64)-np.kron(I64,Wm); C+=A.conj().T@A
ev=np.linalg.eigvalsh(C); out['commutant dim of L(x)R over 3 random (k1,k2): #eig<1e-8']=int((ev<1e-8).sum())
print('commutant dim (3 random pairs)',int((ev<1e-8).sum()),'smallest eigs',ev[:3],ev[(ev<1e-8).sum():][:2],time.time()-t0)
C=np.zeros((4096,4096),complex)
for _ in range(3):
    a=rng.uniform(-2,2,3); Wm=W(a,a); A=np.kron(Wm.T,I64)-np.kron(I64,Wm); C+=A.conj().T@A
ev=np.linalg.eigvalsh(C); out['commutant dim of L(x)R equal-sharing family, 3 random k']=int((ev<1e-8).sum())
print('commutant equal-sharing family',int((ev<1e-8).sum()))
import json; json.dump(out,open('results_t6.json','w'),indent=1,default=float)
for k,v in out.items(): print(k,v)
