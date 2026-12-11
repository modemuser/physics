from lib17 import *
import json
rng=np.random.default_rng(91)
# (1) mass law check for IIb xyz d0 with zyx d2, IIa xyz d1 with zyx d0 using polar part of a random null element
def intertw(T1,T2,nk=6):
    KS=[rng.uniform(-3,3,3) for _ in range(nk)]
    rows=[np.kron(np.eye(8),T2(-k).T)-np.kron(T1(k).T,np.eye(8)) for k in KS]
    u,s,vh=np.linalg.svd(np.vstack(rows)); nd=int((s<1e-9).sum()); N=[v.reshape(8,8) for v in vh[-nd:]]
    return N
for nm,T1,T2 in (('IIb xyz d0 / zyx d2',lambda k:TIIb(k,(0,1,2),0,'fwd'),lambda k:TIIb(k,(2,1,0),2,'fwd')),
                 ('IIa xyz d1 / zyx d0',lambda k:TII(k,(0,1,2),1),lambda k:TII(k,(2,1,0),0))):
    N=intertw(T1,T2); W=sum(rng.normal()*n for n in N); U,s,Vh=np.linalg.svd(W); sv=np.round(s,4); Wo=U@Vh
    kk=[rng.uniform(-2,2,3) for _ in range(3)]
    inter=max(abs(Wo@T2(-k)-T1(k).T@Wo).max() for k in kk)
    Z=np.zeros((8,8)); X=np.block([[Z,Wo.T],[Wo,Z]]); 
    U0f=lambda k:np.block([[T1(k),Z],[Z,T2(-k)]])
    k=kk[0]; U_=U0f(k); xinv=abs(X@U_@X-np.linalg.inv(U_)).max()
    m=0.37; Um=(np.cos(m)*np.eye(16)-1j*np.sin(m)*X)@U_
    om=np.angle(np.linalg.eigvals(Um)); phi=np.angle(np.linalg.eigvals(U_))
    law=max(min(abs(np.cos(w)-np.cos(m)*np.cos(phi))) for w in om)
    print(nm,'null dim',len(N),'sv of random null elt',sv,'polar intertwines',inter,'X inverts pair',xinv,'cos w = cos m cos phi err',law,'X^2=1',abs(X@X-np.eye(16)).max())
# (2) constant twisted symmetries for C3: P T(k) = eps T(sigma k) P (V-type) or T(sigma k)^T (T-type)
def twisted(f,typ,eps):
    rows=[]
    for _ in range(6):
        k=rng.uniform(-3,3,3); kp=perm_k(k); Tk=f(k); Tp=f(kp)
        if typ=='T': Tp=Tp.T
        rows.append(np.kron(np.eye(8),Tk.T)-eps*np.kron(Tp,np.eye(8)))
    s=np.linalg.svd(np.vstack(rows),compute_uv=False); return int((s<1e-9).sum())
fams={'I xyz':lambda k:TI(k,(0,1,2)),'I zyx':lambda k:TI(k,(2,1,0))}
for d in range(3):
    fams['IIa xyz d%d'%d]=(lambda d:lambda k:TII(k,(0,1,2),d))(d)
    fams['IIb xyz d%d'%d]=(lambda d:lambda k:TIIb(k,(0,1,2),d,'fwd'))(d)
res={}
for nm,f in fams.items():
    r={(t,e):twisted(f,t,e) for t in ('V','T') for e in (1,-1)}
    print(nm,'constant J with J T(k) = eps T(sigma k) J (sigma = C3 on k): null dims',r); res[nm]={str(a):b for a,b in r.items()}
json.dump(res,open('tD5_results.json','w'),indent=1)
