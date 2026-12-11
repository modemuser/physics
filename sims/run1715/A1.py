from lib15 import *
import json
res={}
# (i) lattice
S=frame14()
G=S@S.T
res['gram_s']=dict(diag=float(G[0,0]),off=float(G[0,1]),sumzero=float(np.abs(S.sum(0)).max()))
print('s_i.s_i',G[0,0],'s_i.s_j',G[0,1],'sum',np.abs(S.sum(0)).max())
print('visible parts v_i (x,y,z)*sqrt2:'); print(np.round(S[:,:3]*np.sqrt(2),12))
print('hidden parts:'); print(S[:,3:])
print('tight frame visible sum v v^T:',np.round(S[:,:3].T@S[:,:3],12).tolist())
print('hidden sum', np.round(S[:,3:].T@S[:,3:],12).tolist(), 'cross', np.abs(S[:,:3].T@S[:,3:]).max())
# time part: n_i = m/6 + s_i, m=sum n_i, m^2=-30 ; time comp^2 = 5/6
print('time part^2 per link (in units of unit timelike vector) =',5/6,'; |s|^2 =',5/6,'; n^2 =',5/6-5/6)
# (ii) single-walker
def check_law(S,ks):
    err=0
    for k in ks:
        U=Uwalk(S,k); ev=np.linalg.eigvals(U); ph=np.angle(ev)
        w=wlaw(S,k)
        # moving eigenvalues e^{+-iw}
        err=max(err,min(abs(ev-np.exp(1j*w)))+min(abs(ev-np.exp(-1j*w))))
    return err
rng=np.random.default_rng(1)
print('law check E14 (12x12 Rev D S), err',check_law(S,[rng.normal(size=5)*0.3 for _ in range(5)]))
U=Uwalk(S,np.array([0.2,0.1,-0.3,0.2,0.1])); print('phases (sorted)',np.round(np.sort(np.angle(np.linalg.eigvals(U))),4))
# cone speed per tick, isotropy second order in 5D
for name,SS in (('E12',frame12()),('E13',frame13()),('E14',S)):
    N=SS.shape[0]; d=SS.shape[1]
    print(name,'N',N,'c=1/sqrt(N)=',1/np.sqrt(N),'  sum s s^T = ',np.round(SS.T@SS,6).diagonal())
# anisotropy: visible slice. fixed omega, find |k| along directions
from scipy.optimize import brentq
def kmag(SS,d,om):
    d=np.asarray(d,float); d=d/np.linalg.norm(d)
    dd=np.zeros(SS.shape[1]); dd[:len(d)]=d
    f=lambda a: wlaw(SS,a*dd)-om
    return brentq(f,1e-9,np.pi/ (np.abs(SS@dd).max()) *0.999) 
dirs={'axis z':[0,0,1],'(110)':[1,1,0],'(111)':[1,1,1]}
an={}
for name,SS in (('E12',frame12()),('E13',frame13()),('E14',S)):
    an[name]={}
    c=1/np.sqrt(SS.shape[0])
    for om in (0.1,0.3,0.6):
        sp={dn:om/kmag(SS,d,om)/c for dn,d in dirs.items()}   # phase speed / c at fixed omega
        v=list(sp.values()); an[name][om]=dict(sp=sp,spread=(max(v)-min(v))/np.mean(v))
        print(name,'omega',om,'phase speed/c:',{k:round(x,5) for k,x in sp.items()},'spread %.3f%%'%(100*an[name][om]['spread']))
# 4th-order coefficient: w^2 = c^2 k^2 (1 + a4 (k^2) + b4 (sum k_i^4/k^4) k^2) fit via exact series for E14 visible
# analytic E14: w^2 = k^2/6 + k^4/432 - sum k_i^4/144   (derived by hand), check numerically
k=np.array([0.05,0.03,-0.04]); kk=np.concatenate([k,[0,0]])
w2=wlaw(S,kk)**2; ser=(k@k)/6+(k@k)**2/432-np.sum(k**4)/144
print('E14 series check: exact w^2',w2,'series',ser,'diff',w2-ser)
# full 5D (hidden) anisotropy at fixed omega, random directions
def spread5(SS,om,n=400):
    sp=[]
    for _ in range(n):
        d=rng.normal(size=SS.shape[1]); d/=np.linalg.norm(d)
        a=brentq(lambda a: wlaw(SS,a*d)-om,1e-9,2.0)
        sp.append(om/a)
    sp=np.array(sp); return sp.min(),sp.max(),(sp.max()-sp.min())/sp.mean()
for name,SS in (('E12',frame12()),('E13',frame13()),('E14',S)):
    c=1/np.sqrt(SS.shape[0])
    for om in (0.1,0.3):
        lo,hi,s=spread5(SS,om); print(name,'full %dD random dirs omega %.1f: speed/c range'%(SS.shape[1],om),round(lo/c,5),round(hi/c,5),'spread %.3f%%'%(100*s))
        an[name]['full%g'%om]=s
res['aniso']={n:{str(k):(v if not isinstance(v,dict) else v) for k,v in d.items()} for n,d in an.items()}
json.dump(res,open('A1.json','w'),default=float)
