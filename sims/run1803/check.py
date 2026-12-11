from lib03 import *
import json,time
res={}
# --- 1. unitarity + shell on 24^3 grid
Ng=24; g=2*np.pi*(np.arange(Ng)+0.5)/Ng-np.pi    # offset grid avoids special points; also add axes grid below
Q=np.stack(np.meshgrid(g,g,g,indexing='ij'),-1).reshape(-1,3)
Q2=2*np.pi*np.stack(np.meshgrid(*(3*[np.arange(Ng)/Ng]),indexing='ij'),-1).reshape(-1,3)-np.pi   # includes axes and k=0 region
out={}
for m in (0.1,0.3,1.0):
    for name,QQ in (('offset',Q),('onaxes',Q2)):
        U=U_b(QQ,m)
        un=np.abs(np.conj(np.swapaxes(U,1,2))@U-np.eye(16)).max()
        ph=np.angle(np.linalg.eigvals(U)); ph.sort(axis=1)
        # prediction from eigenphases of V_L (8) -> +-arccos(cos m cos phi_j)
        phL=np.angle(np.linalg.eigvals(U_b(QQ,0.0)[:,:8,:8]))
        om=np.arccos(np.cos(m)*np.cos(phL)); pred=np.concatenate([om,-om],axis=1); pred.sort(axis=1)
        dev=np.abs(ph-pred).max()
        # analytic labels: VL phases {0,pi,+-phi_w,+-theta,+-(pi-theta)}
        an=np.stack([0*phi_w(QQ),np.pi+0*phi_w(QQ),phi_w(QQ),-phi_w(QQ),phi_t(QQ),-phi_t(QQ),np.pi-phi_t(QQ),-(np.pi-phi_t(QQ))],1)
        an=np.where(an>np.pi-1e-12,-np.pi,an); 
        om2=np.arccos(np.cos(m)*np.cos(an)); pred2=np.sort(np.concatenate([om2,-om2],1),1)
        dev2=np.abs(ph-pred2).max()
        out[f'm{m}_{name}']=dict(npts=len(QQ),unitarity=float(un),shell_dev_VLphases=float(dev),shell_dev_analytic_bandlabels=float(dev2))
        print(m,name,len(QQ),un,dev,dev2)
res['shell']=out
# --- 2. census at a generic k and at k=0 and an axis
cens={}
for lab,q in (('generic',np.array([.37,.21,.53])),('axis',np.array([.4,0,0])),('diag',np.array([.3,.3,.3])),('rest',np.zeros(3))):
    m=.3; U=U_b(q[None],m)[0]; ev=np.linalg.eigvals(U); ph=np.sort(np.angle(ev))
    # classify by E=-phase
    lst=[]
    for p in ph: lst.append(round(float(p),5))
    cens[lab]=dict(phases=lst,
        w_type=int(sum(abs(abs(p)-om_w(q,m))<1e-9 for p in ph)),t_type=int(sum(abs(abs(p)-om_t(q,m))<1e-9 for p in ph)),
        flat_m=int(sum(abs(abs(p)-m)<1e-9 for p in ph)),flat_pi_m=int(sum(abs(abs(p)-(np.pi-m))<1e-9 for p in ph)),
        heavy=int(sum(abs(abs(p)-np.arccos(-np.cos(m)*np.cos(phi_t(q))*1.0 if False else np.cos(m)*np.cos(np.pi-phi_t(q))))<1e-9 for p in ph)))
    print(lab,cens[lab])
res['census']=cens
# --- 3. real-space 3D pair step vs k-space on N=8, random state
def tick8_real(psi,G):
    PP=[(I4-1j*G[a])/2 for a in range(3)]; PM=[(I4+1j*G[a])/2 for a in range(3)]
    psi=np.einsum('ij,j...->i...',S8.astype(complex),psi); f=psi[:4]; b=psi[4:]
    def Fa(u,a): return np.roll(np.einsum('ij,j...->i...',PP[a],u),1,axis=a+1)+np.roll(np.einsum('ij,j...->i...',PM[a],u),-1,axis=a+1)
    for a in (0,1,2): f=Fa(f,a)
    for a in (2,1,0): b=Fa(b,a)
    return np.concatenate([b,f],0)
def pair_real(psi,m):
    o=np.concatenate([tick8_real(psi[:8],Lq),tick8_real(psi[8:],Rq)],0)
    return np.cos(m)*o-1j*np.sin(m)*np.einsum('ij,j...->i...',X16,o)
def pair_k(psi,m):
    N=psi.shape[1]; qq=2*np.pi*np.fft.fftfreq(N)
    Qg=np.stack(np.meshgrid(qq,qq,qq,indexing='ij'),-1).reshape(-1,3)
    c=np.fft.fftn(psi,axes=(1,2,3)).reshape(16,-1).T
    U=U_b(Qg,0.3); out=np.einsum('mij,mj->mi',U,c).T.reshape(psi.shape)
    return np.fft.ifftn(out,axes=(1,2,3))
rng=np.random.default_rng(0); N=8
psi=rng.normal(size=(16,N,N,N))+1j*rng.normal(size=(16,N,N,N))
a=pair_real(psi,0.3); b=pair_k(psi,0.3)
res['real_vs_k_N8']=float(np.abs(a-b).max()/np.abs(a).max()); print('real vs k',res['real_vs_k_N8'])
# --- 4. 1D reproduction of lib60 tick16 real-space spectrum
sys.path.insert(0,'<local-path>')
import lib84
N1=24; m=0.3
Ub=lib84.build_U(N1,np.full(N1,m)).toarray()
e1=np.sort(np.angle(np.linalg.eigvals(Ub)))
qs=2*np.pi*np.arange(N1)/N1
e2=np.sort(np.concatenate([np.angle(np.linalg.eigvals(U_b(np.array([[q,0,0.]]),m)[0])) for q in qs]))
res['lib60_1D_spectrum_dev']=float(np.abs(e1-e2).max()); print('lib60 1D spectrum',res['lib60_1D_spectrum_dev'])
json.dump(res,open('check.json','w'),indent=1)
