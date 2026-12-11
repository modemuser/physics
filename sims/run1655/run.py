import json
from lib import *
from scipy.linalg import null_space
R={}
eps=1e-6
V0=Vnu([0,0,0],0)
P1=null_space(V0-np.eye(8)); Pm=null_space(V0+np.eye(8))
def eff(Vf,P,par):
    # first-order effective generators: G_a = -i P^dag dV/dk_a P ; M = -i P^dag dV/dpar P
    G=[]
    for a in range(3):
        kp=np.zeros(3);kp[a]=eps
        G.append(-1j*P.conj().T@((Vf(kp,0)-Vf(-kp,0))/(2*eps))@P)
    z3=np.zeros(3)
    M=-1j*P.conj().T@((Vf(z3,eps)-Vf(z3,-eps))/(2*eps))@P
    return G,M
# --- 1. nu as block phase
G,M=eff(Vnu,P1,'nu')
S=sum(g@g for g in G); ev_,vec=np.linalg.eigh(S)
nn=vec[:,ev_>0.1]; f=vec[:,ev_<0.1]
# basis spin x copy from the 4 non-null states
Gn=[nn.conj().T@g@nn for g in G]
# G_z = +1/2 eigenspace
w_,v_=np.linalg.eigh(Gn[2]); up=v_[:,w_>0]
Gm=Gn[0]-1j*Gn[1]
down=Gm@up; down/=np.linalg.norm(down,axis=0)
basis=np.hstack([up[:,[0]],down[:,[0]],up[:,[1]],down[:,[1]]])   # (up,c1),(down,c1),(up,c2),(down,c2)
sig=[np.array([[0,1],[1,0]]),np.array([[0,-1j],[1j,0]]),np.array([[1,0],[0,-1]])]
dev=0
for a in range(3):
    Ga=basis.conj().T@Gn[a]@basis
    # compare to sigma/2 x 1 up to phases of basis
    dev=max(dev,np.abs(np.abs(Ga[:2,:2])-np.abs(sig[a]/2)).max(),np.abs(Ga[:2,2:]).max())
R['G_is_sigma_over2_x_1 (dev, magnitudes)']=float(dev)
alpha=[2*g for g in Gn]
R['alpha_anticomm_max_dev_from_2delta']=float(max(np.abs(alpha[a]@alpha[b]+alpha[b]@alpha[a]-2*(a==b)*np.eye(4)).max() for a in range(3) for b in range(3)))
R['alpha_x_alpha_y_alpha_z (should be i*1)']=np.round(alpha[0]@alpha[1]@alpha[2],6).tolist().__repr__()
# search hermitian beta (4x4) anticommuting with all alpha: solve linear
def herm_basis(n):
    B=[]
    for i in range(n):
        E=np.zeros((n,n),complex);E[i,i]=1;B.append(E)
        for j in range(i+1,n):
            E=np.zeros((n,n),complex);E[i,j]=E[j,i]=1;B.append(E)
            E=np.zeros((n,n),complex);E[i,j]=-1j;E[j,i]=1j;B.append(E)
    return B
HB=herm_basis(4)
rows=[]
for a in range(3):
    cols=[ (alpha[a]@X+X@alpha[a]).reshape(-1) for X in HB]
    rows.append(np.array(cols).T)
Mx=np.vstack(rows); Mx=np.vstack([Mx.real,Mx.imag])
sv=np.linalg.svd(Mx,compute_uv=False)
R['beta_search_hermitian: smallest singular values of the anticommutation map']=np.round(sv[-3:],8).tolist()
R['beta_nullspace_dim']=int((sv<1e-9).sum())
Mn=np.round(M,8)
R['nu first-order M: eigenvalues on 5-space']=np.round(np.linalg.eigvalsh((M+M.conj().T)/2),8).tolist()
R['M restricted to 4 Weyl states, norm']=float(np.linalg.norm(nn.conj().T@M@nn))
R['M restricted to flat state']=float(abs((f.conj().T@M@f)[0,0]))
R['M cross (Weyl<->flat) norm']=float(np.linalg.norm(nn.conj().T@M@f))
# w = M f (vector in Weyl space) -> coordinates in spin x copy
wv=basis.conj().T@(nn.conj().T@M@f[:,0])   # components (up c1, dn c1, up c2, dn c2)
wv=wv/np.linalg.norm(wv)
Wm=wv.reshape(2,2)    # [copy, spin]
rho_spin=Wm.T@Wm.conj()
R['w spin reduced density (1/2 => spin singlet type, <sigma>=0)']=np.round(rho_spin,6).tolist().__repr__()
R['w <sigma>']=[float(np.real(np.trace(rho_spin@s_))) for s_ in sig]
R['w copy reduced density']=np.round(Wm@Wm.conj().T,6).tolist().__repr__()
# 5x5 effective H = k.G + nu M versus exact
Gm5=G
rng=np.random.default_rng(3); out=[]
for _ in range(4):
    n=rng.normal(size=3); n/=np.linalg.norm(n); kk=0.004; nu=0.003
    H=kk*sum(n[a]*G[a] for a in range(3))+nu*M
    e_eff=np.sort(np.linalg.eigvalsh((H+H.conj().T)/2))
    e_ex=np.sort(np.angle(np.linalg.eigvals(Vnu(kk*n,nu)))); e_ex=np.sort(np.r_[e_ex[np.abs(e_ex)<0.3]])
    out.append([np.round(e_eff,6).tolist(),np.round(e_ex,6).tolist(),float(np.hypot(nu,kk/2))])
R['5x5 effective vs exact (k=0.004,nu=0.003): eff, exact, sqrt(nu^2+k^2/4)']=out
# H5^2 structure: bands
# --- -1 sector with nu
G3,M3=eff(Vnu,Pm,'nu')
R['-1 sector: |M_nu| (nu first-order)']=float(np.linalg.norm(M3))
R['-1 sector: sum G^2 eig']=np.round(np.linalg.eigvalsh(sum(g@g for g in G3)),6).tolist()
# --- exact spectra vs nu: which bands gain a gap? k=0 exact
res={}
for nu in [0.05,0.1,0.3,0.6]:
    res[nu]=np.round(ev(Vnu([0,0,0],nu)),6).tolist()
R['k=0 eigenphases vs nu']=res
# universality: at k=eps*n, nu: band offsets. E^2-(k/2)^2 per band vs nu^2
n=np.array([1,2,3.])/np.sqrt(14); table=[]
for nu in [0.02,0.05,0.1]:
    for kk in [0.01,0.03]:
        e=np.sort(np.angle(np.linalg.eigvals(Vnu(kk*n,nu))))
        e=e[np.abs(e)<0.3]
        table.append(dict(nu=nu,k=kk,bands=np.round(e,6).tolist(),mass_shell_scalar=float(np.sqrt(nu**2+kk**2/4)),massless=kk/2,
            exact_net_law=float(np.arccos(np.prod(np.cos(kk*n/2))*np.cos(nu)))))
R['bands near 0, nu on']=table
# net check of cos w = 1/4 sum cos p
mx=0
for _ in range(200):
    k=rng.uniform(-3,3,3); nu=rng.uniform(-1,1)
    pf=[sum(k[a]*t[a] for a in range(3))/2-nu for t in fl]
    w=np.arccos(np.clip(np.mean(np.cos(pf)),-1,1)); e=np.angle(np.linalg.eigvals(Nnu(k,nu)))
    mx=max(mx,np.min(np.abs(np.exp(1j*e)-np.exp(1j*w))))
R['net: cos w=(1/4) sum cos p_i verified, max dev over 200']=float(mx)
# --- 2. body turn: S8 -> S_theta = e^{-i th} P_u - e^{i th}(1-P_u) (time = the net's u mode; th=0 is V*)
Vf=lambda k,t: Vth(k,t)
G2,M2=eff(Vf,P1,'theta'); G2m,M2m=eff(Vf,Pm,'theta')
Mh=(M2+M2.conj().T)/2
R['S_theta +1: M eigenvalues']=np.round(np.linalg.eigvalsh(Mh),6).tolist()
R['S_theta +1: M on 4 Weyl (eigs)']=np.round(np.linalg.eigvalsh(nn.conj().T@Mh@nn),6).tolist()
R['S_theta +1: M on flat state']=float(np.real((f.conj().T@Mh@f)[0,0]))
R['S_theta +1: Weyl<->flat coupling norm']=float(np.linalg.norm(nn.conj().T@Mh@f))
R['S_theta +1: comm with G, anti with G']=[float(max(np.linalg.norm(g@Mh-Mh@g) for g in G2)),float(max(np.linalg.norm(g@Mh+Mh@g) for g in G2))]
R['S_theta -1: M eigenvalues']=np.round(np.linalg.eigvalsh((M2m+M2m.conj().T)/2),6).tolist()
R['S_theta -1: comm with G']=float(max(np.linalg.norm(g@M2m-M2m@g) for g in G2m))
out=[]
for _ in range(3):
    n=rng.normal(size=3); n/=np.linalg.norm(n); kk=0.004; th=0.003
    H=kk*sum(n[a]*G2[a] for a in range(3))+th*Mh
    e_eff=np.sort(np.linalg.eigvalsh(H))
    e_ex=np.sort(np.angle(np.linalg.eigvals(Vth(kk*n,th)))); e_ex=e_ex[np.abs(e_ex)<0.3]
    out.append([np.round(e_eff,6).tolist(),np.round(e_ex,6).tolist()])
R['S_theta 5x5 eff vs exact (k=.004, th=.003)']=out
# net with S_theta: CRY-555 law, and V* bands
mx=0
for _ in range(50):
    k=rng.uniform(-2,2,3); t=rng.uniform(-1,1)
    E=np.angle(np.linalg.eigvals(Nth(k,t))); w=np.arccos(np.cos(t)*np.cos(omnet(k)))
    mx=max(mx,np.min(np.abs(np.exp(1j*E)-np.exp(1j*w))),np.min(np.abs(np.exp(1j*E)-np.exp(-1j*w))))
R['net with S_theta: cos E = cos th cos E0 verified (max dev)']=float(mx)
T=[]
for t in [0.1,0.3]:
    for kk in [0.02,0.1]:
        k=kk*np.array([1,2,3.])/np.sqrt(14)
        T.append(dict(theta=t,k=kk,bands=np.round(ev(Vth(k,t)),6).tolist(),theta_plus_minus_E0=[round(t+kk/2,6),round(t-kk/2,6)]))
R['V* with S_theta bands']=T
# finite k: do Weyl bands equal theta +- E0?
k=np.array([0.3,0.2,0.1]);t=0.3
R['V* S_theta k=(.3,.2,.1) th=.3 bands']=np.round(ev(Vth(k,t)),6).tolist()
R['  omega, theta_weyl']=[float(omnet(k)),float(np.arccos(np.sqrt((1+np.prod(np.cos(k)))/2)))]
json.dump(R,open('<local-path>','w'),indent=1,default=str)
for k,v in R.items(): print(k,':',v)
