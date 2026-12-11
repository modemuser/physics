"""run1639 part A: geometry, scattering, band structure, velocities, the free-streaming prediction"""
import sys,json; sys.path.insert(0,'<local-path>')
import numpy as np, itertools
from lib import *
out={}
for d in (1,2,3):
    q=2*(d+1); L=links(d); G,S=geom(d)
    # physical coordinates of the q links
    ph=L@S
    nn=np.linalg.norm(ph,axis=1)
    Sm=Smat(d); P=Pmat(d)
    sim_tight=(S.T@S) # not used
    # tight frame: sum_i s_i s_i^T over d+1 forward = identity
    fw=np.vstack([S,-S.sum(0)])
    tight=fw.T@fw
    gram=fw@fw.T
    res=dict(q=q,link_phys=ph.round(6).tolist(),norm2=float(nn[0]**2),expected_norm2=d/(d+1),
        tight_frame=tight.round(12).tolist(),gram_fw=gram.round(9).tolist(),
        S_back=2/q-1,S_other=2/q,P_back=(2/q-1)**2,P_other=(2/q)**2,
        D=Dcoef(d),rho_s=rho_s(d),kappa=2/(q*(q-2)))
    # check P row sums and persistence
    rv_=rev(d); l0=0
    Prow=P[:,0]  # prob of leaving on link j when arrived on link 0 (arrival link 0 points back; so reverse = j=0)
    vdir=-ph[0]  # direction of travel on arrival via link 0
    mean_new=(Prow[:,None]*ph).sum(0)   # direction of leaving link j = ph[j]
    res['persistence_check']=float((mean_new@vdir)/(vdir@vdir)); res['persistence_formula']=4/q-1
    # neighbours / space lattice
    res['n_neighbours']=q
    # band structure: dispersion check and flat bands
    rng=np.random.default_rng(1); Pi=np.zeros((q,q))
    for l in range(q): Pi[rv_[l],l]=1
    def U(th):
        ph_=L@th   # phase of link l : k . s_l expressed with theta
        return Pi@np.diag(np.exp(-1j*ph_))@Sm
    err=0; flat=0
    for _ in range(50):
        th=rng.uniform(-np.pi,np.pi,d); ev=np.linalg.eigvals(U(th))
        C=np.mean(np.cos(L[:d+1]@th)); w=np.arccos(C)
        tgt=np.array([np.exp(1j*w),np.exp(-1j*w)]+[1]*((q-2)//2)+[-1]*((q-2)//2))
        err=max(err,np.abs(np.poly(ev)-np.poly(tgt)).max())
    res['bloch_charpoly_err']=float(err)
    # group velocity: omega=arccos C(theta), C=(1/(d+1)) sum_{fwd i} cos(theta.n_i); |v|^2 = g^T G g , g=grad_theta omega
    fwL=L[:d+1].astype(float)
    n=int({1:20000,2:3000,3:200}[d])
    th1=(np.arange(n)+0.37)/n*2*np.pi-np.pi
    if d==1: grids=[th1]
    elif d==2: grids=np.meshgrid(th1,th1,indexing='ij')
    else: grids=np.meshgrid(th1,th1,th1,indexing='ij')
    ph_=[sum(fwL[i,a]*grids[a] for a in range(d)) for i in range(d+1)]
    C=sum(np.cos(x) for x in ph_)/(d+1)
    dC=[ -sum(np.sin(ph_[i])*fwL[i,a] for i in range(d+1))/(d+1) for a in range(d)]  # dC/dtheta_a
    sinw=np.sqrt(np.maximum(1-C**2,1e-300))
    g=[-x/sinw for x in dC]   # d omega / d theta_a
    v2=sum(g[a]*G_ab*g[b] for a,row in enumerate(np.array([[G[a,b] for b in range(d)] for a in range(d)])) for b,G_ab in enumerate(row)) if False else None
    Gm=np.eye(d)-np.ones((d,d))/(d+1)  # G for the lattice basis (s_a.s_b)
    # |v|^2 = g^T (Gram of lattice basis) g
    v2=sum(g[a]*Gm[a,b]*g[b] for a in range(d) for b in range(d))
    v=np.sqrt(v2)
    vmax=float(v.max()); 
    inv=float(np.mean(1/np.maximum(v,1e-5)))
    inv_c2=float(np.mean(1/np.maximum(v,1e-2))); res['mean_inv_v_clip1e-2']=inv_c2
    res['c_smallk_expected']=1/np.sqrt(d+1)
    res['v_max_front']=vmax
    res['link_speed']=float(np.sqrt(d/(d+1)))
    res['mean_inv_v']=inv
    res['mean_v']=float(v.mean())
    res['mobile_weight']=2/q
    # prediction: rho_s Omega r^(d-1) F = (2/q) <1/v>
    K=(2/q)*inv/(rho_s(d)*Omega[d])
    res['pred_r^(d-1)F_coh']=K   # per unit source
    # proportionality constant: r^(d-1) F_coh / (r^(d-1)|grad n|) , |grad n| r^(d-1) = 1/(D rho_s Omega)
    res['pred_ratio_coh_over_gradcount']=K*Dcoef(d)*rho_s(d)*Omega[d]
    res['D_over_c']=Dcoef(d)*np.sqrt(d+1)
    out[d]=res
    print(d,{k:res[k] for k in ('q','norm2','expected_norm2','P_back','P_other','D','rho_s','persistence_check','persistence_formula','bloch_charpoly_err','v_max_front','c_smallk_expected','mean_inv_v','pred_r^(d-1)F_coh','pred_ratio_coh_over_gradcount')})
    print('  links phys',np.round(ph,4).tolist()); print('  tight',np.round(tight,10).tolist())
json.dump(out,open('<local-path>','w'),indent=1,default=float)
