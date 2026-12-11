import numpy as np, json, itertools
res={}
eps=np.array([(1,1,1),(1,-1,-1),(-1,1,-1),(-1,-1,1)],float); s=eps/2
idx=[(0,0),(1,1),(2,2),(1,2),(2,0),(0,1)]
def hfull(hv,gauge,kappa):
    """10 comps h_mu_nu (t=0) from six spatial hv in gauge A (null links) or B (h_t.=0)"""
    H=np.zeros((4,4))
    for c,(a,b) in enumerate(idx): H[1+a,1+b]=hv[c]; H[1+b,1+a]=hv[c]
    if gauge=='A':
        tr=hv[0]+hv[1]+hv[2]; H[0,0]=-tr/4
        for a,val in enumerate([hv[3],hv[4],hv[5]]): H[0,1+a]=H[1+a,0]=-val/2
    return H
def ricci_symbol(H,om,k,kappa):
    eta=np.diag([-kappa,1,1,1.]); ei=np.linalg.inv(eta)
    kk=np.array([om,*k])           # covariant k_mu
    h=np.einsum('mn,mn->',ei,H)
    Hup=ei@H                       # h^rho_nu = ei^{rho mu} h_{mu nu}
    k2=kk@ei@kk
    R=0.5*(np.einsum('r,m,rn->mn',kk,kk,ei@H)*0  )
    # R_mn = 1/2( k_r k_m h^r_n + k_r k_n h^r_m - k^2 h_mn - k_m k_n h )
    kh=kk@ei@H   # k_r h^r_n  (row)
    R=0.5*(np.outer(kk,kh)+np.outer(kh,kk)-k2*H-np.outer(kk,kk)*h)
    return R
def sixmap(om,k,gauge,kappa):
    cols=[]
    for c in range(6):
        e=np.zeros(6); e[c]=1; R=ricci_symbol(hfull(e,gauge,kappa),om,k,kappa)
        cols.append(R.reshape(16))
    return np.array(cols).T
def kerdim(M,tol=1e-9):
    sv=np.linalg.svd(M,compute_uv=False); return int(np.sum(sv<tol*max(1,sv[0]))),sv
k=np.array([0.3,0.5,0.81])
for kappa in (0.75,0.25):
    for gauge in ('A','B'):
        on=np.sqrt(kappa*np.dot(k,k))
        d_on,_=kerdim(sixmap(on,k,gauge,kappa)); d_off,_=kerdim(sixmap(0.37*on,k,gauge,kappa)); d_off2,_=kerdim(sixmap(1.9*on,k,gauge,kappa))
        d_static,_=kerdim(sixmap(0.0,k,gauge,kappa))
        res['kernel_%s_kappa%g'%(gauge,kappa)]={'on_cone':d_on,'off_cone':d_off,'off_cone_2':d_off2,'omega=0':d_static}
        print(gauge,kappa,res['kernel_%s_kappa%g'%(gauge,kappa)])
# on-cone solutions in gauge A: are they TT + gauge? take kernel vector, report physical (gauge invariant) content: Riemann ~ TT part
# gauge A on cone: kernel vectors and their gauge-invariant part: compare with TT projection of spatial h
kappa=0.75; om=np.sqrt(kappa*np.dot(k,k)); M=sixmap(om,k,'A',kappa)
u,sv,vt=np.linalg.svd(M); ker=vt[-2:].T
print('A on cone kernel (hxx,hyy,hzz,hyz,hzx,hxy):',np.round(ker.T,4))
# decompose kernel vector into TT (+) gauge (k_a xi_b + k_b xi_a) parts: spatial h = TT + longitudinal
kh=k/np.linalg.norm(k); P=np.eye(3)-np.outer(kh,kh)
def tens(vv):
    H=np.zeros((3,3))
    for c,(a,b) in enumerate(idx): H[a,b]=vv[c]; H[b,a]=vv[c]
    return H
for j in range(2):
    H=tens(ker[:,j]); TT=P@H@P-0.5*P*np.trace(P@H); rest=H-TT
    print('kernel',j,'TT norm',np.linalg.norm(TT),'non-TT norm',np.linalg.norm(rest))
    res['A_cone_kernel_%d'%j]={'TT_norm':float(np.linalg.norm(TT)),'nonTT_norm':float(np.linalg.norm(rest))}
# helicity 0/1 content of the pair counts for the pure-gauge mode in gauge A: the 'gauge part' is nonzero => pair counts see more than TT
# Interferometer: arms along x, y; plus wave along z, h_xx=-h_yy=h: ruler on each link by pair counts; light travel time with N=1
import sympy as sp
h=sp.Symbol('h'); L=sp.Symbol('L',positive=True)
gxx=1+h; gyy=1-h
Tx=2*L*sp.sqrt(gxx); Ty=2*L*sp.sqrt(gyy)
dTx=sp.series(Tx/(2*L)-1,h,0,2).removeO(); dTy=sp.series(Ty/(2*L)-1,h,0,2).removeO()
print('dL/L x,y:',dTx,dTy,'differential',sp.simplify(dTx-dTy))
res['interferometer']={'dL_over_L_x':str(dTx),'dL_over_L_y':str(dTy),'differential':str(sp.simplify(dTx-dTy)),'pair_sums_gaugeB':'P12+P34 shifts by +h (x), -h (y), 0 (z): per-pair counts +h/2 (x pairs), -h/2 (y pairs)'}
json.dump(res,open('<local-path>','w'),indent=1)
