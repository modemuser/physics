"""P5 exploration: first-order anisotropic distortion of the scattering weights, S8' = 2|u'><u'| - 1, u'_j ~ 1 + eps a.s_j / 2 (s_j the link vectors).
Is the first-order shift of the moving bands of V* (and the net's tick) equal to lambda a.grad_k phi (a canonical term, no force)?"""
import sys, json, numpy as np
sys.path.insert(0,'<local-path>')
import importlib.util
spec=importlib.util.spec_from_file_location('lib53','<local-path>'); m_=importlib.util.module_from_spec(spec); spec.loader.exec_module(m_)
L,R,order,S8,Rev=m_.L,m_.R,m_.order,m_.S8,m_.Rev
from scipy.linalg import expm
t=np.array(order,float)/2
def F(a,k,G): return np.cos(k/2)*np.eye(4)-np.sin(k/2)*G[a]
def blk(A,B): return np.block([[A,np.zeros((4,4))],[np.zeros((4,4)),B]])
def Vst(k,S):
    A=F(2,k[2],L)@F(1,k[1],L)@F(0,k[0],L); B=F(0,k[0],L)@F(1,k[1],L)@F(2,k[2],L)
    return Rev@blk(A,B)@S
def Snew(eps,a):
    u=1+eps*(t@a); u=u/np.linalg.norm(u); return 2*np.outer(u,u)-np.eye(8)
def theta(k): return 0.5*np.arccos(np.prod(np.cos(k)))
def omega(k): return np.arccos(np.prod(np.cos(np.asarray(k)/2)))
def phases(U): return np.angle(np.linalg.eigvals(U))
def match(ph,targets):
    out=[]
    for tg in targets:
        d=np.abs(np.exp(1j*ph)-np.exp(1j*tg)); out.append(int(np.argmin(d)))
    return out
rng=np.random.default_rng(3); res={}
eps=1e-5
for kscale in (0.05,0.3,1.0):
    rows=[]
    for trial in range(40):
        k=rng.normal(size=3); k=k/np.linalg.norm(k)*kscale
        a=rng.normal(size=3); a/=np.linalg.norm(a)
        th=theta(k); om=omega(k)
        tg={'theta+':th,'theta-':-th,'pi-theta':np.pi-th,'-(pi-theta)':-(np.pi-th),'omega+':om,'omega-':-om}
        Up=Vst(k,Snew(eps,a)); Um_=Vst(k,Snew(-eps,a)); U0=Vst(k,S8)
        p0=phases(U0); pp=phases(Up); pm=phases(Um_)
        for nm,tv in tg.items():
            i0=match(p0,[tv])[0]; ip=match(pp,[p0[i0]])[0]; im=match(pm,[p0[i0]])[0]
            d=np.angle(np.exp(1j*(pp[ip]-pm[im])))/(2*eps)
            # velocity of that band by finite differences of the exact tick
            hk=1e-5; v=np.zeros(3)
            for ax in range(3):
                e=np.zeros(3); e[ax]=hk
                pa=phases(Vst(k+e,S8)); pb=phases(Vst(k-e,S8))
                ja=match(pa,[p0[i0]])[0]; jb=match(pb,[p0[i0]])[0]
                v[ax]=np.angle(np.exp(1j*(pa[ja]-pb[jb])))/(2*hk)
            rows.append((nm,d,a@v,np.linalg.norm(v)))
    # fit per band: d = lam * (a.v) + mu : report residual of the best proportional fit and the size of d relative to |v|
    out={}
    for nm in ['theta+','theta-','pi-theta','-(pi-theta)','omega+','omega-']:
        dd=np.array([r[1] for r in rows if r[0]==nm]); av=np.array([r[2] for r in rows if r[0]==nm]); vv=np.array([r[3] for r in rows if r[0]==nm])
        lam=(dd@av)/(av@av); resid=np.sqrt(np.mean((dd-lam*av)**2))/np.sqrt(np.mean(dd**2))
        out[nm]=dict(lam=float(lam),rel_resid=float(resid),rms_shift=float(np.sqrt(np.mean(dd**2))),rms_v=float(vv.mean()))
    res[str(kscale)]=out
    print('|k| =',kscale)
    for nm,o in out.items(): print('  ',nm,o)
json.dump(res,open('<local-path>','w'),indent=1)
