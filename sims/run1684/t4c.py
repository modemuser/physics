import os; os.chdir('<local-path>')
os.environ.setdefault('OMP_NUM_THREADS','2')
import sys; sys.path.insert(0,'<local-path>')
from lib84 import *
import json
out={}
def modes_q(q,m):
    Tq,Zq=sl.schur(U0k(q,m),output='complex'); e=-np.angle(np.diag(Tq))
    return Zq[:,e>0],Zq[:,e<0],e
Lp=np.diag([1]*8+[0]*8).astype(float); Rp=np.eye(16)-Lp
for m in (0.0,0.25):
    for q in (0.0,1.1781,2.3562):
        Pp,Pm,e=modes_q(q,m)
        M=Pm.conj().T@X16@Pp                 # 8x8 vertex matrix h^dag X p (all positive, all negative modes at q)
        sv=np.linalg.svd(M,compute_uv=False)
        # restrict to the omega-family shell: pairs with eps_p - eps_h = 2 omega
        ep=np.array(sorted(e[e>0])); 
        # classes: weights of |M_ab|^2 by (L-weight of p, R-weight of h) etc
        lw_p=np.real(np.einsum('ia,ij,ja->a',Pp.conj(),Lp,Pp)); lw_h=np.real(np.einsum('ia,ij,ja->a',Pm.conj(),Lp,Pm))
        W2=abs(M.T)**2   # [a(p), b(h)]
        cls={'L_antiR':float((W2*np.outer(lw_p,1-lw_h)).sum()),'R_antiL':float((W2*np.outer(1-lw_p,lw_h)).sum()),'L_antiL':float((W2*np.outer(lw_p,lw_h)).sum()),'R_antiR':float((W2*np.outer(1-lw_p,1-lw_h)).sum())}
        tot=sum(cls.values())
        out[f'm{m}_q{q}']=dict(singular_values=[float(round(s,4)) for s in sv],vertex_total=float(tot),classes={k:round(v/tot,4) if tot>1e-12 else 0 for k,v in cls.items()},
                              density_vertex_total=float((abs(Pm.conj().T@Pp)**2).sum()))
        print(m,q,out[f'm{m}_q{q}'])
# 2x2 block of the TDA kernel in the pair {A=(p:L-like at +q, h:R-like at +q), B=(p:R-like at -q, h:L-like at -q)}, N=16
sys.argv=['x']
from t4b import *
m=0.25;N=16;g=0.3
U,Zt,eps=setup(N,m)
Vp=Zt[:,eps>0]; Vm=Zt[:,eps<0]; Pp=Vp@Vp.conj().T; Pm=Vm@Vm.conj().T
K=make_K(N,[X16],Pp,Pm)
x=np.arange(N)
def pair_state(q,sel_p,sel_h):
    P_,M_,e=modes_q(q,m)
    def best(V,sel):
        Pr=np.zeros((16,16)); Pr[sel,sel]=1; M=V.conj().T@Pr@V; w,v=np.linalg.eigh(M); return V@v[:,-1]
    p=best(P_,sel_p); h=best(M_,sel_h)
    orb=lambda v:(v[:,None]*np.exp(1j*q*x)[None,:]).reshape(16*N)/np.sqrt(N)
    return Pp@np.outer(orb(p),orb(h).conj())@Pm
q0=2*np.pi*3/N
A=pair_state(q0,np.arange(8),np.arange(8,16)); B=pair_state(-q0,np.arange(8,16),np.arange(8))
A/=np.linalg.norm(A); B/=np.linalg.norm(B)
Bs=[A,B]; KM=np.array([[np.vdot(Bi.reshape(-1),K(Bj).reshape(-1)) for Bj in Bs] for Bi in Bs])
w,v=np.linalg.eigh((KM+KM.conj().T)/2)
print('2x2 block of K on {A=(L,antiR) at +q, B=(R,antiL) at -q}\n',np.round(KM,5),'\neigenvalues',w,'eigvec weights',abs(v)**2)
out['two_state_block']=dict(KM_abs=np.abs(KM).tolist(),eigvals=w.tolist(),eigvec_weights=(abs(v)**2).tolist(),overlap_AB=float(abs(np.vdot(A.reshape(-1),B.reshape(-1)))))
# leakage of K A outside {A,B}
KA=K(A); res=KA-Bs[0]*np.vdot(A.reshape(-1),KA.reshape(-1))-Bs[1]*np.vdot(B.reshape(-1),KA.reshape(-1))
out['K_A_norm']=float(np.linalg.norm(KA)); out['K_A_outside_AB']=float(np.linalg.norm(res))
print('||K A||',out['K_A_norm'],'outside {A,B}',out['K_A_outside_AB'])
json.dump(out,open('results_t4c.json','w'),indent=1)
