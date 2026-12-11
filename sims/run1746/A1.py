# run 1746 A(i): P = psi psi of ONE light plane wave; frequency vs omega_s, helicity, trace. Light = triplet band qm of V* (run 1725 lib).
import sys; sys.path.insert(0,'<local-path>')
from lib25 import *
import json,os
HERE=os.path.dirname(os.path.abspath(__file__))
# weights of the tensor h=e e (sym) in A1, helicity m about n (m via J_n on Sym^2 of C^3)
def Jn_sym(n):
    S=sn(n); I=np.eye(3)
    return np.kron(S,I)+np.kron(I,S)   # acting on e_a e_b as 9-vector
def helicity_weights(h,n):
    H=Jn_sym(n); w,V=np.linalg.eigh(H); v=h.reshape(9)
    out={}
    for m in (-2,-1,0,1,2):
        sel=np.abs(w-m)<1e-6; out[m]=float(np.sum(np.abs(V[:,sel].conj().T@v)**2)/np.sum(np.abs(v)**2))
    return out
res=[]
dirs={'z':[0,0,1],'110':[1,1,0],'111':[1,1,1],'123':[1,2,3],'x(100)':[1,0,0]}
print('dir  K   |om_P-om_s(K)|  w(m=2)  w(m=0)  |e.e|/|e|^2  A1share(tr^2/3 / |h|^2)  TT-transv')
for nm,d in dirs.items():
    n=np.array(d,float); n/=np.linalg.norm(n)
    for k in (0.05,0.1,0.2,0.4):
        kv=k*n; e,p,v=pol(kv,'qm')
        omP=2*th(kv); omS=oms(2*kv)
        h=np.outer(e,e)   # P_ab = psi_a psi_b, same wave, both factors
        hn=np.linalg.norm(h)
        tr=np.trace(h); A1=abs(tr)**2/3/hn**2
        hw=helicity_weights(h,n)
        trans=np.linalg.norm(h@n)/hn
        r=dict(dir=nm,k=k,K=2*k,omP_minus_oms=float(omP-omS),w2=hw[2],w0=hw[0],ee=float(abs(e@e)/(e.conj()@e).real),A1=float(A1),transv=float(trans),norme2=float((e.conj()@e).real))
        res.append(r)
        print('%-7s k=%.2f dK=%.1e w2=%.5f w0=%.1e e.e/|e|^2=%.1e A1=%.1e transv=%.1e |e|^2=%.5f'%(nm,k,omP-omS,hw[2],hw[0],r['ee'],A1,trans,r['norme2']))
json.dump(res,open(os.path.join(HERE,'A1.json'),'w'),indent=0)
