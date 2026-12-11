from lib96 import *
import json
def Cband(U,k,target):
    w,V=np.linalg.eig(U(k)); ph=np.angle(w); i=np.argmin(abs(np.exp(1j*ph)-np.exp(1j*target)))
    v=V[:,i]/np.linalg.norm(V[:,i]); Pf,Pb=blockPsi(v); nf=np.trace(Pf.conj().T@Pf).real/2; nb=np.trace(Pb.conj().T@Pb).real/2
    return 2*abs(np.linalg.det(Pf))/(2*nf), 2*abs(np.linalg.det(Pb))/(2*nb), nf
R={}
for d in ([1,2,3],[1,1,1],[1,1,0],[0,0,1],[1,.3,0]):
    d=np.array(d,float); d/=np.linalg.norm(d)
    rows=[]
    for K in (0.05,0.1,0.2,0.4,0.8):
        k=K*d; c=Cband(Vst,k,omnet(k))
        s=np.sin(k/2); rows.append((K,c[0],c[1],c[0]/K**2,c[0]/K**3, 2*abs(np.prod(s))))
    R[str(d)]=rows
    print(d); [print('  K %.2f Cf %.3e Cb %.3e Cf/K^2 %.4f Cf/K^3 %.4f  2|sss| %.3e'%r) for r in rows]
json.dump(R,open('res2b.json','w'),indent=1)
