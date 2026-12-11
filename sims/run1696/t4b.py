from lib96 import *
import json
R={}
for k in ([.3,-.7,1.1],[.5,.5,.5],[1.3,-.4,.2]):
    k=np.array(k,float); w,V=np.linalg.eig(Vst(k)); ph=np.angle(w); order=np.argsort(ph); rows=[]
    print('k',k)
    for i in order:
        v=V[:,i]/np.linalg.norm(V[:,i]); Pf,Pb=blockPsi(v)
        nf,vf=nv(chiL(Pf)); nb,vb=nv(chiL(Pb)); mf,uf=nv(chiR(Pf)); mb,ub=nv(chiR(Pb))
        un=lambda x: x/np.linalg.norm(x) if np.linalg.norm(x)>1e-9 else np.zeros(3)
        # overlap of the two blocks as matrices
        ov=abs(np.trace(Pf.conj().T@Pb))/np.sqrt(np.trace(Pf.conj().T@Pf).real*np.trace(Pb.conj().T@Pb).real)
        rows.append((ph[i],nf/nb,float(un(vf)@un(vb)),float(un(uf)@un(ub)),ov))
        print('  ph %+.4f nf/nb %.4f  cos(vL_f,vL_b) %+.4f  cos(vR_f,vR_b) %+.4f  |<Psi_f,Psi_b>| %.4f'%rows[-1])
    R[str(k)]=rows
json.dump(R,open('res4b.json','w'),indent=1)
