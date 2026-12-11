from lib96 import *
import json
R={}
def analyse(U,ks,labels=None):
    out=[]
    for k in ks:
        Uk=U(k); w,V=np.linalg.eig(Uk)
        ph=np.angle(w); order=np.argsort(ph)
        rows=[]
        for i in order:
            v=V[:,i]/np.linalg.norm(V[:,i])
            Pf,Pb=blockPsi(v)
            nf=np.trace(Pf.conj().T@Pf).real/2; nb=np.trace(Pb.conj().T@Pb).real/2
            Cf=2*abs(np.linalg.det(Pf))/(2*nf) if nf>1e-14 else float('nan')
            Cb=2*abs(np.linalg.det(Pb))/(2*nb) if nb>1e-14 else float('nan')
            # total left/right chi: sum over the two blocks
            HL=Pf@Pf.conj().T+Pb@Pb.conj().T; HR=Pf.conj().T@Pf+Pb.conj().T@Pb
            nL,vL=nv(HL); nR,vR=nv(HR)
            Ctot=np.sqrt(max(np.linalg.det(HL).real,0))/nL
            _,vLf=nv(Pf@Pf.conj().T); _,vLb=nv(Pb@Pb.conj().T)
            rows.append(dict(phase=float(ph[i]),nf=float(nf),nb=float(nb),Cf=float(Cf),Cb=float(Cb),Ctot_left=float(Ctot),vL_tot=np.round(vL/nL,4).tolist(),vR_tot=np.round(vR/nR,4).tolist(),detPsi_f=complex(np.linalg.det(Pf)),detPsi_b=complex(np.linalg.det(Pb))))
        out.append(dict(k=list(map(float,k)),th=float(theta(k)),oms=float(omnet(k)),bands=rows))
    return out
ks=[np.array([.3,-.7,1.1]),np.array([.02,-.03,.05]),np.array([.5,.5,.5]),np.array([1.3,-.4,.2])]
res=analyse(Vst,ks)
for r in res:
    print('k',r['k'],'theta %.4f omega_s %.4f'%(r['th'],r['oms']))
    for b in r['bands']:
        print('  ph %+.4f  nf %.3f nb %.3f  Cf %.3f Cb %.3f Ctot %.3f  |vL_tot| %.3f |vR_tot| %.3f  |detf| %.3g |detb| %.3g'%(b['phase'],b['nf'],b['nb'],b['Cf'],b['Cb'],b['Ctot_left'],np.linalg.norm(b['vL_tot']),np.linalg.norm(b['vR_tot']),abs(b['detPsi_f']),abs(b['detPsi_b'])))
R['V* bands']=res
json.dump(R,open('res2.json','w'),indent=1,default=str)
