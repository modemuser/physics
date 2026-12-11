# Test A (cont.): helicity of collinear pairs of V* triplet quanta at several sharings (K=0.2)
import sys; sys.path.insert(0,'<local-path>')
from lib90 import *
import json
J,info=sector_J(Vst)
Jv=np.array(J)
res={}
for nm,d in (('z',[0,0,1]),('110',[1,1,0]),('111',[1,1,1]),('123',[1,2,3])):
    n=np.array(d,float); n/=np.linalg.norm(n); Jn=sum(n[a]*Jv[a] for a in range(3))
    row={}
    for K in (0.2,):
        for z in (0.5,0.3,0.1):
            k1=z*K*n; k2=(1-z)*K*n
            b1=bands(k1); b2=bands(k2)
            r={}
            for nm1,nm2 in (('qm','qm'),('qp','qp'),('qm','qp')):
                v1,p1,d1=b1[nm1]; v2,p2,d2=b2[nm2]
                h1=np.vdot(v1,Jn@v1).real; h2=np.vdot(v2,Jn@v2).real
                # total J^2 of the product: J_tot = J1+J2 (expectation of Jn_total and of J_tot^2)
                psi=np.kron(v1,v2)
                I=np.eye(8)
                Jt=[np.kron(Jv[a],I)+np.kron(I,Jv[a]) for a in range(3)]
                Jtn=sum(n[a]*Jt[a] for a in range(3))
                j2=sum(np.vdot(psi,Jt[a]@Jt[a]@psi).real for a in range(3))
                # sector of the vectors: weight of v1 in the 3 spin-1 label span etc not needed
                E=-(p1+p2) if False else (p1+p2)
                r[nm1+nm2]=dict(h1=round(float(h1),4),h2=round(float(h2),4),Jn_total=round(float(np.vdot(psi,Jtn@psi).real),4),J2=round(float(j2),4),phase_sum=float(np.angle(np.exp(1j*(p1+p2)))),fold=float(np.angle(np.exp(1j*(p1+p2)))/(0.5*K)))
            row['K%.1f_z%.1f'%(K,z)]=r
    res[nm]=row
json.dump(res,open('sims/run1720/A3.json','w'),indent=1)
for nm,row in res.items():
    print(nm)
    for k,r in row.items():
        print(' ',k,{a:(v['h1'],v['h2'],v['Jn_total'],v['J2'],round(v['fold'],5)) for a,v in r.items()})
