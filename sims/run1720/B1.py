# Test B: lowest-order emission of two quanta from a point source (a GUIDE model; labelled in the notes)
import sys; sys.path.insert(0,'<local-path>')
from lib90 import *
import json
P_,err=sector_basis(); print('sector_basis err',err)
phi=[P_[:,i] for i in range(3)]        # Cartesian triplet label vectors (8,)
J,info=sector_J(Vst); Jv=np.array(J)
def circ(n):
    n=np.array(n,float); n/=np.linalg.norm(n)
    t=np.array([0.3,0.5,0.7]); e1=np.cross(n,t); e1/=np.linalg.norm(e1); e2=np.cross(n,e1)
    return n,(e1+1j*e2)/np.sqrt(2),(e1-1j*e2)/np.sqrt(2)
def lab(v): return sum(v[i]*phi[i] for i in range(3))
def two(a,b): return np.kron(lab(a),lab(b))
res={}
# which circular polarisation has qm at small k?
n,ep,em=circ([0,0,1])
b=bands(0.1*n)
for nm in ('qm','qp'):
    v=b[nm][0]
    res['overlap_%s_eps+,eps-'%nm]=[float(abs(np.vdot(lab(ep),v))),float(abs(np.vdot(lab(em),v)))]
print(res)
# B1: collinear amplitude vs sharing, sources of J=2 M=+-2, M=0 and trace, and the label contact delta_ab
def sources(n):
    n,ep,em=circ(n)
    S={}
    S['M+2']=two(ep,ep); S['M-2']=two(em,em)
    S['trace']=sum(two(np.eye(3)[i],np.eye(3)[i]) for i in range(3))/np.sqrt(3)
    S['M0']=(3*two(n,n)-sum(two(np.eye(3)[i],np.eye(3)[i]) for i in range(3)))/np.sqrt(6)
    S['contact_delta']=np.eye(8).reshape(64)/np.sqrt(8)
    S['sym_triplet_pm']=(two(ep,em)+two(em,ep))/np.sqrt(2)
    return S
tab={}
for nm,d in (('z',[0,0,1]),('111',[1,1,1]),('110',[1,1,0])):
    n=np.array(d,float); n/=np.linalg.norm(n); S=sources(d)
    for K in (0.2,0.8):
        for src,T in S.items():
            row=[]
            for z in (0.5,0.4,0.25,0.1,0.02):
                b1=bands(z*K*n); b2=bands((1-z)*K*n)
                a=[abs(np.vdot(np.kron(b1[x][0],b2[y][0]),T))**2 for x,y in (('qm','qm'),('qp','qp'),('qm','qp'))]
                row.append(a)
            tab['%s_K%.1f_%s'%(nm,K,src)]=row
json.dump(tab,open('sims/run1720/B1.json','w'))
for k,v in tab.items():
    if 'M0' in k or 'M+2' in k or 'trace' in k or 'delta' in k:
        print(k,'  |A|^2 (qmqm,qpqp,qmqp) at z=.5,.4,.25,.1,.02:',[[round(x,4) for x in r] for r in v][:5])
