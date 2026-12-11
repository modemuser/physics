# C2: A1/E/T2 and helicity of the bilinears of light amplitudes, by helicity pairing (same helicity: sum frequency; opposite or conjugate: difference frequency)
import os,json
from lib25 import *
HERE=os.path.dirname(os.path.abspath(__file__))
def dec(hs,n):
    tot=np.linalg.norm(hs)**2
    tr=np.trace(hs)/np.sqrt(3)
    eE=[(hs[0,0]-hs[1,1])/np.sqrt(2),(2*hs[2,2]-hs[0,0]-hs[1,1])/np.sqrt(6)]
    eT=[np.sqrt(2)*hs[1,2],np.sqrt(2)*hs[2,0],np.sqrt(2)*hs[0,1]]
    S2=np.kron(sn(n),np.eye(3))+np.kron(np.eye(3),sn(n)); vec=hs.reshape(9)
    w,V=np.linalg.eigh(S2); wm={m:float(np.linalg.norm(V[:,np.abs(w-m)<1e-6].conj().T@vec)**2/tot) if (np.abs(w-m)<1e-6).any() else 0.0 for m in (-2,-1,0,1,2)}
    return dict(A1=float(abs(tr)**2/tot),E=float(sum(abs(x)**2 for x in eE)/tot),T2=float(sum(abs(x)**2 for x in eT)/tot),hel=wm)
out={}
for nm,d in (('z',[0,0,1]),('110',[1,1,0]),('111',[1,1,1]),('123',[1,2,3])):
    n=np.array(d,float); n/=np.linalg.norm(n); K=0.4; k=0.5*K*n
    em,pm,_=pol(k,'qm'); ep,pp,_=pol(k,'qp')
    hel_m=(em.conj()@sn(n)@em).real; hel_p=(ep.conj()@sn(n)@ep).real
    cases={'qm x qm (same helicity, w = th1+th2)':np.outer(em,em),
           'qp x qp (other sign)':np.outer(ep,ep),
           'qm x qp (opposite helicity, w = th1-th2)':np.outer(em,ep),
           'qm x conj(qm) (stress e_a e_b^*, w = th1-th2)':np.outer(em,em.conj())}
    out[nm]=dict(hel_qm=float(hel_m),hel_qp=float(hel_p))
    for cn,h in cases.items():
        hs=(h+h.T)/2; a=np.linalg.norm(h-h.T)/np.linalg.norm(h)/np.sqrt(2)
        r=dec(hs,n); r['antisym_part']=float(a); out[nm][cn]=r
        print(nm,cn,'| A1 %.4f E %.4f T2 %.4f | hel(-2..2) %s | antisym %.3f'%(r['A1'],r['E'],r['T2'],[round(r['hel'][m],4) for m in (-2,-1,0,1,2)],a))
    print(nm,'single-quantum helicity qm %.4f qp %.4f'%(hel_m,hel_p))
# generic: where E and T2 live among helicity states (the five traceless components): per-direction weights of E-unit vectors and T2-unit vectors on |m|
print('five traceless components: helicity weights of the whole E (2-dim) and T2 (3-dim) subspaces (sum over basis / dim):')
for nm,d in (('z',[0,0,1]),('110',[1,1,0]),('111',[1,1,1])):
    n=np.array(d,float); n/=np.linalg.norm(n)
    S2=np.kron(sn(n),np.eye(3))+np.kron(np.eye(3),sn(n)); w,V=np.linalg.eigh(S2)
    def tvec(h): return h.reshape(9)
    Eb=[np.diag([1,-1,0])/np.sqrt(2),np.diag([-1,-1,2])/np.sqrt(6)]
    Tb=[]
    for (a,b) in ((1,2),(2,0),(0,1)):
        m=np.zeros((3,3)); m[a,b]=m[b,a]=1/np.sqrt(2); Tb.append(m)
    for lab,B in (('E',Eb),('T2',Tb)):
        wt={m:sum(np.linalg.norm(V[:,np.abs(w-m)<1e-6].conj().T@tvec(b))**2 for b in B)/len(B)*len(B) for m in (-2,-1,0,1,2)}
        print('  ',nm,lab,'summed weights |m|=0,1,2:',round(wt[0],4),round(wt[1]+wt[-1],4),round(wt[2]+wt[-2],4))
json.dump(out,open(HERE+'/C2.json','w'),indent=1)
