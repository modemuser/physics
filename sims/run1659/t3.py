from lib1659 import *
print('sgn L',sgnL,'sgn R',sgnR)
# check commutation & Casimir of J on its sector
for nm,J,Q in (('L',JL,QL),('R',JR,QR)):
    Jr=[Q.conj().T@j@Q for j in J]; print(nm,'J^2',np.round(np.linalg.eigvalsh(sum(j@j for j in Jr)),4),'comm',abs(Jr[0]@Jr[1]-Jr[1]@Jr[0]-1j*Jr[2]).max(), 'axayaz',np.round(np.diag(2*Jr[0]@2*Jr[1]@2*Jr[2]) if False else np.diag((2*Jr[0])@(2*Jr[1])@(2*Jr[2])),3))
def table(n1,n2,k,nhat,verbose=True):
    nhat=np.asarray(nhat,float); nhat/=np.linalg.norm(nhat)
    p=k*nhat
    s1=spin12_states(n1,p); s2=spin12_states(n2,p)
    V1,J1,Q1=chi(n1,p); V2,J2,Q2=chi(n2,p)
    h1=sum(nhat[a]*J1[a] for a in range(3)); h2=sum(nhat[a]*J2[a] for a in range(3))
    I8=np.eye(8)
    Jt=[np.kron(J1[a],I8)+np.kron(I8,J2[a]) for a in range(3)]
    J2t=sum(j@j for j in Jt); ht=sum(nhat[a]*Jt[a] for a in range(3))
    rows=[]
    for l1,(ph1,v1,w1,d1) in s1.items():
        for l2,(ph2,v2,w2,d2) in s2.items():
            psi=np.kron(v1,v2)
            E=-(ph1+ph2); hv=(psi.conj()@ht@psi).real; c2=(psi.conj()@J2t@psi).real
            rows.append((l1,l2,E,hv,c2,w1*w2))
    return rows
for k,nh in ((0.05,(0,0,1)),(0.05,(1,2,2)),(0.5,(1,2,2))):
    print('== |k|=%g n=%s (each factor at k, total K=2k)'%(k,nh))
    for n1,n2 in (('L','R'),('L','L'),('R','R'),('L','Rb'),('R','Lb'),('L','Lb'),('R','Rb')):
        rows=table(n1,n2,k,nh)
        pp=[r for r in rows if r[0][1]=='-' and r[1][1]=='-']  # both positive energy (phase -)
        print(n1,'x',n2,': both positive-energy (phase<0) states:  (labels, E_total, <h_tot>, <J^2>, sector weight)')
        for r in pp: print('   ',r[0],r[1],'E=%.5f h=%+.4f J2=%.4f w=%.4f'%r[2:])
        # others: list distinct h values and E ranges
        other=[r for r in rows if not (r[0][1]=='-' and r[1][1]=='-')]
        hs=sorted(set(round(r[3],2) for r in other)); 
        print('    mixed-sign/neg states: h values',hs,' E values', sorted(set(round(r[2],4) for r in other))[:6])
