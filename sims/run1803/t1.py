from lib03 import *
import lib1659 as l
JL=l.JL; JR=l.JR
print('sgn',l.sgnL,l.sgnR, 'JL herm',[np.abs(j-j.conj().T).max() for j in JL])
Jt=[np.block([[JL[a],np.zeros((8,8))],[np.zeros((8,8)),JR[a]]]) for a in range(3)]
Jt2=[np.block([[JL[a],np.zeros((8,8))],[np.zeros((8,8)),T1@JL[a]@T1.T]]) for a in range(3)]
m=.3
for name,J in (('JL+JR',Jt),('JL+T1JLT1',Jt2)):
    print(name,[np.abs(J[a]@X16-X16@J[a]).max() for a in range(3)])
    print(' comm JxJy-JyJx - iJz',np.abs(J[0]@J[1]-J[1]@J[0]-1j*J[2]).max())
# at k0 along axis and diag: sigma eigenvalues in the union band
for k in [np.array([.4,0,0]),np.array([.3,.3,.3])*1.0,np.array([.5,.2,.1])]:
    U=Uk(k,m); ev,V=np.linalg.eig(U); 
    th=theta(k);w=phi_free(k); oo=np.arccos(np.cos(m)*np.cos(w)); ot=np.arccos(np.cos(m)*np.cos(th))
    idx=[i for i in range(16) if min(abs(ev[i]-np.exp(-1j*oo)),abs(ev[i]-np.exp(-1j*ot)))<1e-8]
    print(k,len(idx))
    Q,_=np.linalg.qr(V[:,idx]); n=k/np.linalg.norm(k)
    for name,J in (('JL+JR',Jt),('JL+T1JLT1',Jt2)):
        S=sum(n[a]*J[a] for a in range(3)); M=Q.conj().T@S@Q
        print(name,'comm with U:',np.abs(S@U-U@S).max(),'eig in band',np.linalg.eigvalsh((M+M.conj().T)/2).round(4),'herm err',np.abs(M-M.conj().T).max())
