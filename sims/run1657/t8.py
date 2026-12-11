from lib2 import *
X1=swapW(T1)
h=1e-6
def Uk(k): return U0(np.asarray(k,float))
V0=Uk(np.zeros(3)); w,v=np.linalg.eig(V0)
idx=[i for i in range(16) if abs(w[i]-1)<1e-8]; Q,_=np.linalg.qr(v[:,idx]); print('cluster dim',Q.shape[1])
G=[]
for a in range(3):
    e=np.zeros(3); e[a]=h
    G.append(Q.conj().T@((Uk(e)-Uk(-e))/(2*h))@Q/1j)
G=[(g+g.conj().T)/2 for g in G]
cas=sum(g@g for g in G); ew,ev_=np.linalg.eigh(cas); print('casimir',np.round(ew,4))
sub=ev_[:,ew>.5]   # 8 spin-1/2 states
flat=ev_[:,ew<.5]
Xp=Q.conj().T@X1@Q          # P X P in cluster basis
print('X maps spin1/2 -> spin1/2 (leak):',np.abs(flat.conj().T@Xp@sub).max(),' flat<->flat block\n',np.round(flat.conj().T@Xp@flat,3))
al=[2*sub.conj().T@g@sub for g in G]
bet=-sub.conj().T@Xp@sub   # H = k.G - m X
print('alpha anticomm dev',max(np.abs(al[a]@al[b]+al[b]@al[a]-2*(a==b)*np.eye(8)).max() for a in range(3) for b in range(3)))
print('beta herm',np.abs(bet-bet.conj().T).max(),'beta^2-1',np.abs(bet@bet-np.eye(8)).max())
print('{alpha_a,beta}',[np.abs(al[a]@bet+bet@al[a]).max() for a in range(3)])
g5=-1j*al[0]@al[1]@al[2]; print('g5 eig',np.round(np.linalg.eigvalsh((g5+g5.conj().T)/2),4),'g5 herm dev',np.abs(g5-g5.conj().T).max())
print('{g5,beta}',np.abs(g5@bet+bet@g5).max(),' [g5,alpha]',max(np.abs(g5@a-a@g5).max() for a in al))
# basis: chirality L, R
wg,vg=np.linalg.eigh((g5+g5.conj().T)/2)
sL=vg[:,wg>0]; sR=vg[:,wg<0]
print('beta L-R block norm',np.abs(sR.conj().T@bet@sL).max(),' L-L block',np.abs(sL.conj().T@bet@sL).max())
# H^2 check
k=np.array([.3,-.2,.5]); m=.4
H=sum(k[a]*al[a]/2 for a in range(3))+m*bet
print('H eig',np.round(np.linalg.eigvalsh(H),4),' sqrt(m2+k2/4)',np.sqrt(m*m+k@k/4))
print('H^2 - (m^2+k^2/4)',np.abs(H@H-(m*m+k@k/4)*np.eye(8)).max())
# the other states of cluster: flat ones and their X coupling; the -1 cluster (6 states)
idm=[i for i in range(16) if abs(w[i]+1)<1e-8]; Qm,_=np.linalg.qr(v[:,idm])
Gm=[]
for a in range(3):
    e=np.zeros(3); e[a]=h
    Gm.append(Qm.conj().T@((Uk(e)-Uk(-e))/(2*h))@Qm/1j)
Gm=[(g+g.conj().T)/2 for g in Gm]
Xm=Qm.conj().T@X1@Qm; Xm=Xm
print('-1 cluster dim',Qm.shape[1],'casimir',np.round(np.linalg.eigvalsh(sum(g@g for g in Gm)),3))
print('-1 cluster: Xm^2-1',np.abs(Xm@Xm-np.eye(6)).max(),' anticomm with G',[np.abs(g@Xm+Xm@g).max() for g in Gm],' Xm eig',np.round(np.linalg.eigvalsh((Xm+Xm.conj().T)/2),3))
