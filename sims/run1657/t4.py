from lib2 import *
print('T1 T2 commute',np.abs(T1@T2-T2@T1).max(),' T1=S8 T2?',np.abs(T1-S8@T2).max(),np.abs(T1+S8@T2).max(),' T2^2',np.abs(T2@T2-np.eye(8)).max())
# identify Y
Y=T2[:4,:4]; print('Y\n',Y)
from lib import L,R
Lw=(np.eye(4)+L[0]+L[1]+L[2])/2; Rw=(np.eye(4)+R[0]+R[1]+R[2])/2; C=np.diag([1,-1,-1,-1.])
cands={'Lw':Lw,'Rw':Rw,'LwRw':Lw@Rw,'LwRwC':Lw@Rw@C,'Lwb Rwb':Lw.T@Rw.T,'Lw Rwb':Lw@Rw.T,'Lwb Rw':Lw.T@Rw,'C':C,'S4':np.ones((4,4))/2-np.eye(4)}
for n,c in cands.items():
    for s in (1,-1):
        if np.abs(Y-s*c).max()<1e-9: print('Y =',s,n)
# also T2 blocks
print('T2 off block',np.abs(T2[:4,4:]).max(), 'T2 lower block==Y',np.abs(T2[4:,4:]-Y).max())
print('T1 f-block\n',T1[:4,:4],'\n T1 fb\n',T1[:4,4:])
