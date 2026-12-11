from lib92 import *
np.set_printoptions(precision=6,suppress=True,linewidth=170)
f=lambda k: np.arccos(np.prod(np.cos(k)))
def Ephase(q,s=1): # published Weyl walk phase, cos E = ccc - s sss
    c=np.cos(q);sn=np.sin(q); return np.arccos(np.prod(c)-s*np.prod(sn))
for kind in ('b','a'):
    U=tickV(lambda k,kd=kind:A3(k,0.5,kd))
    for k in ([.3,-.7,1.1],[-.3,.7,-1.1],[0.6,0.6,0.6],[0,0,1.2]):
        k=np.array(k)
        ph=np.sort(np.angle(np.linalg.eigvals(U(k))))
        print(kind,k,ph)
        # candidates
        print('   2E(k/4)+',2*Ephase(k/4,1),'2E(k/4)-',2*Ephase(k/4,-1),'omega_s(k)',f(k/2),'2theta(k/2)...','f(k)/2',f(k)/2, 'pi-..')
        # forward block alone
        A=A3(k,0.5,kind); print('   forward A phases',np.sort(np.angle(np.linalg.eigvals(A))))
