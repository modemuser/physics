from lib18 import *
ka=np.array([.3]*3)
def sp(M): return np.sort(np.angle(np.linalg.eigvals(M)))
for hops,d,s in (((0,1,2),1,1),((2,1,0),0,1),((2,1,0),0,-1),((0,1,2),1,-1)):
    P,_=Pstep(ka,hops,d,s); T=TII(ka,hops,d)
    print(hops,d,s,'comm',abs(P@T-T@P).max())
    print(' T',np.round(sp(T),4)); print(' P3',np.round(sp(P@P@P),4)); print(' P',np.round(sp(P),4))
