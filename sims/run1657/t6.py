from lib2 import *
Xs={'swap(T1)':swapW(T1),'swap(T2)':swapW(T2),'swap(C)':swapW(C8),'swap(1)':swapW(np.eye(8)),'swap(Rev)':swapW(Rev.real),'swap(T2 on f,b: Y)':None}
del Xs['swap(T2 on f,b: Y)']
def ph16(M): return np.sort(np.angle(np.linalg.eigvals(M)))
m=0.2
for name,X in Xs.items():
    print('==',name,' hermitian',np.abs(X-X.conj().T).max(),' X^2=1',np.abs(X@X-np.eye(16)).max())
    # commutation / anticommutation relation with U0
    for k in (np.array([.3,.2,.1]),):
        U=U0(k); 
        print(' comm  |XU-UX|',np.abs(X@U-U@X).max(),' inv-law |XUX-U^-1|',np.abs(X@U@X-np.linalg.inv(U)).max(),' |XU(k)X-U(-k)|',np.abs(X@U@X-U0(-k)).max())
    k0=np.zeros(3)
    print(' k=0 phases',np.round(ph16(Um(k0,X,m)),4))
    k=np.array([.1,0,0]); p=ph16(Um(k,X,m)); print(' k=(.1,0,0) phases',np.round(p,4),' sqrt(m^2+k^2/4)=',round(np.sqrt(m*m+.0025),4))
    # cos law check
    k=np.array([.3,.2,.1]); phi=np.angle(np.linalg.eigvals(U0(k)))
    pred=[]
    for f in phi:
        w=np.arccos(np.cos(m)*np.cos(f)); pred+=[w,-w]
    # compare sets
    act=np.angle(np.linalg.eigvals(Um(k,X,m)))
    print(' cos-law set dev',cmpset(act,np.array(pred)[:16]) if False else None)
