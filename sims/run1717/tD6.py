exec(open('tD5.py').read().split("# (1)")[0])
exec("def intertw"+open('tD5.py').read().split("def intertw")[1].split("for nm,T1,T2")[0])
for nm,T1,T2 in (('IIb xyz d0 / zyx d2',lambda k:TIIb(k,(0,1,2),0,'fwd'),lambda k:TIIb(k,(2,1,0),2,'fwd')),
                 ('IIa xyz d1 / zyx d0',lambda k:TII(k,(0,1,2),1),lambda k:TII(k,(2,1,0),0)),
                 ('IIa xyz d0 / zyx d0',lambda k:TII(k,(0,1,2),0),lambda k:TII(k,(2,1,0),0))):
    N=intertw(T1,T2); W=sum(rng.normal()*n for n in N); U,s,Vh=np.linalg.svd(W); Wo=U@Vh
    Z=np.zeros((8,8)); X=np.block([[Z,Wo],[Wo.T,Z]]); U0f=lambda k:np.block([[T1(k),Z],[Z,T2(-k)]])
    k=rng.uniform(-2,2,3); U_=U0f(k); xinv=abs(X@U_@X-np.linalg.inv(U_)).max()
    m=0.37; Um=(np.cos(m)*np.eye(16)-1j*np.sin(m)*X)@U_
    om=np.angle(np.linalg.eigvals(Um)); phi=np.angle(np.linalg.eigvals(U_))
    print(nm,'X inverts pair',xinv,'cos w = cos m cos phi err',max(min(abs(np.cos(w)-np.cos(m)*np.cos(phi))) for w in om))
