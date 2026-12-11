src=open('tB1.py').read().split("out={}")[0]; exec(src)
sz=np.diag([1,-1]); 
for hops,d in (((0,1,2),0),((0,1,2),1),((0,1,2),2),((2,1,0),0)):
    f=lambda k:TIIb(k,hops,d,'fwd')
    Z,_=commutant(f); Zs=np.array(Z)
    # pick J: element not proportional to identity with square -1: Z=span{1,J}
    X=Zs[0]; 
    # project out identity part
    for z in Zs:
        zz=z-np.trace(z)/8*I8
        if np.linalg.norm(zz)>1e-6: J=zz/np.sqrt(-np.trace(zz@zz)/8); break
    print('hops',hops,'d',d,'J^2+1',abs(J@J+I8).max(),'J antisym',abs(J+J.T).max())
    for nm,M in [('1(x)R',np.eye(2)),('sz(x)R',sz),('sx(x)R',np.array([[0,1],[1,0]]))]:
        ov=[ (np.kron(M,Rr[a])*J).sum()/8 for a in range(3)]
        print('   overlap with %s_a (a=x,y,z):'%nm,np.round(ov,4))
    # overlap with left turns
    for nm,M in [('1(x)L',np.eye(2)),('sz(x)L',sz)]:
        print('   overlap with %s_a:'%nm,np.round([ (np.kron(M,L3[a])*J).sum()/8 for a in range(3)],4))
    # J in terms of w: J w
    w=np.r_[U0,U0]/np.sqrt(2); print('   J w =',np.round(J@w,4))
