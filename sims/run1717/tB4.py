from lib17 import *
rng=np.random.default_rng(7)
k=rng.uniform(-2,2,3)
for hops,d in (((0,1,2),0),((0,1,2),1),((2,1,0),0)):
    T=TIIb(k,hops,d,'fwd'); ns=[(a+d)%3 for a in hops]
    print('hops',hops,'d',d,'meeting directions n_j',ns, ' [J=R_a, T] for a=x,y,z:',[round(abs(np.kron(np.eye(2),Rr[a])@T-T@np.kron(np.eye(2),Rr[a])).max(),4) for a in range(3)])
    # the coin product S_{n3} S_{n2} S_{n1} 
    P=Sa(ns[2])@Sa(ns[1])@Sa(ns[0]); print('   S3 S2 S1 vs 1:',abs(P-np.eye(8)).max(), 'blocks commute with R_a:',[round(abs(np.kron(np.eye(2),Rr[a])@Sa(ns[j])-Sa(ns[j])@np.kron(np.eye(2),Rr[a])).max(),3) for a in range(3) for j in range(1)])
