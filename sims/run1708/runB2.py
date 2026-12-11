import sys; sys.path.insert(0,'<local-path>')
from search import *
u0=chirality0_u(0)
UW,_=tick_gen(Wax(0.5),8,u0); UC,_=tick_gen(C2R(),8,np.eye(8)[0])
grid=[0,np.pi/2,np.pi,3*np.pi/2,2*np.pi]
for name,Uf in (('W',UW),('C2R',UC)):
    ev=[]; tot=0
    for k in itertools.product(grid,repeat=4):
        tot+=1
        w=np.linalg.eigvals(Uf(np.array(k)))
        m1=int((abs(w-1)<1e-6).sum()); m2=int((abs(w+1)<1e-6).sum())
        if m1%2==0 and m2%2==0: ev.append((np.round(np.array(k)/np.pi,2).tolist(),m1,m2))
    print(name,'grid pts',tot,'all real-eigenvalue multiplicities even:',len(ev),ev[:12])
    # lines
    bad=[]
    for dirv in [(1,0,0,0),(0,0,0,1),(1,1,0,0),(1,1,1,0),(1,1,1,1),(1,2,3,4)]:
        for t in np.linspace(0,4*np.pi,201):
            w=np.linalg.eigvals(Uf(t*np.array(dirv,float)))
            m1=int((abs(w-1)<1e-6).sum()); m2=int((abs(w+1)<1e-6).sum())
            if m1%2==0 and m2%2==0: bad.append((dirv,round(t,3),m1,m2))
    print(name,'line points with even multiplicities',bad[:10],len(bad))
# L4 and bivector candidates as explicit twisted J on W: violation of J V(k) = V(Rk) J
Ls=LR[:4]
def viol(J,R,Uf,ks):
    return max(np.abs(np.kron(np.eye(2),J)@Uf(k)-Uf(R@k)@np.kron(np.eye(2),J)).max() for k in ks)
rng=np.random.default_rng(1); ks=[rng.uniform(-1,1,4) for _ in range(4)]
P4=np.diag([-1,-1,-1,1.]); 
print('J=L4, parity on 123:',viol(Ls[3],P4,UW,ks), ' J^2=-1:',np.allclose(Ls[3]@Ls[3],-np.eye(8)))
print('J=L3L4, pi rotation in (3,4):',viol(Ls[2]@Ls[3],np.diag([1,1,-1,-1.]),UW,ks),' J^2=-1:',np.allclose((Ls[2]@Ls[3])@(Ls[2]@Ls[3]),-np.eye(8)))
w=np.r_[u0,u0]/np.sqrt(2)
print('overlaps of coin w with J w for J=L4, L3L4:',float(u0@Ls[3]@u0),float(u0@Ls[2]@Ls[3]@u0))
