from lib17 import *
rng=np.random.default_rng(1)
k=rng.uniform(-2,2,3)
# orthogonality, k=0 identity, Rev central
for nm,f in [('I xyz',lambda k:TI(k,(0,1,2))),('I zyx',lambda k:TI(k,(2,1,0))),('II x,y,z d0',lambda k:TII(k)),('II z,y,x d0',lambda k:TII(k,(2,1,0)))]:
    T=f(k); print(nm,'orth',abs(T@T.T-I8).max(),' k=0 dev from 1:',abs(f(np.zeros(3))-I8).max())
# Phi checks
print('Phi orth',abs(Phi@Phi.T-I8).max(),'Phi w=w',abs(Phi@np.r_[U0,U0]-np.r_[U0,U0]).max())
for a in range(3):
    print('Phi L_a Phi^-1 = L_sigma a',abs(Phi[:4,:4]@L3[a]@Phi[:4,:4].T-L3[sigma[a]]).max(), ' Phi R_a w -> R_sigma(a) w', abs(Phi@np.kron(np.eye(2),Rr[a])@np.r_[U0,U0]-np.kron(np.eye(2),Rr[sigma[a]])@np.r_[U0,U0]).max())
# F frame equals O with shifted n?
Uf=np.array([1.,0,0,0])
for d in range(3):
    # compare spectrum of V'_a(F frame, n''=a) with O frame n=a+d
    for a in range(3):
        s1=pos_phases(V1(a,k,Uf)); s2=pos_phases(V1((a+d)%3,k,U0)); 
        print('F n=%d vs O n=%d'%(a,(a+d)%3),abs(s1-s2).max())
