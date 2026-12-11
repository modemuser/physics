from lib14 import *
rng=np.random.default_rng(1)
k=rng.uniform(-1.5,1.5,3)
C,Sx=CS(k); print('k',k,'C+S',C+Sx,'C-S',C-Sx,'acos',np.arccos(C+Sx),np.arccos(C-Sx),np.arccos(C))
print('V* phases',np.round(phases(Vstar(k)),5))
for a,n in enumerate([(1,0,0),(0,1,0),(0,0,1),(1,1,1)]):
    S=coin(n); V=tick(k,S); J,Bc=cplx(n)
    print(n,'orth',abs(V@V.T-np.eye(8)).max(),'[J,V]',abs(np.kron(np.eye(2),Rn(n))@V-V@np.kron(np.eye(2),Rn(n))).max())
    print(' real8 phases',np.round(phases(V),5))
    Vcc=Vc(k,S,n); print(' complex4 phases',np.round(np.sort(np.angle(np.linalg.eigvals(Vcc))),5), 'unit err',abs(Vcc.conj().T@Vcc-np.eye(4)).max())
S=coin(quat=True); print('quat coin phases',np.round(phases(tick(k,S)),5), 'is diag(B,A)?',abs(tick(k,S)-np.block([[Astar(-k).T,np.zeros((4,4))],[np.zeros((4,4)),Astar(k)]])).max())
S=coin(None); print('V* check',abs(tick(k,S)-Vstar(k)).max())
