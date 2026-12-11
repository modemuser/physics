# B in 1+1: two walkers on the 1D four-label massless net (omega = k/2 exactly), contact meeting e^{-igX} (X swaps the two walkers' labels)
# exact: finite relative ring of L sites at fixed total momentum K, dense diagonalisation; localised states flagged by weight at r=0.
import numpy as np, sys
t=np.array([1,1,-1,-1.])
S4=0.5*np.ones((4,4))-np.eye(4)
Rev=np.kron(np.array([[0,1],[1,0]]),np.eye(2))
def U1(k): return Rev@np.diag(np.exp(1j*k*t/2))@S4
X=np.zeros((16,16))
for a in range(4):
    for b in range(4): X[a*4+b,b*4+a]=1
def Gc(g): return np.cos(g)*np.eye(16)-1j*np.sin(g)*X
def run(K,g,L=201,gate=None):
    qs=2*np.pi*(np.arange(L)-L//2)/L*1.0   # relative momentum, period 2pi (see note)
    D=Gc(g)-np.eye(16) if gate is None else gate-np.eye(16)
    n=16
    U0=[np.kron(U1(K/2+q),U1(K/2-q)) for q in qs]
    M=np.zeros((n*L,n*L),complex)
    for i,q in enumerate(qs):
        M[i*n:(i+1)*n,i*n:(i+1)*n]+=U0[i]
        for j in range(L):
            M[i*n:(i+1)*n,j*n:(j+1)*n]+=D@U0[j]/L
    ev,V=np.linalg.eig(M)
    # orthonormalise within near-degenerate? use schur instead for stability
    return M,ev,V,qs
if __name__=='__main__':
    from scipy.linalg import schur
    L=int(sys.argv[1]) if len(sys.argv)>1 else 101
    for K in (0.4,1.0):
        for g in (0.0,0.2,np.pi/2,np.pi):
            M,ev,V,qs=run(K,g,L)
            print('K=%.2f g=%.3f unitary err %.1e'%(K,g,np.abs(M.conj().T@M-np.eye(M.shape[0])).max()))
            T_,Z=schur(M,output='complex'); ph=np.angle(np.diag(T_))
            # contact weight: |sum_q psi(q)|^2 / L per label sum
            n=16; w=np.zeros(len(ph))
            for m in range(len(ph)):
                psi=Z[:,m].reshape(L,n); w[m]=np.sum(np.abs(psi.sum(0)/np.sqrt(L))**2)
            idx=np.where(w>0.05)[0]
            print('   states with contact weight>0.05:',[(round(float(ph[m]),4),round(float(w[m]),3)) for m in idx][:12],' c*K=',K/2, ' free-edge pi-cK=',np.pi-K/2)
