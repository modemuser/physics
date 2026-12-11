from B3 import *
import sys
sys.path.insert(0,'.')
from scipy.optimize import minimize_scalar
V8=np.vstack([S4,-S4])
def rotz_J():
    a=np.zeros((3,3),complex); a[0,1]=-1j*(-1)*1; 
    A=np.zeros((3,3)); A[0,1]=-1; A[1,0]=1     # rotation about z: n=(0,0,1): A[0,1]=-n2, A[1,0]=n2
    a=-1j*A; I=np.eye(3); return np.kron(a,I)+np.kron(I,a)
J=rotz_J(); evJ,VJ=np.linalg.eigh(J)
def hel(eta):
    T=sum(eta[la*8+lb]*(np.outer(V8[la],V8[lb])+np.outer(V8[lb],V8[la]))/2 for la in range(8) for lb in range(8)).ravel()
    cc=VJ.conj().T@T; tot=np.vdot(T,T).real
    return [round(float(np.sum(abs(cc[abs(evJ-m)<1e-9])**2)/tot),3) for m in range(-2,3)],tot
g=float(sys.argv[1]); K=float(sys.argv[2]); phi0=float(sys.argv[3]); eps=float(sys.argv[4])
pair=Pair(S4,np.array([0,0,K/2]),np.array([0,0,K/2]),0,0,M=1024)
Delta=np.exp(-1j*g)-1
f=lambda ph: np.linalg.svd(pair.Mmat((1+eps)*np.exp(1j*ph),Delta),compute_uv=False).min()
r=minimize_scalar(f,bounds=(phi0-0.01,phi0+0.01),method='bounded',options=dict(xatol=1e-7))
ph=r.x; u,s,vh=np.linalg.svd(pair.Mmat((1+eps)*np.exp(1j*ph),Delta))
eta=vh[-1].conj()
print('g',g,'K',K,'phi_b',ph,'phi_b/cK',ph/(0.5*K),'sigma_min',s[-1],'next',s[-2])
print('contact amplitude helicity weights m=-2..2 (about K axis), and tensor norm^2:',hel(eta))
# exchange symmetry of eta
E=eta.reshape(8,8); print('norm sym part',np.linalg.norm(E+E.T)/np.linalg.norm(E)/2,'asym part',np.linalg.norm(E-E.T)/np.linalg.norm(E)/2)
