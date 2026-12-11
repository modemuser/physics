exec(open('B4.py').read().split("g=float(sys.argv[1])")[0])
from B5 import B
g=float(sys.argv[1]); K=float(sys.argv[2]); phi0=float(sys.argv[3]); eps=float(sys.argv[4]); dirn=eval(sys.argv[5])
d=np.array(dirn,float); d/=np.linalg.norm(d)
# helicity axis = d (rotate): build J about d
def Jaxis(n):
    n=n/np.linalg.norm(n); A=np.zeros((3,3)); A[0,1]=-n[2]; A[1,0]=n[2]; A[0,2]=n[1]; A[2,0]=-n[1]; A[1,2]=-n[0]; A[2,1]=n[0]
    a=-1j*A; I=np.eye(3); return np.kron(a,I)+np.kron(I,a)
Jd=Jaxis(d); evJ,VJ=np.linalg.eigh(Jd)
def hel2(eta):
    T=sum(eta[la*8+lb]*(np.outer(V8[la],V8[lb])+np.outer(V8[lb],V8[la]))/2 for la in range(8) for lb in range(8)).ravel()
    cc=VJ.conj().T@T; tot=np.vdot(T,T).real
    return [round(float(np.sum(abs(cc[abs(evJ-m)<1e-9])**2)/tot),3) for m in range(-2,3)],float(tot)
pair=Pair(S4,K/2*d,K/2*d,0,0,M=1024); Delta=np.exp(-1j*g)-1
def Ms(ph):
    z=(1+eps)*np.exp(1j*ph); P=pair.Pi(z); return np.eye(36)-Delta*(z*(B.T@P@B)-np.eye(36))
f=lambda ph: np.linalg.svd(Ms(ph),compute_uv=False).min()
r=minimize_scalar(f,bounds=(phi0-0.006,phi0+0.006),method='bounded',options=dict(xatol=1e-7))
u,s,vh=np.linalg.svd(Ms(r.x)); eta=B@vh[-1].conj()
print('g',g,'K',K,'dir',dirn,'phi_b',round(r.x,5),'phi_b/cK',round(r.x/(0.5*K),3),'sigma_min',round(s[-1],4))
print('  helicity weights m=-2..2 of the contact-amplitude tensor:',hel2(eta))
