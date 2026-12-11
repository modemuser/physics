from lib17 import *
rng=np.random.default_rng(11); k=rng.uniform(-1.5,1.5,3)
C=np.prod(np.cos(k/2)); S=np.prod(np.sin(k/2)); th=np.arccos(np.sqrt((1+np.prod(np.cos(k)))/2))
print('k',k,'C+-S acos',np.arccos(C+S),np.arccos(C-S),'acos C',np.arccos(C),'theta',th,np.pi-th)
for nm,f in [('I xyz',lambda k:TI(k,(0,1,2))),('II xyz d0',lambda k:TII(k)),('II xyz d1',lambda k:TII(k,(0,1,2),1)),('II zyx d0',lambda k:TII(k,(2,1,0),0))]:
    T=f(k); ev=np.linalg.eigvals(T); print(nm,np.round(np.sort(np.angle(ev)),5))
    # char poly coefficients
    cp=np.poly(T); print('  charpoly',np.round(cp.real,5))
    # k-> -k
    ev2=np.angle(np.linalg.eigvals(f(-k))); print('  at -k',np.round(np.sort(ev2),5))
    # real eigenvalues?
    print('  |imag| min of eigenvalues',abs(ev.imag).min())
    # commutant dimension of single matrix (generic): 
    M=np.kron(np.eye(8),T.T)-np.kron(T,np.eye(8)); s=np.linalg.svd(M,compute_uv=False); print('  single-matrix commutant dim',int((s<1e-9).sum()))
