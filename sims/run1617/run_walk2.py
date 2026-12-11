"""run1617: exact check of cos^2(omega_W)=C^2+S^2 and (lam-1)^2 factor for the two-tick mirror walk."""
import numpy as np, json
eps=[(1,1,1),(1,-1,-1),(-1,1,-1),(-1,-1,1)]; s=np.array(eps)/2.0
S=np.ones((4,4))/2-np.eye(4)
D=lambda k,sg: np.diag(np.exp(1j*sg*(s@k)))
W=lambda k: D(k,-1)@S@D(k,1)@S
rng=np.random.default_rng(3); err=0; err1=0; errtr=0; gap=0
for _ in range(2000):
    k=rng.uniform(-6,6,3); a,b,c=k/2
    C=np.cos(a)*np.cos(b)*np.cos(c); Sv=np.sin(a)*np.sin(b)*np.sin(c)
    ev=np.linalg.eigvals(W(k))
    T=abs(np.exp(1j*(s@k)).sum())**2-4
    # (lam-1)^2 (lam^2 + c lam + 1), c = 1 - T/4, -c = 2cos(2 omega) = T/4-1 = 4(C^2+S^2)-2
    pc=np.poly(ev)   # monic
    cc=1-T/4
    ref=np.polymul([1,-2,1],[1,cc,1])
    err=max(err,np.abs(pc-ref).max())
    errtr=max(errtr,abs(abs(np.exp(1j*(s@k)).sum())**2-16*(C**2+Sv**2)))
    gap=max(gap,abs(-cc-(4*(C**2+Sv**2)-2)))
print(err,errtr,gap)
json.dump({'max_err_charpoly_factorisation':err,'max_err_|sum z|^2=16(C^2+S^2)':errtr,'max_err_2cos2w=4(C^2+S^2)-2':gap,'samples':2000},open('<local-path>','w'))
