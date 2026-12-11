"""Linear check: does 'each of the eight links carries the source's excess times D_i^k' give GR's boosted field?
h = A sum_i w_i n_i n_i + B eta, n_i = (1, s_i) for the 8 BCC directions, static calibration A = 3U/8 (8 links), B = U.
Target (linearised boosted Schwarzschild, lower indices): h_mn = 2U (eta_mn + 2 u_m u_n), u_m = gamma(-1, V)."""
import numpy as np, itertools
S=np.array([s for s in itertools.product((1,-1),repeat=3)])/np.sqrt(3)   # 8 links
eta=np.diag([-1,1,1,1.])
def h_links(U,V,k):
    g=1/np.sqrt(1-V@V);h=U*eta.copy()
    for s in S:
        D=g*(1+V@s)                       # Doppler factor of the link
        nl=np.array([-1,*s])               # n_i with index lowered
        h+=(3*U/8)*D**k*np.outer(nl,nl)
    return h
def h_target(U,V):
    g=1/np.sqrt(1-V@V);u=g*np.array([-1,*V]);return 2*U*(eta+2*np.outer(u,u))
U=1e-3;V=np.array([0.01,0.004,-0.007])
print("static check, max|h_links - h_target| at V=0:",np.abs(h_links(U,0*V,4)-h_target(U,0*V)).max())
for k in range(0,7):
    d=h_links(U,V,k)-h_target(U,V)
    print(f"k={k}: h_0i links {np.round(h_links(U,V,k)[0,1:]/U,5)} target {np.round(h_target(U,V)[0,1:]/U,5)}  max|diff|/U = {np.abs(d).max()/U:.2e}")
# four forward links only (tetrahedron): cubic anisotropy?
S4=np.array([[1,1,1],[1,-1,-1],[-1,1,-1],[-1,-1,1]])/np.sqrt(3)
h=U*eta.copy()
for s in S4:
    D=(1+V@s);nl=np.array([-1,*s]);h+=(3*U/4)*D**4*np.outer(nl,nl)
print("four links only, k=4: h_xy/U =",h[1,2]/U," (target 0; GR has no such term), h_0i/U =",np.round(h[0,1:]/U,5))
