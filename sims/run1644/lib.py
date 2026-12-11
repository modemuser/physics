import numpy as np, itertools
def links(D):  # D = d+1 forward directions
    q=2*D
    v=np.zeros((q,D),int)
    for i in range(D): v[i,i]=1; v[D+i,i]=-1
    rev=np.array([(l+D)%q for l in range(q)])
    return q,v,rev
def S8(q): return 2.0*np.ones((q,q))/q-np.eye(q)
def Sth(q,th):
    P=np.ones((q,q))/q; return np.exp(-1j*th)*P-np.exp(1j*th)*(np.eye(q)-P)
def bloch(p,D,th=0.0):
    q,v,rev=links(D); S=Sth(q,th) if th else S8(q)
    U=np.zeros((q,q),complex)
    for l in range(q):
        U[rev[l],:]=np.exp(-1j*np.dot(p,v[l]))*S[l,:]
    return U
# real-space on torus L^D: psi[x...,l]
def step(psi,D,Sx=None,S=None,sites=None):
    """psi shape (L,)*D+(q,). S either matrix (q,q) uniform or array (L,)*D+(q,q)."""
    q,v,rev=links(D)
    if S is None: S=S8(q)
    if S.ndim==2: out=np.einsum('lm,...m->...l',S,psi)
    else: out=np.einsum('...lm,...m->...l',S,psi)
    new=np.zeros_like(psi)
    for l in range(q):
        # amount leaving along l from x arrives at x+v_l on link rev l
        new[...,rev[l]]=np.roll(out[...,l],shift=tuple(v[l]),axis=tuple(range(D)))
    return new
