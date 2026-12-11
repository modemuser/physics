import sys; sys.path.insert(0,'<local-path>')
from lib60 import *
import scipy.sparse as sp, scipy.linalg as sl
X16=swapW(T1)
def build_U(N,mx,phix=None):
    """sparse 16N x 16N one-tick unitary, index = comp*N + x ; mx (N,) meeting angle; phix (N,) phase per tick (potential) applied after."""
    cols=[]
    psi=np.zeros((16,N),complex)
    rows=[];cs=[];vals=[]
    for a in range(16):
        for x in range(N):
            psi[:]=0; psi[a,x]=1
            out=tick16(psi,mx)
            if phix is not None: out=out*np.exp(-1j*phix)[None,:]
            nz=np.nonzero(abs(out)>1e-14)
            idx=nz[0]*N+nz[1]
            rows.extend(idx); cs.extend([a*N+x]*len(idx)); vals.extend(out[nz])
    return sp.csr_matrix((vals,(rows,cs)),shape=(16*N,16*N))
def site(N):  # site index of each basis element
    return np.tile(np.arange(N),16)
def U0k(q,m):
    """16x16 k-space tick at site-momentum q (psi_x = e^{iqx} v), k=2q"""
    return Umx(2*q,m)
