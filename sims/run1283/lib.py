"""The map's body walk (DiracWalk.latticeStep) on a ring of N planes in z, plane waves (kx, ky) in x and y.
Quaternion amplitude chi = a + j b, a, b complex (complex structure: right multiplication by i)."""
import numpy as np

def qm(p, q):
    a0, a1, a2, a3 = p; b0, b1, b2, b3 = q
    return np.array([a0*b0 - a1*b1 - a2*b2 - a3*b3, a0*b1 + a1*b0 + a2*b3 - a3*b2,
                     a0*b2 - a1*b3 + a2*b0 + a3*b1, a0*b3 + a1*b2 - a2*b1 + a3*b0])
E1 = np.array([1., 0, 0, 0]); EJ = np.array([0., 0, 1, 0])
def coords(x):  # quaternion (1,i,j,k comps) -> (a, b) with chi = a + j b: a = x0 + i x1, b = x2 - i x3
    return np.array([x[0] + 1j*x[1], x[2] - 1j*x[3]])
def Lmat(q):    # left multiplication by q as a complex 2x2 matrix
    return np.stack([coords(qm(q, E1)), coords(qm(q, EJ))], axis=1)
LI, LJ, LK = (Lmat(np.array(v, float)) for v in ([0, 1, 0, 0], [0, 0, 1, 0], [0, 0, 0, 1]))
def up(L): return (np.eye(2) - 1j*L)/2     # up q chi = (chi - q chi i)/2
def dn(L): return (np.eye(2) + 1j*L)/2
SZ = 1j*LK                                   # spin along z: Hermitian, eigenvalues +-1

def Mmove(L, k):  return up(L)*np.exp(-1j*k) + dn(L)*np.exp(1j*k)
def Minv(L, k):   return up(L)*np.exp(1j*k) + dn(L)*np.exp(-1j*k)

def build(kx, ky, a, parts=False):
    """U (one step), U_s (symmetric frame), and pieces. a: array of the flip angle on each of the N planes."""
    N = len(a)
    Z1 = np.zeros((2*N, 2*N), complex); Z2 = np.zeros((2*N, 2*N), complex)
    for z in range(N):
        zm, zp = (z - 1) % N, (z + 1) % N
        Z1[2*z:2*z+2, 2*zm:2*zm+2] += up(LK); Z1[2*z:2*z+2, 2*zp:2*zp+2] += dn(LK)
        Z2[2*z:2*z+2, 2*zp:2*zp+2] += up(LK); Z2[2*z:2*z+2, 2*zm:2*zm+2] += dn(LK)
    IN = np.eye(N)
    W1 = np.kron(IN, Mmove(LI, kx) @ Mmove(LJ, ky)) @ Z1     # weylMove: z, then y, then x
    W2 = Z2 @ np.kron(IN, Minv(LJ, ky) @ Minv(LI, kx))        # weylInv:  x, then y, then z
    c = np.repeat(np.cos(a), 2); s = np.repeat(np.sin(a), 2)
    ch = np.repeat(np.cos(a/2), 2); sh = np.repeat(np.sin(a/2), 2)
    D = np.block([[W1, np.zeros_like(W1)], [np.zeros_like(W1), W2]])
    C = np.block([[np.diag(c), -np.diag(s)], [np.diag(s), np.diag(c)]])
    Ch = np.block([[np.diag(ch), -np.diag(sh)], [np.diag(sh), np.diag(ch)]])
    U = C @ D
    Us = Ch @ D @ Ch     # C^(-1/2) U C^(1/2) = C^(1/2) D C^(1/2)
    if parts: return U, Us, Ch, W1, W2
    return U, Us, Ch

def gamma(N):
    Z = np.zeros((2*N, 2*N)); I2 = np.eye(2*N)
    return np.block([[Z, I2], [I2, Z]])
def sz_op(N): return np.kron(np.eye(2*N), SZ)  # hand index major, then plane, then 2 comps: kron(I_{2N}, SZ) is wrong ordering? see below

def sz_full(N):
    S = np.kron(np.eye(N), SZ)
    Z = np.zeros_like(S)
    return np.block([[S, Z], [Z, S]])

def eig_unitary(Us):
    """orthonormal eigenvectors of a unitary matrix: eigh of a generic Hermitian combination of its two parts."""
    Ah = (Us + Us.conj().T)/2; Bh = (Us - Us.conj().T)/(2j)
    w, V = np.linalg.eigh(Ah + 0.3719*Bh)
    lam = np.einsum('ij,ij->j', V.conj(), Us @ V)
    res = np.max(np.abs(Us @ V - V*lam))
    return np.angle(lam), V, res

def hands_density(V, Ch, N):
    """density per plane (original frame) of columns of V (symmetric frame): sum of |.|^2 over the 4 amplitudes."""
    psi = Ch @ V
    d = np.abs(psi)**2
    return d[:2*N].reshape(N, 2, -1).sum(1) + d[2*N:].reshape(N, 2, -1).sum(1)

def angle_profile(N, kind, th, lo=0, hi=None, th2=None):
    a = np.full(N, th)
    if kind == 'slab': a[lo:hi] = -th if th2 is None else -th2
    elif kind == 'plane': a[lo] = -th
    elif kind == 'raw': a[lo:hi] = th2
    return a

def faces_of(N, kind_edges, w):
    """plane-index windows around each face: edge e sits between plane e-1 and e."""
    return [np.array([(e + j) % N for j in range(-w, w)]) for e in kind_edges]

def window_proj(V, N, win):
    """weight matrix of columns of V (symmetric frame; 4 amplitudes on each plane, two blocks) on planes `win`."""
    rows = np.concatenate([2*np.array(win)[:, None] + np.arange(2)[None, :]]).ravel()
    rows = np.concatenate([rows, rows + 2*N])
    X = V[rows, :]
    return X.conj().T @ X

def split_by_face(Vsub, N, edges, w):
    """Within an orthonormal set Vsub, rotate to the eigenvectors of the face-window weight; return list per edge."""
    out = []
    P = [window_proj(Vsub, N, win) for win in faces_of(N, edges, w)]
    # diagonalise the sum of the face weights minus ...: use each edge's own weight matrix
    for e, Pe in enumerate(P):
        ev, U = np.linalg.eigh(Pe)
        keep = ev > 0.5
        out.append((Vsub @ U[:, keep], ev[keep]))
    return out
