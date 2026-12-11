"""Run 2186: the walk's own current on the 16-component pair step (CRY-734, CRY-947).

Real-space step with every sub-step a conditional shift, and the exact flux through every link.
Conventions as sims/run1803/lib03.py: q = site momentum, one grid unit = one hop of a sub-step,
psi(x) = sum_q e^{iqx} psi(q) (numpy ifftn), eigenphase of W = -omega for positive energy.
W = M(m) . Rev . diag(F_z F_y F_x , F_x F_y F_z) . S8   (per hand; L-hand uses L quaternions, R-hand R).
F_a(q) = cos q_a - sin q_a G_a = exp(-q_a G_a): on G_a = +i it is e^{-i q_a} = shift by +1.
So P+ = (1 - i G_a)/2 moves +1, P- = (1 + i G_a)/2 moves -1, ranges orthogonal.
"""
import sys
sys.dont_write_bytecode = True
sys.path.insert(0, '<local-path>')
import numpy as np
from numpy.fft import fftn, ifftn, fftfreq
from lib03 import U_b, eig_b, X16, JT, Lq, Rq, S8, Rev, om_w, om_t

I4 = np.eye(4)
# groups: (component slice, quaternion set, order of axes)
GROUPS = [(slice(0, 4), Lq, (0, 1, 2)), (slice(4, 8), Lq, (2, 1, 0)),
          (slice(8, 12), Rq, (0, 1, 2)), (slice(12, 16), Rq, (2, 1, 0))]
PP = {}
for gi, (sl, G, order) in enumerate(GROUPS):
    for a in range(3):
        PP[(gi, a)] = ((I4 - 1j * G[a]) / 2, (I4 + 1j * G[a]) / 2)


def onsite(Mx, psi):
    return np.einsum('ij,j...->i...', Mx, psi)


def step(psi, m, flux=None):
    """one tick in real space; psi (16,N,N,N) complex. If flux is a (3,N,N,N) array,
    the link fluxes of this tick are ADDED to it: flux[a][x] = net amount through link x -> x+e_a."""
    S16 = np.zeros((16, 16)); S16[:8, :8] = S8; S16[8:, 8:] = S8
    R16 = np.zeros((16, 16)); R16[:8, :8] = Rev; R16[8:, 8:] = Rev
    Mm = np.cos(m) * np.eye(16) - 1j * np.sin(m) * X16
    phi = onsite(S16, psi)
    out = np.empty_like(phi)
    for gi, (sl, G, order) in enumerate(GROUPS):
        f = phi[sl]
        for a in order:
            Pp, Pm = PP[(gi, a)]
            fp = onsite(Pp, f); fm = onsite(Pm, f)
            if flux is not None:
                flux[a] += (np.abs(fp) ** 2).sum(0) - np.roll((np.abs(fm) ** 2).sum(0), -1, axis=a)
            f = np.roll(fp, 1, axis=1 + a) + np.roll(fm, -1, axis=1 + a)
        out[sl] = f
    return onsite(Mm @ R16, out)


def kstep(psi, m):
    """the same tick through lib03's k-space matrices (check)."""
    N = psi.shape[1]
    q1 = 2 * np.pi * fftfreq(N)
    Q = np.stack(np.meshgrid(q1, q1, q1, indexing='ij'), -1).reshape(-1, 3)
    C = fftn(psi, axes=(1, 2, 3)).reshape(16, -1)
    out = np.empty_like(C)
    for i in range(0, len(Q), 4096):
        U = U_b(Q[i:i + 4096], m)
        out[:, i:i + 4096] = np.einsum('mij,jm->im', U, C[:, i:i + 4096])
    return ifftn(out.reshape(psi.shape), axes=(1, 2, 3))


def qgrid(N):
    q1 = 2 * np.pi * fftfreq(N)
    return np.stack(np.meshgrid(q1, q1, q1, indexing='ij'), -1)


def rest_refs(m, eps=0.05, TOL=1e-6):
    """spin-up and spin-down reference vectors of the positive-energy spin-1/2 space at rest,
    split into the w-type and t-type doublets by their limit along a generic direction."""
    U0 = U_b(np.zeros((1, 3)), m)[0]
    w, V = np.linalg.eig(U0)
    sel = np.abs(w - np.exp(-1j * m)) < 1e-8
    Q, _ = np.linalg.qr(V[:, sel])                  # 5-dim: 4 spin-1/2 + flat spin-0
    Jz = Q.conj().T @ JT[2] @ Q
    ev, ef = np.linalg.eigh((Jz + Jz.conj().T) / 2)
    up = Q @ ef[:, ev > 0.25]; dn = Q @ ef[:, ev < -0.25]
    qg = eps * np.array([[0.31, 0.53, 0.79]])
    ph, Vq = eig_b(U_b(qg, m))
    isw = np.abs(np.exp(1j * ph[0]) - np.exp(-1j * om_w(qg, m)[0])) < 1e-9
    ist = np.abs(np.exp(1j * ph[0]) - np.exp(-1j * om_t(qg, m)[0])) < 1e-9
    out = {}
    for name, B in (('up', up), ('dn', dn)):
        for typ, s in (('w', isw), ('t', ist)):
            Pw = Vq[0][:, s] @ Vq[0][:, s].conj().T
            Mx = B.conj().T @ Pw @ B
            e2, f2 = np.linalg.eigh((Mx + Mx.conj().T) / 2)
            out[(name, typ)] = B @ f2[:, -1]
    return out, (int(isw.sum()), int(ist.sum()))


def packet(N, sig, m, ref, vortex=0, TOL=1e-7):
    """positive-energy spin-1/2 packet at rest (centre N/2): coefficient at q
    = P_+(q) ref * g(q), g = exp(-sig^2 q^2 / 2) (q_x + i q_y)^vortex; P_+ = projector on the
    positive-energy spin-1/2 octet (w and t types, 4 states). Returns psi (16,N,N,N), normalised."""
    Qg = qgrid(N).reshape(-1, 3)
    q2 = (Qg ** 2).sum(1)
    g = np.exp(-sig ** 2 * q2 / 2) * (Qg[:, 0] + 1j * Qg[:, 1]) ** vortex
    keep = np.abs(g) > 1e-12 * np.abs(g).max()
    idx = np.where(keep)[0]
    C = np.zeros((16, len(Qg)), complex)
    for i in range(0, len(idx), 4096):
        ii = idx[i:i + 4096]; qq = Qg[ii]
        ph, V = eig_b(U_b(qq, m))
        ow = om_w(qq, m)[:, None]; ot = om_t(qq, m)[:, None]
        use = (np.abs(np.exp(1j * ph) - np.exp(-1j * ow)) < TOL) | (np.abs(np.exp(1j * ph) - np.exp(-1j * ot)) < TOL)
        z = (np.abs(qq).sum(1) < 1e-12)
        coef = np.einsum('mib,i->mb', V.conj(), ref) * use
        amp = np.einsum('mib,mb->mi', V, coef)
        amp[z] = ref                                   # q = 0: the reference itself (spin-1/2 at +m)
        C[:, ii] = (amp * g[ii, None]).T
    x0 = N // 2
    C *= np.exp(-1j * Qg @ np.array([x0, x0, x0], float))[None]
    psi = ifftn(C.reshape(16, N, N, N), axes=(1, 2, 3))
    return psi / np.sqrt((np.abs(psi) ** 2).sum())


def coords(N):
    x1 = np.arange(N) - N // 2
    return np.stack(np.meshgrid(x1, x1, x1, indexing='ij'), 0).astype(float)


def canon_momentum(psi):
    """pi_a(x) = Re psi^dag(x) (q_a psi)(x), q the generator of unit translations (spectral)."""
    N = psi.shape[1]; Qg = qgrid(N)
    C = fftn(psi, axes=(1, 2, 3))
    out = np.empty((3, N, N, N))
    for a in range(3):
        qpsi = ifftn(C * Qg[..., a][None], axes=(1, 2, 3))
        out[a] = np.real((psi.conj() * qpsi).sum(0))
    return out


def Lz_Sz(psi):
    X = coords(psi.shape[1]); pi = canon_momentum(psi)
    Lz = float((X[0] * pi[1] - X[1] * pi[0]).sum())
    Sz = float(np.real(np.einsum('ixyz,ij,jxyz->', psi.conj(), JT[2], psi)))
    return Lz, Sz


def energy(psi, m):
    """mean energy <omega> (rad/tick) from the k-space step: -angle of <psi|W|psi> per band is not
    additive, so use the eigen-decomposition on the occupied momenta."""
    N = psi.shape[1]
    Qg = qgrid(N).reshape(-1, 3)
    C = fftn(psi, axes=(1, 2, 3)).reshape(16, -1) / N ** 1.5
    wt = (np.abs(C) ** 2).sum(0)
    idx = np.where(wt > 1e-14 * wt.max())[0]
    E = 0.0
    for i in range(0, len(idx), 4096):
        ii = idx[i:i + 4096]
        ph, V = eig_b(U_b(Qg[ii], m))
        c = np.einsum('mib,im->mb', V.conj(), C[:, ii])
        E += float((np.abs(c) ** 2 * (-ph)).sum())
    return E / float(wt.sum())


def far_tangential(src, pos_shift, Rs, nphi=16):
    """A_phi(R) on rings in the plane z = 0 (centre at origin) from nabla^2 A = -4 pi src in free space:
    A(r) = sum src(x) / |r - x|. src (3,N,N,N); pos_shift[a] = offset (3,) of the points where
    component a lives (link midpoints). Returns mean tangential A at each R and its spread."""
    N = src.shape[1]; X = coords(N)
    out = []
    for R in Rs:
        vals = []
        for k in range(nphi):
            ph = 2 * np.pi * (k + 0.5) / nphi
            r = np.array([R * np.cos(ph), R * np.sin(ph), 0.0])
            A = np.zeros(3)
            for a in range(3):
                d = np.sqrt(sum((r[b] - X[b] - pos_shift[a][b]) ** 2 for b in range(3)))
                A[a] = (src[a] / d).sum()
            vals.append(-A[0] * np.sin(ph) + A[1] * np.cos(ph))
        vals = np.array(vals)
        out.append((float(vals.mean()), float(vals.std())))
    return out
