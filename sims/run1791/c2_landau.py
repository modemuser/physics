"""C2. Landau levels of the walk V* in a plane (k_z = 0) with flux beta per half-step plaquette (qB = 4 beta per cube^2).
Landau gauge: phase e^{i beta X} on every +y half-step link at column X; beta = 2 pi / Qp; magnetic cell of Qp columns.
Compare the quasi-energies near 0 and near pi with Dirac (E_n = sqrt(2 n beta)) and with Onsager's rule on the exact lattice bands."""
import numpy as np, json, sys
from scipy.optimize import brentq
from scipy.integrate import quad
from lib91 import *
def Ublock_F(a, Qp, beta, Kx, ky):
    """F_a on one block of 4 components over Qp columns: matrix (4Qp x 4Qp). index = 4*X + comp"""
    n = 4*Qp; F = np.zeros((n, n), complex)
    for X in range(Qp):
        if a == 0:
            # psi_new(X) = Pi+ psi(X-1) + Pi- psi(X+1), Bloch psi(X+Qp) = e^{i Kx} psi(X)
            Xm, ph_m = (X-1) % Qp, (np.exp(-1j*Kx) if X == 0 else 1.0)
            Xp, ph_p = (X+1) % Qp, (np.exp(1j*Kx) if X == Qp-1 else 1.0)
            F[4*X:4*X+4, 4*Xm:4*Xm+4] += PiP[0]*ph_m
            F[4*X:4*X+4, 4*Xp:4*Xp+4] += PiM[0]*ph_p
        elif a == 1:
            e = np.exp(1j*beta*X)
            F[4*X:4*X+4, 4*X:4*X+4] += PiP[1]*e*np.exp(-1j*ky) + PiM[1]*np.conj(e)*np.exp(1j*ky)
        else:
            F[4*X:4*X+4, 4*X:4*X+4] += I4
    return F
def U_mag(Qp, beta, Kx=0.0, ky=0.0):
    Fx, Fy, Fz = (Ublock_F(a, Qp, beta, Kx, ky) for a in range(3))
    A = Fz@Fy@Fx; B = Fx@Fy@Fz
    n = 4*Qp
    # reorder to [fwd block (4Qp), back block (4Qp)]; S8 acts per column on (fwd 4, back 4)
    S = np.zeros((2*n, 2*n))
    for X in range(Qp):
        idx = list(range(4*X, 4*X+4)) + list(range(n+4*X, n+4*X+4))
        S[np.ix_(idx, idx)] = S8
    D = np.zeros((2*n, 2*n), complex); D[:n, :n] = A; D[n:, n:] = B
    R = np.zeros((2*n, 2*n)); R[:n, n:] = np.eye(n); R[n:, :n] = np.eye(n)
    return R@D@S
# Onsager areas in grid units (kappa = k/2): w band cos w = cos kx cos ky ; theta band cos 2 th = cos 2kx cos 2ky
def area(Efun, E):
    def r_of(ph):
        f = lambda r: Efun(r*np.cos(ph), r*np.sin(ph)) - E
        return brentq(f, 1e-12, 1.2)
    return quad(lambda ph: 0.5*r_of(ph)**2, 0, 2*np.pi, limit=200)[0]
wfun = lambda a, b: np.arccos(np.clip(np.cos(a)*np.cos(b), -1, 1))
tfun = lambda a, b: 0.5*np.arccos(np.clip(np.cos(2*a)*np.cos(2*b), -1, 1))
def onsager_levels(Efun, beta, nmax):
    out = []
    Amax = area(Efun, 0.6)
    for n in range(1, nmax+1):
        target = 2*np.pi*beta*n
        if target > Amax: break
        out.append(brentq(lambda E: area(Efun, E) - target, 1e-6, 0.6))
    return out
res = {}
for Qp in [int(a) for a in sys.argv[1:]] or [100, 200]:
    beta = 2*np.pi/Qp
    U = U_mag(Qp, beta)
    print('Qp', Qp, 'unitarity', abs(U@U.conj().T - np.eye(len(U))).max())
    ph = np.angle(np.linalg.eigvals(U))
    U2 = U_mag(Qp, beta, Kx=0.7, ky=0.3); ph2 = np.angle(np.linalg.eigvals(U2))
    near0 = np.sort(ph[np.abs(ph) < 0.5]); nearpi = np.sort(np.angle(-np.exp(1j*ph[np.abs(np.abs(ph)-np.pi) < 0.5])))
    pos = near0[near0 > -1e-9]
    # cluster
    def clusters(v, tol=2e-4):
        v = np.sort(v); cl = [];
        for e in v:
            if cl and abs(e - cl[-1][-1]) < tol: cl[-1].append(e)
            else: cl.append([e])
        return [(float(np.mean(c)), len(c)) for c in cl]
    c0 = clusters(pos); cpi = clusters(nearpi[nearpi > -1e-9])
    dirac = [np.sqrt(2*n*beta) for n in range(0, 8)]
    ons_w = onsager_levels(wfun, beta, 6); ons_t = onsager_levels(tfun, beta, 6)
    print(' near 0 (>=0) levels (value, multiplicity):', [(round(a, 7), m) for a, m in c0[:12]])
    print(' near pi (offset from pi, >=0):', [(round(a, 7), m) for a, m in cpi[:10]])
    print(' Dirac sqrt(2 n beta):', np.round(dirac, 7))
    print(' Onsager w band:', np.round(ons_w, 7)); print(' Onsager theta band:', np.round(ons_t, 7))
    # flatness: compare spectra at two Bloch momenta near 0
    p2 = np.sort(ph2[(ph2 > -1e-9) & (ph2 < 0.5)])
    print(' flatness: first levels at (Kx,ky)=(0.7,0.3):', np.round(clusters(p2)[:8], 7).tolist())
    res[Qp] = dict(beta=beta, near0=c0[:14], nearpi=cpi[:12], dirac=dirac, onsager_w=ons_w, onsager_theta=ons_t,
                   other_k=clusters(p2)[:10])
json.dump(res, open('<local-path>' % '_'.join(map(str, res)), 'w'), indent=1)
