"""C3. Aharonov-Bohm on the walk itself: V* in a plane (k_z = 0), periodic L x L half-step grid.
Phases e^{i Phi} on the +y links (X, Y0 -> Y0+1) for X1 <= X < X2: two flux tubes +-Phi (plaquettes at X1-1|X1 and X2-1|X2), no field elsewhere.
Tests: spectrum depends on Phi; 2 pi periodic; unchanged when the string is moved with the same end plaquettes (a gauge change)."""
import numpy as np, json
from lib91 import *
def U_real(L, ay):
    """ay[X, Y]: phase on +y link (X,Y)->(X,Y+1); x links free.  index = ((X*L)+Y)*... build via function on states"""
    n = L*L
    def F(a, blk):
        M = np.zeros((4*n, 4*n), complex)
        for X in range(L):
            for Y in range(L):
                i = X*L + Y
                if a == 0:
                    src_m = ((X-1) % L)*L + Y; src_p = ((X+1) % L)*L + Y
                    M[4*i:4*i+4, 4*src_m:4*src_m+4] += PiP[0]
                    M[4*i:4*i+4, 4*src_p:4*src_p+4] += PiM[0]
                elif a == 1:
                    sm = X*L + (Y-1) % L; sp = X*L + (Y+1) % L
                    M[4*i:4*i+4, 4*sm:4*sm+4] += PiP[1]*np.exp(1j*ay[X, (Y-1) % L])   # crossing link (Y-1 -> Y)
                    M[4*i:4*i+4, 4*sp:4*sp+4] += PiM[1]*np.exp(-1j*ay[X, Y])          # crossing link (Y -> Y+1) backwards
                else:
                    M[4*i:4*i+4, 4*i:4*i+4] += I4
        return M
    Fx, Fy, Fz = F(0, 0), F(1, 0), F(2, 0)
    A = Fz@Fy@Fx; B = Fx@Fy@Fz
    S = np.zeros((8*n, 8*n))
    for i in range(n):
        idx = list(range(4*i, 4*i+4)) + list(range(4*n+4*i, 4*n+4*i+4))
        S[np.ix_(idx, idx)] = S8
    D = np.zeros((8*n, 8*n), complex); D[:4*n, :4*n] = A; D[4*n:, 4*n:] = B
    R = np.zeros((8*n, 8*n)); R[:4*n, 4*n:] = np.eye(4*n); R[4*n:, :4*n] = np.eye(4*n)
    return R@D@S
def spec(U):
    return np.sort(np.angle(np.linalg.eigvals(U)))
def sdist(a, b):
    # Hausdorff distance between the two spectra as points on the unit circle
    za, zb = np.exp(1j*a), np.exp(1j*b)
    d = np.abs(za[:, None] - zb[None, :])
    return max(d.min(1).max(), d.min(0).max())
L = 12; Y0 = 3; X1, X2 = 3, 9
out = {}
def string(Phi, Y0=Y0, X1=X1, X2=X2):
    ay = np.zeros((L, L)); ay[X1:X2, Y0] = Phi; return ay
s0 = spec(U_real(L, string(0.0)))
for Phi in (0.5, np.pi/2, np.pi):
    s = spec(U_real(L, string(Phi)))
    s2pi = spec(U_real(L, string(Phi + 2*np.pi)))
    # same end plaquettes, string moved: the flux sits on the plaquettes between columns X1-1|X1 and X2-1|X2 at row Y0.
    # gauge change chi = Phi on the region X1 <= X < X2, Y0 < Y <= Y0 + 3 moves the string up by three rows, plus x-link phases on the sides
    # (we apply it directly to the operator: U' = G U G^dagger with G = e^{i chi} on every component)
    n = L*L; chi = np.zeros((L, L)); chi[X1:X2, Y0+1:Y0+4] = Phi
    G = np.diag(np.kron(np.exp(1j*chi.ravel()), np.ones(4)).tolist()*2)
    Ug = G@U_real(L, string(Phi))@G.conj().T
    out_g = spec(Ug)
    print(f'Phi={Phi:.4f}: max shift of the spectrum from Phi=0: {sdist(s, s0):.3e};  Phi vs Phi+2pi: {sdist(s, s2pi):.2e};  regauged (same holonomy): {sdist(s, out_g):.2e}')
    out[f'{Phi:.4f}'] = dict(shift=sdist(s, s0), period=sdist(s, s2pi), regauge=sdist(s, out_g))
# Phi -> -Phi
sp_ = spec(U_real(L, string(1.0))); sm_ = spec(U_real(L, string(-1.0)))
print('Phi=1 vs Phi=-1:', sdist(sp_, sm_)); out['plus_minus'] = sdist(sp_, sm_)
json.dump(out, open('<local-path>', 'w'), indent=1, default=float)
