"""Run 1782 numerics (numpy). Tables in run 1780/1781's convention (mixlib), checked against it in checks.py.
Hop weighting: M = 1 + Z + Z^dagger with z_b = s conj(u) h_b on edge b = (b, b+1); sides (12),(13),(23) = edges 0, 2, 1.
Masses = squares of eigenvalues; V = U_u^dagger U_d (left bases sorted by mass)."""
import numpy as np

# ---------------- targets (guide, from memory; quark ratios = run 1780's quark fits unperturbed)
MQ = dict(u=1.375e-5, c=7.401e-3, d=1.115e-3, s=2.228e-2)
SIGQ = dict(u=0.2, c=0.05, d=0.1, s=0.08)                      # log tolerances, about one sigma (memory)
CKM = dict(Vus=0.225, Vcb=0.041, Vub=0.0037, J=3.0e-5)
SIGV = dict(Vus=0.005, Vcb=0.03, Vub=0.05, J=0.05)
KOIDE = (np.sqrt(2), 2/9); QU = (np.sqrt(3.09), 0.0745); QD = (np.sqrt(2.39), 0.110); NU = (np.sqrt(2), 0.4783)
PMNS = dict(s12=0.31, s23=0.55, s13=0.022)
SIGL = 1e-4

EDGE_OF_SIDE = {(1, 2): 0, (2, 3): 1, (1, 3): 2}
SIDES = [(1, 2), (1, 3), (2, 3)]
def sides_to_edges(x):
    e = [None]*3
    for sd, v in zip(SIDES, x): e[EDGE_OF_SIDE[sd]] = v
    return np.array(e)
def edges_to_sides(e): return np.array([e[EDGE_OF_SIDE[sd]] for sd in SIDES])
F_U = sides_to_edges([1, 0, -1]); F_D = sides_to_edges([3, 2, 1])     # frames a day on edges

def Mz(z):
    """hop table from the three complex hops z_b on edges."""
    M = np.eye(3, dtype=complex)
    for b in range(3):
        M[b, (b+1) % 3] += z[b]; M[(b+1) % 3, b] += np.conj(z[b])
    return M
def zhop(A, d, h):
    return (A/2)*np.exp(-1j*d)*np.asarray(h, complex)
def Mwhole(A, d, h):
    s = A/2; c = np.sqrt(max(1 - s*s, 0.0)); uu = np.exp(1j*d); M = np.zeros((3, 3), complex)
    for b in range(3):
        i, j, k = b, (b+1) % 3, (b+2) % 3
        M[i, i] += h[b]*c; M[j, j] -= h[b]*c; M[k, k] += h[b]
        M[i, j] += s*np.conj(uu)*h[b]; M[j, i] += s*uu*h[b]
    return M
def lb(M):
    ev, U = np.linalg.eigh(M @ M.conj().T); o = np.argsort(ev)
    return U[:, o], np.abs(ev[o])          # masses (squares of eigenvalues), ascending
def ratios(m): return m[0]/m[2], m[1]/m[2]
def mix(Mu, Md):
    Uu, mu = lb(Mu); Ud, md = lb(Md); V = Uu.conj().T @ Ud
    J = np.imag(V[0, 1]*V[1, 2]*np.conj(V[0, 2])*np.conj(V[1, 1]))
    return dict(Vus=abs(V[0, 1]), Vcb=abs(V[1, 2]), Vub=abs(V[0, 2]), J=J, mu=mu, md=md, V=V)
def pmns(Me, Mn):
    Ue, me = lb(Me); Un, mn = lb(Mn); U = Ue.conj().T @ Un
    s13 = abs(U[0, 2])**2
    return dict(s12=abs(U[0, 1])**2/(1-s13), s23=abs(U[1, 2])**2/(1-s13), s13=s13, me=me, mn=mn)
def koideQ(m):
    r = np.sqrt(m); return float(np.sum(m)/np.sum(r)**2)
def SR(z): return float(np.sum(np.abs(z)**2)), float(np.real(z[0]*z[1]*z[2]))

def quark_res(r, jsign=+1):
    """log residuals divided by tolerances: 4 masses, 3 angles, J (J sign: +1 or the conjugate convention)."""
    ru = ratios(r['mu']); rd = ratios(r['md'])
    out = [np.log(ru[0]/MQ['u'])/SIGQ['u'], np.log(ru[1]/MQ['c'])/SIGQ['c'],
           np.log(rd[0]/MQ['d'])/SIGQ['d'], np.log(rd[1]/MQ['s'])/SIGQ['s'],
           np.log(r['Vus']/CKM['Vus'])/SIGV['Vus'], np.log(max(r['Vcb'], 1e-15)/CKM['Vcb'])/SIGV['Vcb'],
           np.log(max(r['Vub'], 1e-15)/CKM['Vub'])/SIGV['Vub'], (jsign*r['J'] - CKM['J'])/CKM['J']/SIGV['J']]
    return np.array(out)
def summary(r):
    ru = ratios(r['mu']); rd = ratios(r['md'])
    return (f"m_u/m_t {ru[0]:.4g} m_c/m_t {ru[1]:.4g} m_d/m_b {rd[0]:.4g} m_s/m_b {rd[1]:.4g} | "
            f"|V| {r['Vus']:.4f} {r['Vcb']:.4f} {r['Vub']:.5f} J {r['J']:+.3e}")

# lepton bases
Z_E0 = zhop(*KOIDE, [1, 1, 1]); Z_N0 = zhop(*NU, [1, 1, 1])
S_E0, R_E0 = SR(Z_E0); S_N0, R_N0 = SR(Z_N0)
ME0 = lb(Mz(Z_E0))[1]; MN0 = lb(Mz(Z_N0))[1]
def lepton_res(me):
    re = ratios(me); r0 = ratios(ME0)
    return np.array([np.log(re[0]/r0[0]), np.log(re[1]/r0[1])])/SIGL
