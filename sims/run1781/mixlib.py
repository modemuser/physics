"""numpy copy of run 1780's numlib (table, mixing, pmns, koideQ); checked against numlib in mix.py."""
import numpy as np
G = dict(Vus=0.225, Vcb=0.041, Vub=0.0037, J=3.0e-5)      # guide, from memory
KOIDE = (np.sqrt(2), 2/9); QU = (np.sqrt(3.09), 0.0745); QD = (np.sqrt(2.39), 0.110); NU = (np.sqrt(2), 0.4783)
SIDE_EDGE = {(1, 2): 0, (2, 3): 1, (1, 3): 2}
def E(i, j):
    m = np.zeros((3, 3), complex); m[i, j] = 1; return m
def table(Aa, dd, zeta, whole=False):
    uu = np.exp(1j*dd); s = Aa/2; c = np.sqrt(1 - s**2); M = np.zeros((3, 3), complex)
    for b in range(3):
        i, j = b, (b+1) % 3; k = (b+2) % 3
        hop = s*(np.conj(uu)*zeta[b]*E(i, j) + uu*np.conj(zeta[b])*E(j, i))
        if whole: M += np.real(zeta[b])*(c*(E(i, i)-E(j, j)) + E(k, k)) + hop
        else: M += c*(E(i, i)-E(j, j)) + E(k, k) + hop
    return M
def sides_to_edges(h):
    e = [None]*3
    for sd, x in zip([(1, 2), (1, 3), (2, 3)], h): e[SIDE_EDGE[sd]] = x
    return e
def left_basis(M):
    H = M @ M.conj().T; ev, U = np.linalg.eigh(H); o = np.argsort(ev)
    return U[:, o], np.sqrt(np.abs(ev[o]))
def mixing(Mu, Md):
    Uu, su = left_basis(Mu); Ud, sd = left_basis(Md); V = Uu.conj().T @ Ud
    J = np.imag(V[0, 1]*V[1, 2]*np.conj(V[0, 2])*np.conj(V[1, 1]))
    return dict(Vus=abs(V[0, 1]), Vcb=abs(V[1, 2]), Vub=abs(V[0, 2]), J=J, su=su, sd=sd)
def pmns(Me, Mn):
    Ue, se = left_basis(Me); Un, sn = left_basis(Mn); U = Ue.conj().T @ Un
    s13 = abs(U[0, 2])**2
    return dict(s12=abs(U[0, 1])**2/(1-s13), s23=abs(U[1, 2])**2/(1-s13), s13=s13, se=se, sn=sn)
def koideQ(sv): return float(np.sum(sv**2)/np.sum(sv)**2)
def score(r):
    return float(abs(np.log(r['Vus']/G['Vus'])) + abs(np.log(max(r['Vcb'], 1e-12)/G['Vcb'])) + abs(np.log(max(r['Vub'], 1e-12)/G['Vub'])))
READINGS = ['A complex hop', 'B modulus hop', 'B modulus whole', 'C real hop', 'C real whole']
def reading(a, rd):
    a = np.asarray(a, complex)
    if rd.startswith('A'): return a/a.mean(), False
    if rd.startswith('B'): x = np.abs(a); return x/x.mean(), rd.endswith('whole')
    x = a.real; return x/x.mean(), rd.endswith('whole')
BASES = {'Koide both': (KOIDE, KOIDE), 'quark fits': (QU, QD)}
def ckm(au, ad, rd, base):
    hu, w = reading(au, rd); hd, _ = reading(ad, rd)
    bu, bd = BASES[base]
    return mixing(table(*bu, sides_to_edges(hu), w), table(*bd, sides_to_edges(hd), w)), hu, hd
