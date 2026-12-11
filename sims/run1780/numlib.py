"""Run 1780: the numeric family-table functions (same as familyB.py), importable."""
import mpmath as mp
mp.mp.dps = 30
G = dict(Vus=0.225, Vcb=0.041, Vub=0.0037, J=3.0e-5)       # guide, from memory
GL = dict(s12=0.31, s23=0.55, s13=0.022)                    # PMNS sin^2, guide, from memory
KOIDE = (mp.sqrt(2), mp.mpf(2)/9)
QU = (mp.sqrt(mp.mpf('3.09')), mp.mpf('0.0745')); QD = (mp.sqrt(mp.mpf('2.39')), mp.mpf('0.110'))
NU = (mp.sqrt(2), mp.mpf('0.4783'))                          # dossier neutrino fit (guide)
SIDE_EDGE = {(1, 2): 0, (2, 3): 1, (1, 3): 2}               # side -> edge b = (b, b+1 mod 3), CRY-664 order
def Emp(i, j):
    m = mp.matrix(3, 3); m[i, j] = 1; return m
def table(Aa, dd, zeta, whole=False):
    """zeta[b]: amount on edge b. Hop weighting: the hop of event b is multiplied by zeta[b];
    whole weighting: the whole event (stay, hop and the third copy's identity) by zeta[b] (real)."""
    uu = mp.expjpi(dd/mp.pi); s = Aa/2; c = mp.sqrt(1 - s**2)
    M = mp.matrix(3, 3)
    for b in range(3):
        i, j = b, (b + 1) % 3; k = (b + 2) % 3
        hop = s*(mp.conj(uu)*zeta[b]*Emp(i, j) + uu*mp.conj(zeta[b])*Emp(j, i))
        if whole:
            h = mp.re(zeta[b])
            M += h*(c*(Emp(i, i) - Emp(j, j)) + Emp(k, k)) + hop
        else:
            M += c*(Emp(i, i) - Emp(j, j)) + Emp(k, k) + hop
    return M
def sides_to_edges(h):
    """h given on sides (12), (13), (23) -> list on edges 0, 1, 2."""
    e = [None]*3
    for sd, x in zip([(1, 2), (1, 3), (2, 3)], h): e[SIDE_EDGE[sd]] = x
    return e
def dag(M): return M.transpose_conj()
def left_basis(M):
    H = M*dag(M); Ev, U = mp.eighe(H)
    idx = sorted(range(3), key=lambda k: mp.re(Ev[k]))
    Us = mp.matrix(3, 3); sv = []
    for c, k in enumerate(idx):
        sv.append(mp.sqrt(abs(mp.re(Ev[k]))))
        for r in range(3): Us[r, c] = U[r, k]
    return Us, sv
def mixing(Mu, Md):
    Uu, su = left_basis(Mu); Ud, sd = left_basis(Md)
    V = dag(Uu)*Ud
    J = mp.im(V[0, 1]*V[1, 2]*mp.conj(V[0, 2])*mp.conj(V[1, 1]))
    return dict(Vus=abs(V[0, 1]), Vcb=abs(V[1, 2]), Vub=abs(V[0, 2]), J=J, su=su, sd=sd), V
def pmns(Me, Mn):
    Ue, se = left_basis(Me); Un, sn = left_basis(Mn)
    U = dag(Ue)*Un
    s13 = abs(U[0, 2])**2
    s12 = abs(U[0, 1])**2/(1 - s13); s23 = abs(U[1, 2])**2/(1 - s13)
    return dict(s12=s12, s23=s23, s13=s13, se=se, sn=sn)
def koideQ(sv):
    m = [x**2 for x in sv]; return sum(m)/sum(sv)**2
def score(r):
    return float(abs(mp.log(r['Vus']/G['Vus'])) + abs(mp.log(max(r['Vcb'], mp.mpf(10)**-12)/G['Vcb']))
                 + abs(mp.log(max(r['Vub'], mp.mpf(10)**-12)/G['Vub'])))
