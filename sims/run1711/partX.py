import sys; sys.path.insert(0, "<local-path>")
from lib import *
def mir(i):
    M = sp.eye(8)
    for j in range(8): M[i, j] -= C[i, j]
    return M
Fm = sp.eye(8)
for k in (2, 3, 5, 7): Fm = mir(k - 1) * Fm
Gm = sp.eye(8)
for k in (1, 4, 6, 8): Gm = mir(k - 1) * Gm
c = Gm * Fm
print("EXACT: G c G = c^-1:", Gm * c * Gm == c.inv(), "  F c F = c^-1:", Fm * c * Fm == c.inv())
for n in RUNGS:
    print("rung", n, "exact G O G = O:", Gm * O[n] * Gm == O[n], "  F O F = O:", Fm * O[n] * Fm == O[n])
# max imaginary part of eigenvalues of Pi_a Pi_b Pi_c
import itertools
Pi = {n: proj(O[n])[0] for n in RUNGS}
mx = 0
for a, b, d in itertools.combinations(RUNGS, 3):
    for perm in itertools.permutations((a, b, d)):
        ev = np.linalg.eigvals(np.array((Pi[perm[0]] * Pi[perm[1]] * Pi[perm[2]]).tolist(), dtype=float))
        mx = max(mx, max(abs(ev.imag)))
print("max |Im eig| over all 60 ordered triples of Pi products:", mx)
# E per plane: M_a eigenvalues on each Coxeter plane via projector onto plane
Cn = np.array(C.tolist(), dtype=float); Lt = np.linalg.cholesky(Cn).T; Lti = np.linalg.inv(Lt)
cn = Lt @ np.array(c.tolist(), dtype=float) @ Lti
ev, evec = np.linalg.eig(cn)
def Mnum(a):
    r = e(a); M = sp.zeros(8, 8); v = r
    for k in range(30):
        M += v * v.T; v = c * v
    return Lt @ np.array((M * C).tolist(), dtype=float) @ Lti
for m in (1, 7, 11, 13):
    k = int(np.argmin(abs(ev - np.exp(2j * np.pi * m / 30)))); v = evec[:, k] / np.linalg.norm(evec[:, k])
    row = []
    for a in (4, 2, 1, 7, 8, 6, 3, 5):
        row.append(round(float((v.conj() @ Mnum(a) @ v).real), 6))
    print("plane m=%d  g(node a) for a=4,2,1,7,8,6,3,5:" % m, row)
phi = (1 + 5 ** .5) / 2
print("phi^2 =", phi ** 2, " 1/phi^2 =", phi ** -2)
