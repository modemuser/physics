"""run 1707 part A2: Coxeter-plane radii. Kostant: the orbit of node a projects to the first Coxeter plane at radius PF_a (unit PF, up to one common factor).
Test (floating point): (1) orbit radius = common * PF_a for every node a; (2) |pi(theta)| = max over all roots; (3) |pi(theta)|^2 formula."""
import sys; sys.path.insert(0, "<local-path>")
from partA import *
def plane(name, swap=False):
    n, edges = diagram(name); C = cartan(edges, n); R = roots_of(C); F, G = bipartition(n, edges)
    if swap: F, G = G, F
    def refl(i):
        M = np.eye(n)
        M[i, :] -= np.array(C[i], dtype=float); return M    # acts on coefficient columns
    cF = np.eye(n)
    for i in F: cF = refl(i) @ cF
    cG = np.eye(n)
    for i in G: cG = refl(i) @ cG
    c = cG @ cF
    L = np.linalg.cholesky(np.array(C, dtype=float))
    X = lambda r: L.T @ np.array(r, dtype=float)
    Ce = L.T @ c @ np.linalg.inv(L.T)
    ev, V = np.linalg.eig(Ce)
    h = round(2*np.pi/ min(abs(np.angle(ev[abs(np.angle(ev))>1e-9]))))
    k = int(np.argmin(abs(ev - np.exp(2j*np.pi/h)))); w = V[:, k]
    z = lambda r: np.vdot(w/np.linalg.norm(w), X(r)) * 1.0
    return n, C, R, z, h
for nm in ["A3","A5","A7","D4","D5","D6","D7","D8","E6","E7","E8"]:
    n, C, R, z, h = plane(nm)
    wv, Vv = np.linalg.eigh(np.array(C, dtype=float)); pf = np.abs(Vv[:, 0])
    simple = [tuple(int(i == j) for i in range(n)) for j in range(n)]
    rs = np.array([abs(z(s)) for s in simple]); ratio = rs/pf
    theta = max((r for r in R if all(x >= 0 for x in r)), key=sum)
    allr = np.array([abs(z(r)) for r in R]); zt = abs(z(theta))
    # phases of simple roots
    ph = np.angle([z(s) for s in simple])
    print(nm, "h", h, "radius/PF const:", np.ptp(ratio) < 1e-9, round(ratio[0], 6), "| |z(theta)| = max radius over all roots:", abs(zt-allr.max()) < 1e-9,
          "| max/PF_max", round(zt/pf.max(), 6), "| phase spread of positive simple roots (units pi/h):", np.round((ph-ph[0])/(np.pi/h), 3).tolist())
