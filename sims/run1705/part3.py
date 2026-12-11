import sys, json, math
sys.path.insert(0, "<local-path>")
from lib import *
from collections import Counter, defaultdict
np.set_printoptions(precision=6, suppress=True, linewidth=160)
C = np.array(C8, dtype=float)
Cm = sp.Matrix(C8)
Fm, Gm, T8 = bip(C8)
c = sp.Matrix(T8)                       # acts on simple-root coordinate columns
Ln = np.linalg.cholesky(C)              # C = L L^T ; x = L^T r
cf = np.array(c.tolist(), dtype=float)
Ce = Ln.T @ cf @ np.linalg.inv(Ln.T)    # c in orthonormal frame
ev, evec = np.linalg.eig(Ce)
ang = np.angle(ev)/(2*np.pi)*30
print("c angles in units of 2pi/30:", np.sort(np.round(ang,6)))
# planes: for m in {1,7,11,13}: real plane spanned by Re, Im of eigenvector with eigenvalue exp(2 pi i m/30)
planes = {}
for m in (1,7,11,13):
    k = int(np.argmin(abs(ev - np.exp(2j*np.pi*m/30))))
    v = evec[:,k]; v = v/np.linalg.norm(v)
    a = v.real; b = v.imag
    # orthonormalise
    a = a/np.linalg.norm(a); b = b - (a@b)*a; b = b/np.linalg.norm(b)
    planes[m] = np.stack([a,b])         # 2 x 8
# check completeness
Pall = sum(p.T@p for p in planes.values()); print("planes complete", np.allclose(Pall, np.eye(8)))
# orbits
ROOTS = RO
Xe = {r: Ln.T @ np.array(r, dtype=float) for r in ROOTS}
orbits = []; seen = set()
for r in ROOTS:
    if r in seen: continue
    o = []; v = sp.Matrix(list(r))
    for k in range(30):
        t = tuple(int(x) for x in v); o.append(t); seen.add(t); v = c*v
    orbits.append(o)
assert len(orbits) == 8 and all(len(set(o))==30 for o in orbits)
# which simple root is in which orbit
simple = [tuple(1 if i==j else 0 for i in range(8)) for j in range(8)]
orb_of = {}
for i,o in enumerate(orbits):
    for r in o: orb_of[r] = i
node_orbit = [orb_of[s] for s in simple]
print("orbit index of simple roots 1..8:", node_orbit, " theta orbit:", orb_of[tuple(e8.THETA)])
# radii in each plane: the projection of an orbit is a regular 30-gon: check
rad = {}
for m, P in planes.items():
    rad[m] = []
    for o in orbits:
        pts = np.array([P @ Xe[r] for r in o])
        rr = np.linalg.norm(pts, axis=1)
        rad[m].append((rr.min(), rr.max()))
        assert rr.max()-rr.min() < 1e-9, (m, rr.min(), rr.max())
print("all orbits project to regular polygons (constant radius) in each plane: yes")
# PF vector of Cartan
w, V = np.linalg.eigh(C)
pf = np.abs(V[:,0]); 
print("Cartan eigenvalues", w, " 4 sin^2(pi m/60) m=1,7,11,13,17,19,23,29:", [4*math.sin(math.pi*m/60)**2 for m in (1,7,11,13,17,19,23,29)])
print("PF vector (node order)", pf/pf.min())
R1 = np.array([rad[1][node_orbit[a]][0] for a in range(8)])
print("radii plane m=1 by node orbit / min:", R1/R1.min())
print("PF/min                             :", pf/pf.min())
print("ratio R1/PF (should be constant):", R1/pf)
# Zamolodchikov ratios
zam = np.array([1, 1.618034, 1.989044, 2.404867, 2.956295, 3.218340, 3.891157, 4.783386])
print("sorted R1/min:", np.sort(R1/R1.min()))
# other planes: absolute values of Galois conjugates?  compare sets of radii
for m in (7,11,13):
    Rm = np.array([rad[m][node_orbit[a]][0] for a in range(8)])
    print("plane", m, "radii / sqrt-of-sum-squares-normalised:", Rm, " eigenvector of C check:", np.allclose(C@ (Rm), 0) )
# sum of squares of radii per plane: orbit radius squared sum; each root has |r|^2=2 -> sum over planes R_j^2 = 2
tot = sum(np.array([rad[m][a][0] for a in range(8)])**2 for m in planes)
print("sum_j R_{a,j}^2 =", tot)
# eigenvector relation: vector (R_{a,m})_a with sign? Cartan eigenvector with eigenvalue 4 sin^2(pi m/60)
for m in (1,7,11,13):
    Rm = np.array([rad[m][node_orbit[a]][0] for a in range(8)])
    # compute signed version via projection of simple root a onto the plane as complex number
    P = planes[m]
    z = np.array([ (P@Xe[simple[a]])[0] + 1j*(P@Xe[simple[a]])[1] for a in range(8)])
    # phases
    q = z/ np.exp(1j*np.angle(z[0]))
    lam = 4*math.sin(math.pi*m/60)**2
    ok = np.allclose(C@ q.real, lam*q.real) or None
    print("m",m,"projections of simple roots as complex numbers: abs", np.abs(z), " phases/(2pi/60)", np.angle(z)/(2*np.pi/60))
json.dump({"node_orbit": node_orbit, "theta_orbit": orb_of[tuple(e8.THETA)], "R1": R1.tolist(), "pf": pf.tolist(),
           "R_planes": {str(m): [rad[m][node_orbit[a]][0] for a in range(8)] for m in planes}}, open("<local-path>","w"), indent=1)
