"""Run 1313: departures of the net's dispersion from Lorentz form. One round, no chasing.
Exact phases by arccos; expansions from TopDown/Quantum/LorentzOnNet.lean (proven) and by sympy for the next orders."""
import json, numpy as np, sympy as sp
rng = np.random.default_rng(1313)  # fixed seed for the 'generic' direction only

def ccc(p): return np.prod(np.cos(p))
def sss(p): return np.prod(np.sin(p))
def omega(p): return float(np.arccos(ccc(p)))              # field: cos w = ccc
def Elight(p): return float(np.arccos(ccc(p) + sss(p)))     # massless walk: cos E = r
def K2(p): return float(np.sum(p**2))
def Q4(p): return float(p[0]**2*p[1]**2 + p[0]**2*p[2]**2 + p[1]**2*p[2]**2)
def xyz(p): return float(np.prod(p))

dirs = {"axis": np.array([1.,0,0]), "face diagonal": np.array([1.,1,0])/np.sqrt(2),
        "body diagonal": np.array([1.,1,1])/np.sqrt(3), "body diagonal (minus)": -np.array([1.,1,1])/np.sqrt(3)}
g = rng.normal(size=3); g = np.abs(g)/np.linalg.norm(g); dirs["generic"] = g
ks = [0.4, 0.2, 0.1, 0.05, 0.025]
out = {"directions": {n: d.tolist() for n, d in dirs.items()}, "rows": []}
print("direction, k, w^2/k^2-1, theory -Q4/(3k^2), resid/k^6 | E^2/k^2-1, theory -(2xyz+Q4/3)/k^2, resid/k^5 | (E^2-w^2)/(-2xyz)")
for n, d in dirs.items():
    for k in ks:
        p = k*d; k2 = K2(p)
        w2 = omega(p)**2; E2 = Elight(p)**2
        tw = k2 - Q4(p)/3; tE = k2 - 2*xyz(p) - Q4(p)/3
        row = {"dir": n, "k": k, "w2_rel": w2/k2-1, "w2_theory": -Q4(p)/(3*k2), "w2_resid_over_k6": (w2-tw)/k**6,
               "E2_rel": E2/k2-1, "E2_theory": -(2*xyz(p)+Q4(p)/3)/k2, "E2_resid_over_k5": (E2-tE)/k**5,
               "diff_over_minus2xyz": ((E2-w2)/(-2*xyz(p))) if abs(xyz(p)) > 1e-14 else None}
        out["rows"].append(row)
        print(f"{n:22s} {k:6.3f} {row['w2_rel']:+.3e} {row['w2_theory']:+.3e} {row['w2_resid_over_k6']:+.3f} | "
              f"{row['E2_rel']:+.3e} {row['E2_theory']:+.3e} {row['E2_resid_over_k5']:+.3f} | {row['diff_over_minus2xyz']}")

# group speed |grad omega| by central differences, Euclid norm; plus phase speed
def grad(f, p, h=1e-6):
    return np.array([(f(p+h*e)-f(p-h*e))/(2*h) for e in np.eye(3)])
print("\ngroup speed |grad w| (field), phase speed w/k; theory axis 1, body diagonal 1 - k^2/6 (group), 1 - k^2/18 (phase)")
out["speeds"] = []
for n in ["axis", "face diagonal", "body diagonal"]:
    for k in [0.4, 0.2, 0.1]:
        p = k*dirs[n]; gv = np.linalg.norm(grad(omega, p)); ph = omega(p)/k
        out["speeds"].append({"dir": n, "k": k, "group": gv, "phase": ph})
        print(f"{n:15s} k={k:5.2f} group={gv:.8f} (1-g)/k^2={(1-gv)/k**2:.5f}  phase={ph:.8f} (1-ph)/k^2={(1-ph)/k**2:.5f}")

# handed part: E(p) against E(-p) for the massless walk, body diagonal
print("\nE(p) - E(-p) for the massless walk (field has none)")
out["handed"] = []
for n in ["axis", "face diagonal", "body diagonal", "generic"]:
    for k in [0.2, 0.1]:
        p = k*dirs[n]; dE = Elight(p)-Elight(-p); dw = omega(p)-omega(-p)
        out["handed"].append({"dir": n, "k": k, "dE": dE, "dw": dw, "-2xyz/k": -2*xyz(p)/k})
        print(f"{n:15s} k={k:4.2f} E(p)-E(-p)={dE:+.3e}  w(p)-w(-p)={dw:+.1e}   -2xyz/k={-2*xyz(p)/k:+.3e}")

# massive body: sin^2 E - sin^2 mu = cos^2 mu (1 - r^2), exact; E^2 - mu^2 - k^2 against by-hand terms
print("\nmassive body (mu=0.3), body diagonal and axis: E^2 - mu^2 - k^2 vs by-hand  -2xyz - Q4/3 - mu^2 k^2/3")
out["massive"] = []
mu = 0.3
for n in ["axis", "body diagonal"]:
    for k in [0.1, 0.05]:
        p = k*dirs[n]; r = ccc(p)+sss(p)
        sE2 = np.sin(mu)**2 + np.cos(mu)**2*(1-r**2); E = np.arcsin(np.sqrt(sE2))
        lhs = E**2-mu**2-k**2; byhand = -2*xyz(p)-Q4(p)/3-mu**2*k**2/3
        out["massive"].append({"dir": n, "k": k, "lhs": lhs, "byhand": byhand})
        print(f"{n:15s} k={k:5.2f} {lhs:+.4e} {byhand:+.4e}  ratio {lhs/byhand:.4f}")

# series by sympy: next orders of D = 1 - r^2 and of omega^2 in a scaling variable t (p = t*(x,y,z))
t, x, y, z = sp.symbols('t x y z')
X, Y, Z = t*x, t*y, t*z
r = sp.cos(X)*sp.cos(Y)*sp.cos(Z) + sp.sin(X)*sp.sin(Y)*sp.sin(Z)
D = sp.series(1 - r**2, t, 0, 7).removeO()
F = sp.series(1 - sp.cos(X)*sp.cos(Y)*sp.cos(Z), t, 0, 7).removeO()
print("\nsympy series 1-r^2 by order in t:")
Dser = {}
for o in range(2, 7):
    c = sp.factor(sp.expand(D).coeff(t, o)); Dser[o] = str(c); print(" t^%d:" % o, c)
Fser = {o: str(sp.factor(sp.expand(F).coeff(t, o))) for o in (2, 4, 6)}
print("series 1-ccc: ", Fser)
# omega^2 and E^2 massless from G: y = E^2 solves cos(E)=1-G ; series via arccos
G = sp.symbols('G'); Ex = sp.series(sp.acos(1 - G)**2, G, 0, 5).removeO()
print("E^2 as a series in G = 1-cos E:", sp.expand(Ex))
w2 = sp.series(sp.expand(Ex).subs(G, F), t, 0, 7).removeO()
E2l = sp.series(sp.expand(Ex).subs(G, F - sp.series(sp.sin(X)*sp.sin(Y)*sp.sin(Z), t, 0, 7).removeO()), t, 0, 7).removeO()
omega_ser = {o: str(sp.factor(sp.expand(w2).coeff(t, o))) for o in range(2, 7)}
E2_ser = {o: str(sp.factor(sp.expand(E2l).coeff(t, o))) for o in range(2, 7)}
print("omega^2 series:", omega_ser); print("E^2 (massless) series:", E2_ser)
out["sympy"] = {"D": Dser, "F": Fser, "omega2": omega_ser, "E2_massless": E2_ser}
json.dump(out, open("<local-path>", "w"), indent=1)
