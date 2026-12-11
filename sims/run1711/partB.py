import sys; sys.path.insert(0, "<local-path>")
from lib import *
from fractions import Fraction
out = {}
Cn = np.array(C.tolist(), dtype=float)
L = np.linalg.cholesky(Cn)            # C = L L^T ; orthonormal coords x' = L^T x
Lt = L.T; Lti = np.linalg.inv(Lt)
def orth(M):  # operator on coordinates -> orthonormal frame
    return Lt @ np.array(M.tolist(), dtype=float) @ Lti
# E8 tick c (bipartite Coxeter) in simple-root coordinates
def mir(i):
    M = sp.eye(8)
    for j in range(8): M[i, j] -= C[i, j]
    return M
Fm = sp.eye(8)
for k in (2, 3, 5, 7): Fm = mir(k - 1) * Fm
Gm = sp.eye(8)
for k in (1, 4, 6, 8): Gm = mir(k - 1) * Gm
T8 = Gm * Fm
c = orth(sp.Matrix(T8))
ev, evec = np.linalg.eig(c)
J = np.zeros((8, 8)); 
for m in (1, 7, 11, 13):
    mu = 2 * np.pi * m / 30
    k = int(np.argmin(abs(ev - np.exp(1j * mu))))
    v = evec[:, k]; v = v / np.linalg.norm(v)
    a = v.real / np.linalg.norm(v.real); b = v.imag - (a @ v.imag) * a; b = b / np.linalg.norm(b)
    Pm = np.outer(a, a) + np.outer(b, b)
    J += (c - np.cos(mu) * np.eye(8)) @ Pm / np.sin(mu)
print("J^2=-1:", np.allclose(J @ J, -np.eye(8)), " J commutes with c:", np.allclose(J @ c, c @ J), " J orthogonal:", np.allclose(J.T, -J))
On = {n: orth(O[n]) for n in RUNGS}
Pin = {}; Pis = {}
for n in RUNGS:
    Pe, r = proj(O[n]); Pis[n] = Pe; Pin[n] = orth(Pe)
out["J_commutes"] = {}
for n in RUNGS:
    out["J_commutes"][n] = float(np.linalg.norm(On[n] @ J - J @ On[n]))
    print("rung", n, "|[O,J]| =", out["J_commutes"][n], " |[O,c]| =", np.linalg.norm(On[n] @ c - c @ On[n]), " |[Pi,J]|", np.linalg.norm(Pin[n] @ J - J @ Pin[n]))
def H(A): return (A - J @ A @ J) / 2
def trC(X): return (np.trace(X) - 1j * np.trace(J @ X)) / 2
def ph(z):
    return float(np.angle(z))
targets = {"2/9 rad": 2 / 9, "2/9 turn": 4 * np.pi / 9}
def pi_ratio(phi, qmax=12, tol=1e-9):
    for q in range(1, qmax + 1):
        for p in range(-q, q + 1):
            if math.gcd(abs(p), q) == 1 and abs(phi - np.pi * p / q) < tol: return (p, q)
    return None
for a, b, d in itertools.combinations(RUNGS, 3):
    key = "%d,%d,%d" % (a, b, d)
    r = {}
    PP = Pin[a] @ Pin[b] @ Pin[d]
    # on im Pi_a: restrict: eigenvalues of Pi_a Pi_b Pi_c (nonzero)
    w = np.linalg.eigvals(PP)
    w = sorted([z for z in w if abs(z) > 1e-10], key=lambda z: (-abs(z), np.angle(z)))
    r["B1_eigs_mod_phase"] = [(float(abs(z)), float(np.angle(z))) for z in w]
    r["B2_tr_O"] = float(np.trace(On[a] @ On[b] @ On[d])); r["B2_tr_Pi"] = float(np.trace(PP))
    zO = trC(H(On[a]) @ H(On[b]) @ H(On[d])); zP = trC(H(Pin[a]) @ H(Pin[b]) @ H(Pin[d]))
    r["B3_z_O"] = [float(zO.real), float(zO.imag), ph(zO)]; r["B4_z_Pi"] = [float(zP.real), float(zP.imag), ph(zP)]
    r["B3_phase_over_pi"] = ph(zO) / np.pi; r["B4_phase_over_pi"] = ph(zP) / np.pi
    r["B3_pi_ratio"] = pi_ratio(ph(zO)); r["B4_pi_ratio"] = pi_ratio(ph(zP))
    allph = [abs(np.angle(z)) for z in w if abs(np.angle(z)) > 1e-9] + [abs(ph(zO)), abs(ph(zP))]
    r["hits_2/9"] = [(x, t) for x in allph for t, tv in targets.items() if abs(x - tv) < 1e-4]
    out[key] = r
    print(key, "B1:", [(round(m, 5), round(p, 6)) for m, p in r["B1_eigs_mod_phase"]], "| B2", round(r["B2_tr_O"], 6), round(r["B2_tr_Pi"], 6))
    print("     B3 z_O", [round(v, 6) for v in r["B3_z_O"]], "ratio", r["B3_pi_ratio"], "| B4 z_Pi", [round(v, 6) for v in r["B4_z_Pi"]], r["B4_pi_ratio"], "hits", r["hits_2/9"])
json.dump(out, open("<local-path>", "w"), indent=1, default=str)
# DEBUG-1: is Im z identically zero for random symmetric matrices? (control)
rng = np.random.default_rng(1)
def rs(): 
    A = rng.normal(size=(8, 8)); return (A + A.T) / 2
A, B, D = rs(), rs(), rs()
print("control random sym: z =", trC(H(A) @ H(B) @ H(D)))
# is H_a itself nonzero and is its antisym part b nonzero?
for n in RUNGS:
    h = H(On[n]); print("rung", n, "|H|", np.linalg.norm(h), "|tr(J H H')|:", abs(trC(H(On[n]) @ H(On[9 if n != 9 else 13]) @ H(On[38 if n != 38 else 25]))))
# Im tr_C of a pair-with-J: tr(J Ha Hb)
print("tr(J Ha Hb) 9,13:", np.trace(J @ H(On[9]) @ H(On[13])))
# the products with J inserted: tr(J Pa Pb Pc)
for a, b, d in [(9, 13, 18), (13, 25, 38), (18, 25, 38)]:
    print(a, b, d, "tr(J Pa Pb Pc) =", np.trace(J @ Pin[a] @ Pin[b] @ Pin[d]), " tr(J Oa Ob Oc)=", np.trace(J @ On[a] @ On[b] @ On[d]))
# DEBUG-2: an involution reversing J that commutes with all O?
F8 = orth(Fm); G8 = orth(Gm)
print("F8 J F8 = -J:", np.allclose(F8 @ J @ F8, -J), "  G8 J G8 = -J:", np.allclose(G8 @ J @ G8, -J))
for n in RUNGS:
    print("rung", n, "|F8 O F8 - O| =", np.linalg.norm(F8 @ On[n] @ F8 - On[n]), "|G8 O G8 - O| =", np.linalg.norm(G8 @ On[n] @ G8 - On[n]))
