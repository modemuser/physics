import sys, json, math
sys.path.insert(0, "<local-path>")
from lib import *
exec(open("<local-path>").read().split("# PF vector of Cartan")[0].replace("print(","(lambda *a, **k: None)("))
Cm = sp.Matrix(C8)
x, y = sp.symbols("x y")
p = x**4 - 34*x**3 + 336*x**2 - 1294*x + 1711
print("charpoly of C^-1 G (1+g) shifted to g:", sp.expand(p.subs(x, y+1)))
q_toda = (y**4 - 30*y**3 + 240*y**2 - 720*y + 720)
print("equals Toda factor of CRY-568:", sp.expand(p.subs(x,y+1)-q_toda)==0)
# Toda M^2 = sum n_i alpha_i alpha_i^T over nine nodes (marks 1;2,3,4,6,5,4,3,2)  in Euclidean frame
marks = [2,3,4,6,5,4,3,2]
alph = [Ln.T @ np.array(s, dtype=float) for s in simple]
a0 = -sum(m*a for m,a in zip(marks, alph))
M2 = sum(m*np.outer(a,a) for m,a in zip(marks, alph)) + 1*np.outer(a0,a0)
lam_toda = np.sort(np.linalg.eigvalsh(M2))
print("Toda M^2 eigenvalues", lam_toda)
# pocket M: sum over theta orbit rho rho^T
TH = tuple(e8.THETA)
orb_th = [o for o in orbits if TH in set(o)][0]
Mp = sum(np.outer(Xe[r], Xe[r]) for r in orb_th)
print("pocket M eigenvalues", np.sort(np.linalg.eigvalsh(Mp)))
# is it T-average of Toda M^2 ?
Tav = sum(np.linalg.matrix_power(Ce,k) @ M2 @ np.linalg.matrix_power(Ce,-k) for k in range(30))/30
print("T-average of Toda M^2 eigenvalues", np.sort(np.linalg.eigvalsh(Tav)), " equals pocket M?", np.allclose(Tav, Mp))
# Galois: R_{4,j}^2*15 vs 60 PF_a^2 of nodes (4,2,1,7)
pfv = np.array(json.load(open("<local-path>"))["pf"])
lam_a = 60*pfv**2
print("60 PF_a^2 by node:", dict(zip(range(1,9), np.round(lam_a,4))))
gj = {m: 15*np.linalg.norm(planes[m] @ Xe[TH])**2 for m in planes}
print("g_j = 15|theta_j|^2 :", {m: round(v,6) for m,v in gj.items()})
print("theta orbit contains simple root of node:", [a+1 for a in range(8) if orb_of[simple[a]]==orb_of[TH]])
# decomposition of the E38 gap by planes
MATTER = [r for r in RO if COPY.get(r) in LAB]
isq = lambda r: MEMBER(r) in ("u","d","u^c","d^c")
w = {m: {r: np.linalg.norm(planes[m] @ Xe[r])**2 for r in MATTER} for m in planes}
for name, sel in (("quark", [r for r in MATTER if isq(r)]), ("lepton", [r for r in MATTER if not isq(r)])):
    pass
d = {m: np.mean([w[m][r] for r in MATTER if isq(r)]) - np.mean([w[m][r] for r in MATTER if not isq(r)]) for m in planes}
print("d_j = <w_j>_q - <w_j>_l :", d, " sum", sum(d.values()))
gap = sum(d[m]/(1+gj[m]) for m in planes); print("gap = sum d_j/(1+g_j) =", gap, " 72/1711 =", 72/1711)
for cp in range(4):
    dq = {m: np.mean([w[m][r] for r in MATTER if isq(r) and LAB.index(COPY[r])==cp]) - np.mean([w[m][r] for r in MATTER if (not isq(r)) and LAB.index(COPY[r])==cp]) for m in planes}
    print("  copy", cp+1, [round(v,6) for v in dq.values()])
# is d_j proportional to something: ratios d_j/g_j, d_j*(1+g_j)
print("d_j/g_j", {m: d[m]/gj[m] for m in planes}, "d_j/(g_j)^2", {m: d[m]/gj[m]**2 for m in planes})
# express d_j in terms of colour and hub-axis plane weights: d_j = (1/3) |Pi_j colour|^2_trace - (2/3) |Pi_j u_hub|^2
u_hub = np.array([2/3,1,4/3,2,1,0,0,0]); xh = Ln.T @ u_hub; xh = xh/np.linalg.norm(xh)
e1 = Ln.T @ simple[0].__class__([1,0,0,0,0,0,0,0]) if False else Ln.T @ np.array([1,0,0,0,0,0,0,0.]); e3 = Ln.T @ np.array([0,0,1,0,0,0,0,0.])
Xcol = np.stack([e1,e3],1); Q,_ = np.linalg.qr(Xcol)
for m in planes:
    Pm = planes[m]
    colw = np.linalg.norm(Pm @ Q)**2        # trace of colour projector inside plane m
    hubw = np.linalg.norm(Pm @ xh)**2
    print("  plane", m, "colour trace", round(colw,6), "hub weight", round(hubw,6), "(1/3) col - (2/3) hub =", round(colw/3-2*hubw/3,6), "d_j", round(d[m],6))
# average relative weights: total quark/lepton weights per plane
for m in planes:
    print("  plane", m, "mean w quark", np.mean([w[m][r] for r in MATTER if isq(r)]), "lepton", np.mean([w[m][r] for r in MATTER if not isq(r)]))
