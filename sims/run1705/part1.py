"""run 1705 part 1: quark-lepton gap, exact formula, S blocks, copy means. Writes part1.json"""
import sys, json
sys.path.insert(0, "<local-path>")
from lib import *
Cm8 = sp.Matrix(C8); Cinv = Cm8.inv()
MATTER = [r for r in RO if COPY.get(r) in LAB]
ci = lambda r: LAB.index(COPY[r])
isq = lambda r: MEMBER(r) in ("u","d","u^c","d^c")
e = lambda i: sp.Matrix([1 if k==i-1 else 0 for k in range(8)])
nm = lambda v: (v.T*Cm8*v)[0,0]
ip = lambda a,b: (a.T*Cm8*b)[0,0]
# frame: colour plane (e1,e3), weak e2, hub axis w, T3R-like axis z (rest of span e1..e5), A3: e7,e8,theta
w = sp.Matrix([sp.Rational(2,3),1,sp.Rational(4,3),2,1,0,0,0])
TH = sp.Matrix(list(e8.THETA))
X5 = [e(i) for i in range(1,6)]
# z: in span(e1..e5), orthogonal to e1,e2,e3,w
a = sp.symbols("a1:6"); zc = sum((a[i]*X5[i] for i in range(5)), sp.zeros(8,1))
sol = sp.solve([ip(zc,e(1)), ip(zc,e(2)), ip(zc,e(3)), ip(zc,w)], a[:4], dict=True)[0]
zc = zc.subs(sol).subs(a[4], 1)
z = sp.simplify(zc)
frame = {"c1(e1)": e(1), "c2(e3)": e(3), "weak(e2)": e(2), "hub(w)": w, "z": z, "f1(e7)": e(7), "f2(e8)": e(8), "f3(theta)": TH}
names = list(frame)
# orthogonality check of blocks: colour plane vs rest
print("z", list(z.T))
print("gram of frame (non-orthogonal within colour plane (e1,e3) and A3 (e7,e8,theta)):")
G = sp.Matrix([[ip(frame[x], frame[y]) for y in names] for x in names]); print(G)
out = {}
for N, h in RUNGS:
    P = pocket(N, h); S = Smatrix(P)
    q = {r: qform(S, r) for r in RO}
    # copy/member tables
    copies = []
    for c in range(4):
        rs = [r for r in MATTER if ci(r)==c]
        qs = [q[r] for r in rs if isq(r)]; ls = [q[r] for r in rs if not isq(r)]
        copies.append({"mean": str(sum(q[r] for r in rs)/16), "quark": str(sum(qs)/12), "lepton": str(sum(ls)/4), "gap": str(sum(qs)/12-sum(ls)/4)})
    gap = sp.Rational(copies[0]["gap"])
    # colour sensitivity s_c = trace over ONB of colour plane of S = tr((X^T S X)(X^T C X)^-1) / 2 ; s_w = w^T S w / w^T C w
    Xc = sp.Matrix.hstack(e(1), e(3))
    trc = ((Xc.T*S*Xc)*(Xc.T*Cm8*Xc).inv()).trace()
    sc = trc/2
    sw = (w.T*S*w)[0,0]/nm(w)
    sweak = (e(2).T*S*e(2))[0,0]/2
    sz = (z.T*S*z)[0,0]/nm(z)
    # A3 trace
    Xa = sp.Matrix.hstack(e(7), e(8), TH)
    sa = ((Xa.T*S*Xa)*(Xa.T*Cm8*Xa).inv()).trace()/3
    # D5 trace
    X5m = sp.Matrix.hstack(*X5)
    s5 = ((X5m.T*S*X5m)*(X5m.T*Cm8*X5m).inv()).trace()/5
    formula = sp.Rational(2,3)*(sc - sw)
    # copy mean = a_N + t^T S t, with t_c = barycentre of copy; a_N = (1/4) tr_{D5}(S)*5/...
    # Sum_{16} s s^T = 4 * Pi_D5-form  ->  mean q = (1/16) tr(S 4 Pi) + t^T S t ; tr(S Pi)=5 s5
    bar = [sum((sp.Matrix(list(r)) for r in MATTER if ci(r)==c), sp.zeros(8,1))/16 for c in range(4)]
    cm_formula = [sp.Rational(5,4)*s5 + (bar[c].T*S*bar[c])[0,0] for c in range(4)]
    cm_ok = [cm_formula[c] == sp.Rational(copies[c]["mean"]) for c in range(4)]
    # copy third-moment / t^T S t values and the S on A3 in the copies' weight basis
    tSt = [(bar[c].T*S*bar[c])[0,0] for c in range(4)]
    # cross terms: S between D5 Cartan and A3
    cross = (X5m.T*S*Xa)   # 5x3
    # S blocks normalised (float) in frame
    Fm = sp.Matrix.hstack(*[frame[k] for k in names])
    Sf = Fm.T*S*Fm
    Nn = sp.diag(*[1/sp.sqrt(nm(frame[k])) for k in names])
    Sn = (Nn*Sf*Nn)
    out[N] = {"copies": copies, "gap": str(gap), "s_colour": str(sc), "s_hub": str(sw), "s_weak": str(sweak), "s_z": str(sz), "s_A3": str(sa), "s_D5": str(s5),
              "gap_formula_2/3(sc-sw)": str(formula), "gap_formula_ok": bool(formula == gap),
              "copy_mean_formula_ok": cm_ok, "tSt_per_copy": [str(x) for x in tSt],
              "cross_D5_A3_zero": bool(cross == sp.zeros(5,3)),
              "Snorm_float": [[float(Sn[i,j]) for j in range(8)] for i in range(8)],
              "tr_S_over_8": str(S.trace()),
              "all240_mean": str(sum(q.values())/240)}
    print(N, "gap", gap, "sc", sc, "sw", sw, "2/3(sc-sw)", formula, "ok", formula==gap, "| weak", sweak, "z", sz, "A3", sa, "D5", s5)
    print("   copy means", [c["mean"] for c in copies], "formula ok", cm_ok, "cross D5xA3 zero", cross==sp.zeros(5,3))
    print("   tSt", [str(x) for x in tSt])
json.dump({"names": names, "res": out}, open("<local-path>","w"), indent=1)
