"""Run 1060, fifth part: pair writing in three dimensions. usage: pair3d1060.py AB | C"""
import os, sys, json
import numpy as np
HERE = os.path.dirname(os.path.abspath(__file__)); sys.path.insert(0, os.path.join(HERE, "..", "run1023"))
what = sys.argv[1]; sys.argv = [sys.argv[0]]
import adopted1023 as A
J = A.J; N = A.N; m, width = 0.3, 7.0; Cw = (N // 2,) * 3; RES = {}
neg = lambda x: float(-x[x < 0].sum() / x.sum())

def body(p0, U0):
    u, _ = A.spinor(p0, m, U0)
    P, M, kept = A.project(*A.packet(p0, Cw, width, u), m, U0)
    return P, M

def run_given(P, M, V, T=16):
    S = []
    for t in range(T):
        P, M, s = A.step3(P, M, V, m, 1 if t % 2 == 0 else -1); S.append(s)
    per = np.mean([neg(s) for s in S[4:]])
    pa = np.mean([neg(S[t] + S[t + 1]) for t in range(4, T, 2)])
    pb = np.mean([neg(S[t] + S[t + 1]) for t in range(5, T - 1, 2)])
    return float(per), float(pa), float(pb)

if what == "AB":
    for p0 in ((0.0, 0.0, 0.0), (0.3, 0.0, 0.0)):
        for U0 in (1e-2, 1e-3, 1e-4, 1e-5):
            P, M = body(p0, U0); r = run_given(P, M, np.full((N,) * 3, U0)); RES[f"A_{p0[0]}_{U0}"] = r
            print("A uniform, p %.1f, field %g: negative share per step %.3e, per pair %.3e, other pairing %.3e" % (p0[0], U0, *r), flush=True)
    for U0 in (1e-3, 1e-4):
        V = np.maximum(U0 * (1 + 0.3 * (J.GX - N / 2) / width), U0 / 4)
        P, M = body((0.0, 0.0, 0.0), U0); r = run_given(P, M, V); RES[f"B_{U0}"] = r
        print("B slope, at rest, field %g: negative share per step %.3e, per pair %.3e, other pairing %.3e" % (U0, *r), flush=True)
else:
    g, T = 0.3, 60
    for U0 in (0.02, 0.002):
        out = {}
        for mode in ("C1", "C2"):
            P, M = body((0.0, 0.0, 0.0), U0); Uold = np.full((N,) * 3, U0); Ucur = Uold.copy(); S = []; Vb = []; held = None; tot = []
            for t in range(T):
                V = J.avg8(Ucur); rho = A.density(P, M); Vb.append(float((rho * V).sum()))
                P, M, s = A.step3(P, M, V, m, 1 if t % 2 == 0 else -1); S.append(s); tot.append(float(s.sum()))
                if mode == "C1":
                    src = s
                else:
                    if t % 2 == 0:
                        held = s; src = 0.0
                    else:
                        src = held + s
                Unew = 2 * J.avg8(Ucur) - Uold + 2 * g * src
                Uold, Ucur = Ucur, Unew
            per = np.mean([neg(s) for s in S[20:]]); pa = np.mean([neg(S[t] + S[t + 1]) for t in range(20, T, 2)])
            out[mode] = dict(per=float(per), pair=float(pa), field_body=Vb[-1], field_body_mid=Vb[T // 2], total=float(np.mean(tot[20:])), field_max=float(np.abs(Ucur).max()), field_min=float(Ucur.min()))
            print("%s background %g: negative share per step %.3e, per pair %.3e; total written per step %.5f; field at the body, step 30 and at the end: %.6f %.6f; field between %.5f and %.5f"
                  % (mode, U0, per, pa, out[mode]["total"], Vb[T // 2], Vb[-1], out[mode]["field_min"], out[mode]["field_max"]), flush=True)
        RES[f"C_{U0}"] = out
json.dump(RES, open(os.path.join(HERE, f"res_pair3d_{what}.json"), "w"), indent=1)
