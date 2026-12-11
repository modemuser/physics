"""Run 934 numeric check (not part of the proof).
(1) G values from run 933's product formula: G(0), G(1,1,1) = G(0) - 1, G at a few separations.
(2) Run 934's two-cell formulas: Q_a, Q_b, alone values Qw, deficit.
(3) Independent check by relaxation: iterate tau <- (1-k) avg tau on a box |x_i| <= L with tau = 1 outside
    (lambda = 1), read Q_s = 2 k_s avg tau(s), extrapolate in 1/L. Discriminates the corrected system
    (avg G) from the brief's form (G)."""
import sys, time, json
import numpy as np
sys.path.insert(0, "run933")
from green_check import G

G0 = G((0, 0, 0)); G1 = G((1, 1, 1))
print("G(0) = %.7f  G(1,1,1) = %.7f  G(0)-1 = %.7f" % (G0, G1, G0 - 1))
def Qw(k): return 2*k/(1 + k*(G0 - 1))
def two(ka, kb, g):
    det = (1 + ka*(G0-1))*(1 + kb*(G0-1)) - ka*kb*g*g
    return 2*ka*(1 - kb + kb*(G0 - g))/det, 2*kb*(1 - ka + ka*(G0 - g))/det, det
def brief(ka, kb, g):  # the brief's system Q_s = 2k_s(1 - 1/2 sum_t Q_t G(s-t))
    A = np.array([[1 + ka*G0, ka*g], [kb*g, 1 + kb*G0]]); return np.linalg.solve(A, [2*ka, 2*kb])
out = {"G0": G0, "G111": G1, "cases": []}
for sep in [(1,1,1), (2,0,0), (2,2,2), (4,0,0), (10,0,0)]:
    g = G1 if sep == (1,1,1) else G(sep)
    for ka, kb in [(0.5, 0.5), (0.9, 0.9), (0.5, 0.1)]:
        qa, qb, det = two(ka, kb, g); wa, wb = Qw(ka), Qw(kb)
        d = (wa + wb) - (qa + qb); dform = g/2*(wa*qb + wb*qa)
        out["cases"].append(dict(sep=sep, ka=ka, kb=kb, g=g, Qa=qa, Qb=qb, Qwa=wa, Qwb=wb,
                                 deficit=d, deficit_formula=dform, frac=d/(wa+wb)))
        print("sep %-10s k=(%.1f,%.1f) g=%.5f  Q=(%.5f,%.5f) alone=(%.5f,%.5f) deficit %.5f (formula %.5f) = %.2f%%"
              % (sep, ka, kb, g, qa, qb, wa, wb, d, dform, 100*d/(wa+wb)))
print("adjacent pair k=1/2: Q = 1/G0 = %.6f, total 2/G0 = %.6f, apart 4/(G0+1) = %.6f, deficit 2(G0-1)/(G0(G0+1)) = %.6f (%.2f%%)"
      % (1/G0, 2/G0, 4/(G0+1), 2*(G0-1)/(G0*(G0+1)), 100*(1 - (2/G0)/(4/(G0+1)))))

def relax(L, cells, iters):
    n = 2*L + 3; c = L + 1                     # pad: outer layer fixed at tau = 1
    tau = np.ones((n, n, n)); k = np.zeros((n, n, n))
    for (x, kk) in cells: k[c+x[0], c+x[1], c+x[2]] = kk
    I = slice(1, n-1)
    for it in range(iters):
        s = np.zeros((n-2, n-2, n-2))
        for a in (0, 2):
            for b in (0, 2):
                for d in (0, 2):
                    s += tau[a:n-2+a, b:n-2+b, d:n-2+d]
        new = (1 - k[I, I, I]) * s / 8
        tau[I, I, I] = 0.5*(tau[I, I, I] + new)  # lazy step: kills the bipartite oscillation
    avg = lambda x: sum(tau[c+x[0]+a, c+x[1]+b, c+x[2]+d] for a in (-1,1) for b in (-1,1) for d in (-1,1)) / 8
    return [2*kk*avg(x) for (x, kk) in cells]

t0 = time.time(); relax(12, [((0,0,0), 0.5)], 200); dt = (time.time() - t0)/200
print("probe: %.2f ms/iter at L=12" % (1e3*dt))
rel = {}
for L in [12, 18, 24, 32]:
    iters = int(6*L*L)
    t0 = time.time()
    q1 = relax(L, [((0,0,0), 0.5)], iters)
    q2 = relax(L, [((0,0,0), 0.5), ((1,1,1), 0.5)], iters)
    rel[L] = (q1[0], q2[0], q2[1])
    print("L=%2d iters=%5d  single Q=%.5f  pair Q=(%.5f, %.5f)  %.0f s" % (L, iters, q1[0], q2[0], q2[1], time.time()-t0))
    sys.stdout.flush()
Ls = np.array(sorted(rel)); X = np.vstack([np.ones(len(Ls)), 1/Ls]).T
for j, name in enumerate(["single", "pair a", "pair b"]):
    y = np.array([rel[L][j] for L in Ls]); coef = np.linalg.lstsq(X, y, rcond=None)[0]
    print("extrapolated %-6s Q(L->inf) = %.5f" % (name, coef[0])); out["relax_" + name.replace(" ", "_")] = coef[0]
print("predicted: single Qw(1/2) = %.5f (brief's form %.5f); pair 1/G0 = %.5f (brief's form %.5f)"
      % (Qw(0.5), 1/(1 + 0.5*G0), 1/G0, brief(0.5, 0.5, G1)[0]))
out.update(single_pred=Qw(0.5), pair_pred=1/G0, single_brief=1/(1+0.5*G0), pair_brief=brief(0.5,0.5,G1)[0])
json.dump(out, open("run934/two_cell_check.json", "w"), indent=1, default=float)
