"""Run 981: matter at rest in the lazy-kernel wave, against the paper's proven static values.
usage: static981.py N T t_ramp case      case = one | two"""
import sys, os, json, math
import numpy as np
from scipy.special import gammaln
from wave981 import run, blob
N, T, t_ramp, case = int(sys.argv[1]), int(sys.argv[2]), int(sys.argv[3]), sys.argv[4]
here = os.path.dirname(os.path.abspath(__file__))

def Gz(p, M=1_000_000):                      # lazy Green's function from the binomial sum, analytic tail
    n = np.arange(0, M + 1, dtype=float)
    def lb(x):
        with np.errstate(invalid="ignore"):
            v = gammaln(2 * n + 1) - gammaln(n + x + 1) - gammaln(n - x + 1) - n * math.log(4.0)
        v[n < x] = -np.inf; return v
    a = [abs(int(v)) for v in p]
    head = np.exp(lb(a[0]) + lb(a[1]) + lb(a[2])).sum()
    r2 = float(sum(v * v for v in a)); m = M + 0.5
    return head + math.pi ** -1.5 * (2 / math.sqrt(m) - (r2 + 0.375) * (2 / 3) * m ** -1.5)

G0 = Gz((0, 0, 0)); k = 0.5
if case == "one":
    cells = [(0, 0, 0)]
    Qexact = [2 * k / (1 + k * (G0 - 1))]
else:
    sep = 6; cells = [(0, 0, 0), (sep, 0, 0)]
    g = Gz((sep, 0, 0)); hh = G0 - 1
    det = (1 + k * hh) ** 2 - k * k * g * g
    Qexact = [2 * k * (1 - k + k * (G0 - g)) / det] * 2
mats = [blob(c, 0, k, N) for c in cells]
ds = [d for d in (8, 12, 16, 24, 32, 40) if d + 8 < N // 2]
def on_read(tau, Q, n):
    return "\n".join(f"d={d:3d}  d*U = {d * (2 - 2 * tau[(cells[-1][0] + d) % N, 0, 0]):.5f}" for d in ds)
tau, Q, sec = run(N, T, t_ramp, lambda n: mats, f"{case}_N{N}", here, on_read=on_read)
U = 2 - 2 * tau
Mtot = sum(Qexact) / math.pi
res = dict(case=case, N=N, T=T, t_ramp=t_ramp, k=k, G0=G0, Q_dynamic=Q, Q_exact=Qexact, seconds=sec, rows=[])
print(f"[{case}] {sec:.1f} s.  Q dynamic {['%.6f' % q for q in Q]}  exact static {['%.6f' % q for q in Qexact]}")
if case == "one":
    Qalone = Qexact[0]
else:
    Qalone = 2 * k / (1 + k * (G0 - 1))
    print(f"   alone each {Qalone:.6f}; deficit per cell dynamic {Qalone - Q[0]:.6f}, exact {Qalone - Qexact[0]:.6f}")
for d in ds:
    x = cells[-1][0] + d
    exact = sum(q * Gz((x - c[0], 0, 0)) for q, c in zip(Qexact, cells))
    row = dict(d=d, U_dynamic=float(U[x % N, 0, 0]), U_exact=float(exact), ratio=float(U[x % N, 0, 0] / exact),
               side_ratio=float(U[cells[0][0], d, 0] / sum(q * Gz((c[0] - cells[0][0], d, 0)) for q, c in zip(Qexact, cells))))
    res["rows"].append(row)
    print(f"   d={d:3d}  U dynamic {row['U_dynamic']:.6f}  exact static {row['U_exact']:.6f}  ratio {row['ratio']:.5f}  (sideways {row['side_ratio']:.5f})")
res["U_at_cell"] = float(U[0, 0, 0]); res["U_at_cell_exact"] = 2 - Qexact[0] * (1 - k) / k
print(f"   U on the matter cell: dynamic {res['U_at_cell']:.6f}, exact 2 - Q(1-k)/k = {res['U_at_cell_exact']:.6f}")
json.dump(res, open(os.path.join(here, f"res_{case}_N{N}.json"), "w"), indent=1)
