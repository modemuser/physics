"""Run 1783 part B: chance level of a 'hit' (all eight quark numbers within 2 tolerances with (A, delta) per sector fitted) for
(a) a random complex slope c in the box Re c in [-0.12, 0.12], Im c in [0.15, 0.40] (where the structural slopes lie), from the
    exact area of the hit islands (cfine) and by sampling;
(b) a random table near equal amounts in the phi gauge: m in [0.85, 1.15] (four values), Psi1, Psi2 in [-0.2, 0.2].
Output chance_output.txt."""
import numpy as np, multiprocessing as mp
from lib83 import *
def tab(v):
    mm, m1, m2, m3, P1, P2 = v
    pu = np.array(sides_to_edges([m1, 1.0, mm]), complex); pd = np.array(sides_to_edges([m3*np.exp(1j*P2), m2*np.exp(1j*P1), m1]), complex)
    return pu, pd
def hit_table(seed):
    rng = np.random.default_rng(seed); n = 0; k = 0; best = 1e9
    for _ in range(400):
        v = np.r_[rng.uniform(0.85, 1.15, 4), rng.uniform(-0.2, 0.2, 2)]; pu, pd = tab(v)
        b, _ = eval_shapes(pu, pd, polish=4, want=1); b = b[0]; k += 1
        best = min(best, b['chi2'])
        if np.max(np.abs(b['res'])) < 2: n += 1
    return n, k, best
def hit_c(seed):
    rng = np.random.default_rng(seed); n = 0; k = 0
    for _ in range(400):
        c = complex(rng.uniform(-0.12, 0.12), rng.uniform(0.15, 0.40))
        b, _ = eval_shapes(1 + c*F_U, 1 + c*F_D, polish=4, want=1); b = b[0]; k += 1
        if np.max(np.abs(b['res'])) < 2: n += 1
    return n, k
if __name__ == '__main__':
    out = []
    def say(*a):
        s = " ".join(str(v) for v in a); print(s); out.append(s)
    d = np.load('cfine.npz'); area = sum((d[f'MX_{k}'] < 2).sum() for k in (0, 1))*0.0005**2
    say(f"(a) hit islands of the linear class: area {area:.2e}; box area {0.24*0.25:.3f}; chance per slope {area/(0.24*0.25):.2e}")
    with mp.Pool(10) as P: Rc = P.map(hit_c, range(10))
    say(f"    sampled: {sum(r[0] for r in Rc)} hits in {sum(r[1] for r in Rc)} random slopes")
    with mp.Pool(10) as P: Rt = P.map(hit_table, range(100, 125))
    n = sum(r[0] for r in Rt); k = sum(r[1] for r in Rt)
    say(f"(b) random near-equal tables: {n} hits in {k}; best chi^2 {min(r[2] for r in Rt):.2f}; upper bound (95%) on the chance {3/k if n == 0 else n/k:.2e}")
    open('chance_output.txt', 'w').write("\n".join(out) + "\n")
