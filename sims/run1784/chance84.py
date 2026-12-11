"""Run 1784: chance level of a hit for a random near-equal table (run 1783's (b): m in [0.85, 1.15], Psi in [-0.2, 0.2]) under
W and P with the PDG 2026 mixing. Output chance84_output.txt."""
import numpy as np, multiprocessing as mp
from lib84 import *
def tab(v):
    mm, m1, m2, m3, P1, P2 = v
    pu = np.array(sides_to_edges([m1, 1.0, mm]), complex); pd = np.array(sides_to_edges([m3*np.exp(1j*P2), m2*np.exp(1j*P1), m1]), complex)
    return pu, pd
def work(seed):
    rng = np.random.default_rng(seed); nW = nP = 0; k = 0; bW = bP = 1e9
    for _ in range(400):
        v = np.r_[rng.uniform(0.85, 1.15, 4), rng.uniform(-0.2, 0.2, 2)]; pu, pd = tab(v)
        W = score(pu, pd, 'W', polish=4); P = score(pu, pd, 'P', polish=4); k += 1
        nW += W['hit']; nP += P['hit']; bW = min(bW, W['chi2']); bP = min(bP, P['chi2'])
    return nW, nP, k, bW, bP
if __name__ == '__main__':
    with mp.Pool(10) as Pl: R = Pl.map(work, range(100, 125))
    nW = sum(r[0] for r in R); nP = sum(r[1] for r in R); k = sum(r[2] for r in R)
    s = (f"random near-equal tables: W hits {nW} in {k} (best chi2 {min(r[3] for r in R):.2f}); P hits {nP} in {k} (best chi2 {min(r[4] for r in R):.2f})\n"
         f"rate W {nW/k:.2e}; rate P {nP/k:.2e} (95% upper bound if zero: {3/k:.1e})")
    print(s); open('chance84_output.txt', 'w').write(s + "\n")
