"""Run 1784: is there any hit under P near run 1783's island c1 (and the whole linear class box)? Grid over c, best (A, delta)
per sector. Output cscanW_output.txt."""
import numpy as np, multiprocessing as mp
from lib84 import *
MODE = "W"
def work(c):
    B = score(1 + c*F_U, 1 + c*F_D, MODE, polish=4); return (c.real, c.imag, B['chi2'], B['maxres'], B['delta'])
if __name__ == '__main__':
    G = [complex(a, b) for a in np.arange(-0.06, 0.0601, 0.002) for b in np.arange(0.22, 0.3201, 0.002)]
    with mp.Pool(10) as P: R = P.map(work, G)
    R.sort(key=lambda t: t[2])
    out = [f"grid Re c in [-0.06, 0.06], Im c in [0.22, 0.32], step 0.002 ({len(G)} points), mode {MODE}: hits {sum(r[3] < 2 for r in R)}"]
    out += [f"  c = {r[0]:+.3f}{r[1]:+.3f}i chi2 {r[2]:.2f} max {r[3]:.2f} delta {r[4]:.3f}" for r in R[:12]]
    near1 = [r for r in R if abs(r[0] + 0.011) < 0.02 and abs(r[1] - 0.2525) < 0.02]
    out.append(f"  best within 0.02 of c1: c = {near1[0][0]:+.3f}{near1[0][1]:+.3f}i chi2 {near1[0][2]:.1f} max {near1[0][3]:.2f} delta {near1[0][4]:.3f}")
    print("\n".join(out)); open('cscanW_output.txt', 'w').write("\n".join(out) + "\n")
