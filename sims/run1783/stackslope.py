"""Run 1783: the stack's own amounts at kappa = 2/3 (run 1781's headline, rule ii-a, S3 mean-free, and all four rules) read as
a slope: least-squares fit of a/mean(a) = 1 + c (F - mean F) per sector; compare with the needed |c| 0.25 to 0.29. Output stackslope_output.txt."""
import sys, numpy as np
sys.path.insert(0, '<local-path>')
from stack import *
hs = hub_signs(); order, Wi, m, f = tick_data(hs); z = np.exp(2j/3)
out = []
FU = np.array([1, 0, -1.]); FD = np.array([3, 2, 1.])
for rule in ('iia', 'iib', 'i', 'iii'):
    c = solve(operator(rule, Wi, m, f, z), src_vec('S3', True)); up, dn, _, _ = sides(c)
    def slope(a, F):
        h = a/a.mean(); X = F - F.mean(); return np.sum(X*(h - 1))/np.sum(X*X)
    cu = slope(up, FU); cd = slope(dn, FD)
    out.append(f"rule {rule}, S3 mean-free, kappa = 2/3: slope up {cu:.4f} (|c| {abs(cu):.4f}), down {cd:.4f} (|c| {abs(cd):.4f}); needed |c| 0.25 to 0.29: ratio {0.27/abs(cu):.1f}, {0.27/abs(cd):.1f}")
print("\n".join(out)); open('stackslope_output.txt', 'w').write("\n".join(out) + "\n")
