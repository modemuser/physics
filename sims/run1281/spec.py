import numpy as np, sys
from scipy.optimize import linear_sum_assignment
src = open('sims/run1281/run.py').read()
exec(src.split('# ---------------- A.')[0])
exec(src[src.index('from scipy.sparse import coo_matrix'):src.index('U, Um = Umat')])
def match(a, b):
    C = abs(a[:, None] - b[None, :]); r, c = linear_sum_assignment(C); return C[r, c].max()
for name, th in (("uniform 0.7", np.full(net.P, 0.7)), ("random seed 7", thr)):
    e1, e2 = np.linalg.eigvals(Umat(th)), np.linalg.eigvals(Umat(-th))
    print(name, "best matching of spectra, largest gap:", match(e1, e2), "; with a minus:", match(e1, -e2),
          "; tr U^2", np.round(np.trace(Umat(th) @ Umat(th)), 6), "tr Umirror^2", np.round(np.trace(Umat(-th) @ Umat(-th)), 6))
    # flat values
    vals, cnt = np.unique(np.round(e1, 6), return_counts=True); top = np.argsort(-cnt)[:3]
    if name.startswith("uniform"): print("   most repeated eigenvalues of U:", [(vals[i], cnt[i]) for i in top], " e^{i th}=", np.round(np.exp(0.7j), 6))
