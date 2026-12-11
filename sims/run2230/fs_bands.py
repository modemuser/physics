"""run2187: the positive-energy spin-1/2 octet of run 1803's step, sorted by the analytic labels (not by energy order):
w-type doublet: eigenphase w_w with cos w_w = cos m prod cos q;  theta-type: cos w_t = cos m cos theta, cos 2 theta = prod cos 2q.
Returns B_w (n,16,2), B_t (n,16,2). Points where w_w = w_t (two sines zero) are flagged."""
import sys, os, math
sys.dont_write_bytecode = True
import numpy as np
ROOT = "<local-path>"
sys.path.insert(0, ROOT + "/sims/run1803"); _c = os.getcwd(); os.chdir(ROOT + "/sims/run1803"); import lib03; os.chdir(_c)
X16 = np.array(lib03.X16); JT = [np.array(j) for j in lib03.JT]

def octet(q, m, tol=1e-7):
    q = np.asarray(q, float).reshape(-1, 3)
    U = lib03.U_b(q, m)
    E, V = lib03.eig_b(U); E = -E          # quasi-energy w: U v = exp(-i w) v
    ww = lib03.om_w(q, m); wt = lib03.om_t(q, m)
    Bw = np.zeros((len(q), 16, 2), complex); Bt = np.zeros((len(q), 16, 2), complex)
    gap = np.abs(ww - wt); bad = gap < tol
    cas = sum(j @ j for j in JT)
    def pick(S, n):
        # where the flat spin-0 state (at +m) shares the quasi-energy: keep the n states of largest Casimir
        if S.shape[1] == n: return S
        cw, cv = np.linalg.eigh(S.conj().T @ cas @ S)
        if cw[-n] < 0.5: pick.extra += 1; return S[:, :n]   # a many-band crossing far from rest (e.g. (pi, pi/2, 0)): arbitrary, counted
        if cw[-n - 1] > 0.25: pick.extra += 1      # another spin-1/2 band at the same quasi-energy (heavy band at the X class): arbitrary, counted
        return S @ cv[:, -n:]
    pick.extra = 0
    for i in range(len(q)):
        iw = np.where(np.abs(E[i] - ww[i]) < tol)[0]; it = np.where(np.abs(E[i] - wt[i]) < tol)[0]
        if bad[i]:
            S = pick(V[i][:, iw], 4)
            Bw[i] = S[:, :2]; Bt[i] = S[:, 2:]          # arbitrary split: flagged
        else:
            Bw[i] = pick(V[i][:, iw], 2); Bt[i] = pick(V[i][:, it], 2)
    bad = bad.copy(); octet.extra = getattr(octet, 'extra', 0) + pick.extra
    return Bw, Bt, ww, wt, bad
