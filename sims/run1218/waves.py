"""Run 1218, the waves. n = 5 ticks, all pairs of path pairs (h, h') that end in the same places.
Reading and writing matched: coin angle m; the pair's count c/2 * J R J  (c = m k, J = where both bodies are,
R = the field's answer to a unit source by the rule).
Three ways to add up what the bodies alone show (the budget = its trace):
  'count only'     each history turns by its count; histories with the same end are added as if their
                   fields were the same                          (the probe: budget above one)
  'with overlap'   two histories overlap as far as their fields do; no free number: the field's rule fixes
                   the turn  (c/2)(J-J') R (J+J')  and the loss  (c/4)(J-J') C (J-J'),
                   C = the cos partner of R (R is 2g sin(w t)/sin w for each wave, C is 2g cos(w t)/sin w)
  'fields as marks' histories with different sources never overlap."""
import numpy as np, itertools
m, g = 0.6, 0.5
src = open('sims/run1218/run.py').read().split("\nn = 9\n")[0]; exec(src)
n, D = 5, 3
off = n + 2; L = D + 2 * n + 5
cA, xA = paths(n, 0); cB, xB = paths(n, D)
UA = fields(xA, n, L, off); UB = fields(xB, n, L, off)
P = len(cA); idx = np.arange(P)
def read(U, x):   # [reader path, writer path] = sum over ticks of the writer's field where the reader is
    return sum(U[:, t, :][:, x[:, t] + off].T for t in range(n))
RAA, RAB, RBA, RBB = read(UA, xA), read(UB, xA), read(UA, xB), read(UB, xB)
# A[h, h'] = J_h R J_h',  h = (pA, pB)
A4 = RAA[:, None, :, None] + RAB[:, None, None, :] + RBA.T[None, :, :, None].transpose(0, 1, 2, 3) * 0  # placeholder
A4 = (RAA[:, None, :, None] + RAB[:, None, None, :] + RBA[None, :, :, None] + RBB[None, :, None, :])
A = A4.reshape(P * P, P * P)
# free weights and ends
def free(c):
    w = np.full(len(c), 1 / np.sqrt(2) + 0j)
    for t in range(n): w = w * entry(c[:, t], c[:, t + 1], m)
    return w
wA, wB = free(cA), free(cB)
w = (wA[:, None] * wB[None, :]).reshape(-1)
endA = (xA[:, n] + off) * 2 + cA[:, n]; endB = (xB[:, n] + off) * 2 + cB[:, n]
end = (endA[:, None] * 1000 + endB[None, :]).reshape(-1)
same = end[:, None] == end[None, :]
# the cos partner, by waves on a ring of 41 places (odd; the wave of no length is left out: J - J' has none)
Lr = 41; q = 2 * np.pi * np.arange(1, Lr) / Lr; om = np.minimum(q, 2 * np.pi - q)
def amp(x, sign):  # sum over ticks of exp(-i q x_t) exp(sign i w t), [path, wave]
    t = np.arange(n)
    return np.exp(-1j * x[:, :n, None] * q[None, None, :] + sign * 1j * om[None, None, :] * t[None, :, None]).sum(1)
alp = (amp(xA, +1)[:, None, :] + amp(xB, +1)[None, :, :]).reshape(P * P, -1)
bet = (amp(xA, -1)[:, None, :] + amp(xB, -1)[None, :, :]).reshape(P * P, -1)
wt = (2 * g / Lr) / (2 * np.sin(om))
B = np.real((alp.conj() * wt) @ alp.T + (bet.conj() * wt) @ bet.T)          # B[h, h'] = J_h C J_h'
dA = np.diag(A); dB = np.diag(B)
ww = w[:, None] * w.conj()[None, :]
print(f"n = {n} ticks, bodies {D} apart, {P*P} histories")
for k in (0.05, 0.1, 0.2, 0.4):
    c = m * k
    count_only = np.exp(0.5j * c * (dA[:, None] - dA[None, :]))
    turn = 0.5j * c * (dA[:, None] + A - A.T - dA[None, :])
    loss = 0.25 * c * (dB[:, None] + dB[None, :] - 2 * B)
    t1 = np.real((ww * count_only)[same].sum())
    t2 = (ww * np.exp(turn - loss))[same].sum()
    t3 = np.real((np.abs(w) ** 2).sum())
    print(f"k={k:4.2f}  count only: budget-1 {t1 - 1:+.3e}   with overlap: budget-1 {t2.real - 1:+.3e} (imag {t2.imag:+.1e})"
          f"   fields as marks: {t3 - 1:+.1e}   smallest overlap {np.exp(-loss)[same].min():.4f}")
