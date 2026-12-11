"""Run 1218 (second go: odd distance. On a line the field's rule lives on two interleaved halves;
at an even distance a walker never stands where the other's field is. First go kept as a log.) Two walkers on a line, n ticks, EVERY pair of paths written out.
Each pair of paths carries the field its bodies wrote (field's rule in time on the line, one link a tick).
A tick for body A on its path, r = what it reads of B's field where it is, as arrived:
   coin angle m*(1 - k*r)  (mass times clock, in full);  plain turn exp(-i * m*k*r/2)  (half given back).
Same for B.  Amplitudes of path pairs ending in the same places and directions are added.
Modes:  'delay'   as above
        'instant' r = a fixed function of the present distance (a step on the grid of places: must keep the budget)
        'own'     one walker alone reading its own field."""
import numpy as np, itertools
m, g = 0.6, 0.5
def paths(n, x0):
    c = np.array(list(itertools.product([0, 1], repeat=n + 1)))          # c_0 .. c_n
    step = 1 - 2 * c[:, 1:]                                              # c=0 right, c=1 left
    x = x0 + np.concatenate([np.zeros((len(c), 1), int), np.cumsum(step, 1)], 1)   # x_0 .. x_n
    return c, x
def fields(x, n, L, off):
    P = len(x); U = np.zeros((P, n + 2, L)); idx = np.arange(P)
    for t in range(0, n):
        s = np.zeros((P, L)); s[idx, x[:, t] + off] = 1.0
        prev = U[:, t - 1] if t > 0 else 0.0
        U[:, t + 1] = np.roll(U[:, t], 1, 1) + np.roll(U[:, t], -1, 1) - prev + 2 * g * s
    return U
def entry(c0, c1, th):
    return np.where(c0 == c1, np.cos(th), -1j * np.sin(th))
def joint(n, D, k, mode):
    off = n + 2; L = D + 2 * n + 5
    cA, xA = paths(n, 0); cB, xB = paths(n, D)
    UA = fields(xA, n, L, off); UB = fields(xB, n, L, off)
    PA, PB = len(cA), len(cB)
    W = np.full((PA, PB), 0.5 + 0j)                                      # (1,1)/sqrt2 for each
    for t in range(n):
        if mode == 'delay':
            rA = UB[:, t, :][:, xA[:, t] + off].T                         # (PA, PB): A reads B's field
            rB = UA[:, t, :][:, xB[:, t] + off]                           # (PA, PB): B reads A's field
        else:
            d = np.abs(xA[:, t][:, None] - xB[:, t][None, :])
            rA = rB = 3.0 / (1.0 + d)
        W = W * entry(cA[:, t][:, None], cA[:, t + 1][:, None], m * (1 - k * rA)) * np.exp(-0.5j * m * k * rA)
        W = W * entry(cB[:, t][None, :], cB[:, t + 1][None, :], m * (1 - k * rB)) * np.exp(-0.5j * m * k * rB)
    Psi = np.zeros((L, 2, L, 2), complex)
    ia = np.broadcast_to((xA[:, n] + off)[:, None], W.shape); ca = np.broadcast_to(cA[:, n][:, None], W.shape)
    ib = np.broadcast_to((xB[:, n] + off)[None, :], W.shape); cb = np.broadcast_to(cB[:, n][None, :], W.shape)
    np.add.at(Psi, (ia, ca, ib, cb), W)
    M = Psi.reshape(2 * L, 2 * L)
    norm = np.real(np.vdot(M, M)); rho = M @ M.conj().T
    return norm, np.real(np.trace(rho @ rho)) / norm ** 2, max(np.abs(UB[:, t, :][:, xA[:, t] + off]).max() for t in range(n))

n = 9
print("check of the code: 'instant' is a step on the grid of places, the budget must be one")
for k in (0.05, 0.2):
    nm, pu, _ = joint(n, 3, k, 'instant'); print(f"  k={k:5.2f}  budget {nm:.15f}   purity of A alone {pu:.6f}")
print("nothing has arrived (bodies 2n+3 apart): must be a product with budget one")
nm, pu, rmax = joint(n, 2 * n + 3, 0.2, 'delay'); print(f"  budget {nm:.15f}   purity {pu:.15f}   largest reading {rmax}")
print("with the delay, bodies 3 apart")
for k in (0.0, 0.0125, 0.025, 0.05, 0.1, 0.2):
    nm, pu, rmax = joint(n, 3, k, 'delay')
    print(f"  k={k:6.4f}  budget {nm:.12f}  budget-1 {nm - 1:+.3e}  (budget-1)/k {((nm - 1) / k if k else 0):+.4e}  (budget-1)/k^2 {((nm - 1) / k**2 if k else 0):+.4e}  purity {pu:.6f}  largest reading {rmax:.0f}")
print("budget against the number of ticks, k = 0.05, bodies 3 apart")
for nn in (3, 5, 7, 9):
    nm, pu, _ = joint(nn, 3, 0.05, 'delay'); print(f"  n={nn}  budget-1 {nm - 1:+.3e}")

print("one walker alone and its own field")
cA, xA = paths(n, 0); off = n + 2; UA = fields(xA, n, 2 * n + 5, off)
idx = np.arange(len(cA))
own = np.stack([UA[idx, t, xA[:, t] + off] for t in range(n)], 1)        # (paths, ticks)
print("  own reading, tick by tick: smallest and largest over all paths")
print("  ", [(float(own[:, t].min()), float(own[:, t].max())) for t in range(n)])
for k in (0.05, 0.2):
    W = np.full(len(cA), 1 / np.sqrt(2) + 0j)
    for t in range(n):
        r = own[:, t]
        W = W * entry(cA[:, t], cA[:, t + 1], m * (1 - k * r)) * np.exp(-0.5j * m * k * r)
    Psi = np.zeros((2 * n + 5, 2), complex); np.add.at(Psi, (xA[:, n] + off, cA[:, n]), W)
    print(f"  k={k:5.2f}  budget of one walker reading its own field: {np.real(np.vdot(Psi, Psi)):.12f}")
