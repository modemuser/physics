"""Run 1783 part A: the family as sheets over the chart (m_-1, m_1) (the up sector's two moduli relative to the root at rest):
on each sheet the other eight numbers (m_2, m_3, Psi1, Psi2, s_u, d_u, s_d, d_d) are solved by Newton from the neighbour.
Seeds from famsample.json; sheets deduplicated by their values on the grid. Output sheets.npz, sheets_output.txt."""
import json, numpy as np, multiprocessing as mp
from scipy.optimize import least_squares
from lib83 import *
from famsample import tabs, res, branch
G = np.round(np.arange(0.80, 1.2501, 0.01), 4); NG = len(G)
def norm(y):
    y = np.array(y, float)
    for si, di in ((4, 5), (6, 7)):
        if y[si] < 0: y[si] = -y[si]; y[di] += np.pi
    for k in (2, 3, 5, 7): y[k] = (y[k] + np.pi) % (2*np.pi) - np.pi
    return y
def solve_at(mm, m1, y0):
    f = lambda y: res(np.r_[mm, m1, y])
    r = least_squares(f, y0, method='lm', xtol=1e-14, ftol=1e-14, max_nfev=400)
    ok = np.max(np.abs(r.fun)) < 1e-7 and r.x[0] > 0 and r.x[1] > 0
    return ok, r.x
def continue_sheet(x):
    x = np.array(x); y = x[2:].copy()
    i0 = int(np.argmin(np.abs(G - x[0]))); j0 = int(np.argmin(np.abs(G - x[1])))
    # walk to grid point
    ok, y = solve_at(G[i0], G[j0], y)
    if not ok: return None
    Y = np.full((NG, NG, 8), np.nan); Y[i0, j0] = y
    from collections import deque
    q = deque([(i0, j0)])
    while q:
        i, j = q.popleft()
        for di, dj in ((1, 0), (-1, 0), (0, 1), (0, -1)):
            a, b = i + di, j + dj
            if 0 <= a < NG and 0 <= b < NG and np.isnan(Y[a, b, 0]):
                ok, yn = solve_at(G[a], G[b], Y[i, j])
                if ok and np.max(np.abs(yn[:2] - Y[i, j][:2])) < 0.08 and np.max(np.abs(np.angle(np.exp(1j*(yn[2:4] - Y[i, j][2:4]))))) < 0.15:
                    Y[a, b] = yn; q.append((a, b))
                else:
                    Y[a, b] = np.inf    # mark tried (fold or edge)
    Y[np.isinf(Y)] = np.nan
    return Y
if __name__ == '__main__':
    S = json.load(open('famsample.json'))
    rng = np.random.default_rng(3)
    # seeds: near-equal solutions, diverse
    S = [s for s in S if max(abs(np.log(np.array(s['x'][:4])))) < 0.25]
    idx = rng.permutation(len(S))[:80]
    with mp.Pool(10) as P: Ys = P.map(continue_sheet, [S[i]['x'] for i in idx])
    sheets = []
    for Y in Ys:
        if Y is None: continue
        dup = False
        for Z in sheets:
            both = ~np.isnan(Y[..., 0]) & ~np.isnan(Z[..., 0])
            if both.sum() > 0:
                d = np.nanmax(np.abs(np.angle(np.exp(1j*(Y[both][:, 2:4] - Z[both][:, 2:4])))))
                d2 = np.nanmax(np.abs(Y[both][:, :2] - Z[both][:, :2]))
                if d < 1e-4 and d2 < 1e-4:
                    dup = True; Z[np.isnan(Z[..., 0])] = Y[np.isnan(Z[..., 0])]; break
        if not dup: sheets.append(Y)
    np.savez('sheets.npz', G=G, sheets=np.array(sheets))
    out = []
    def say(*a):
        s = " ".join(str(x) for x in a); print(s); out.append(s)
    say(f"seeds 80; distinct sheets {len(sheets)}")
    for k, Y in enumerate(sheets):
        ok = ~np.isnan(Y[..., 0]); n = ok.sum()
        ii, jj = np.where(ok); c = (len(G)//2, len(G)//2)
        # branch at a central covered point
        p = np.argmin((ii - 22)**2 + (jj - 22)**2); i, j = ii[p], jj[p]
        x = np.r_[G[i], G[j], Y[i, j]]; zu, zd = tabs(x); J = mix(Mz(zu), Mz(zd))['J']
        say(f"sheet {k}: grid points {n} of {NG*NG}; m_-1 in [{G[ii.min()]:.2f},{G[ii.max()]:.2f}], m_1 in [{G[jj.min()]:.2f},{G[jj.max()]:.2f}];"
            f" branches {branch(zu)},{branch(zd)}; J sign {np.sign(J):+.0f}; at (m_-1, m_1) = ({G[i]:.2f}, {G[j]:.2f}): m_2 {Y[i,j,0]:.4f} m_3 {Y[i,j,1]:.4f} Psi1 {Y[i,j,2]:+.4f} Psi2 {Y[i,j,3]:+.4f}")
        for nm, q in (('m_2', 0), ('m_3', 1), ('Psi1', 2), ('Psi2', 3)):
            v = Y[..., q][ok]; say(f"     {nm} over the sheet: [{v.min():+.4f}, {v.max():+.4f}]")
    open('sheets_output.txt', 'w').write("\n".join(out) + "\n")
