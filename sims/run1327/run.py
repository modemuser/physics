import numpy as np, json, itertools, time, sys
T = 44
def ring_streams(n):
    S = 1 << n
    x = ((np.arange(S)[:, None] >> np.arange(n)[None, :]) & 1).astype(np.uint8)
    out = np.zeros((S, T + 1, n), np.uint8); out[:, 0] = x
    for t in range(T):
        x = 1 - np.roll(x, 1, axis=1); out[:, t + 1] = x
    return out
def nor(a, b): return (1 - (a | b)).astype(np.uint8)
def simC(join, m, a, b, P):
    C = np.zeros((P, T + 1, m), np.uint8); x = C[:, 0].copy()
    for t in range(T):
        new = 1 - np.roll(x, 1, axis=1)
        at, bt = a[:, t], b[:, t]
        if join == 'nor2': new[:, 0] = nor(at, bt)
        elif join == 'entry2':
            k = m // 2
            new[:, 0] = nor(x[:, m - 1], at); new[:, k] = nor(x[:, k - 1], bt)
        elif join == 'g3': new[:, 0] = 1 - (x[:, m - 1] ^ nor(at, bt))
        x = new; C[:, t + 1] = x
    return C
def lap(n, mode): return n if (n % 2 == 0 or mode == 'one') else 2 * n
def sc(stream, W, L): return (L - 2 * stream[:, W:W + L].sum(axis=1, dtype=np.int64))
def analyse(sA, sB, sC):
    key = (sA - sA.min()) * 1000 + (sB - sB.min())
    cells, inv = np.unique(key, return_inverse=True)
    pairs = np.unique(np.stack([inv, sC]), axis=1)
    spread = pairs.shape[1] / len(cells)
    mean = np.bincount(inv, weights=sC) / np.bincount(inv)
    var = sC.var()
    expl = 1.0 if var == 0 else float(1 - ((sC - mean[inv]) ** 2).mean() / var)
    res = dict(cells=int(len(cells)), functional=bool(pairs.shape[1] == len(cells)), spread=float(spread), explained=expl, fit=None)
    if res['functional']:
        a0 = np.array([sA[inv == i][0] for i in range(len(cells))]); b0 = np.array([sB[inv == i][0] for i in range(len(cells))]); v = mean
        for name, M in (('const', [np.ones_like(a0)]), ('linear', [np.ones_like(a0), a0, b0]), ('bilinear', [np.ones_like(a0), a0, b0, a0 * b0])):
            M = np.stack(M, 1).astype(float); co, *_ = np.linalg.lstsq(M, v, rcond=None)
            if np.abs(M @ co - v).max() < 1e-9:
                res['fit'] = name; res['coef'] = [round(float(c), 6) for c in co]; break
    return res
def d07(Ast, Bst, nA, nB, Cst, Dst, a, b, ap, bp, join, m, which):
    # counts of changes of four joint readings when one start bit flips
    out = {'even': 0, 'odd': 0}
    def J(As, Bs, Cs, Ds, t): return np.stack([As[:, t, a], Bs[:, t, b], Cs[:, t + 1, 0], Ds[:, t + 1, 0]], 1)
    return out
if __name__ == '__main__':
    t0 = time.time(); rows = []; d07rows = []
    rs = {n: ring_streams(n) for n in range(2, 9)}
    for nA in range(2, 9):
        for nB in range(2, 9):
            SA, SB = 1 << nA, 1 << nB
            ia = np.repeat(np.arange(SA), SB); ib = np.tile(np.arange(SB), SA); P = SA * SB
            A = rs[nA][ia]; B = rs[nB][ib]
            sAm = {md: sc(A[:, :, 0], 0, lap(nA, md)) for md in ('std', 'one')}
            sBm = {md: sc(B[:, :, 0], 0, lap(nB, md)) for md in ('std', 'one')}
            for m in range(2, 9):
                for join in ('nor2', 'entry2', 'g3'):
                    a, b = A[:, :, 0], B[:, :, 0]
                    ap, bp = A[:, :, 1 % nA], B[:, :, 1 % nB]
                    C = simC(join, m, a, b, P); D = simC(join, m, ap, bp, P)
                    for md in ('std', 'one'):
                        for g in (0, m - 1):
                            for W in (1, 17):
                                L = lap(m, md)
                                sC = sc(C[:, :, g], W, L); sD = sc(D[:, :, g], W, L)
                                rc = analyse(sAm[md], sBm[md], sC); rd = analyse(sAm[md], sBm[md], sD)
                                rj = analyse(sAm[md], sBm[md], sC * 100000 + sD)
                                rows.append(dict(nA=nA, nB=nB, m=m, join=join, mode=md, gate=int(g == 0), W=W, C=rc, D=rd, joint=dict(functional=rj['functional'])))
                    # D07: flip one start bit in A (all starts, all flip positions) ; compare joint readings
                    if m in (2, 4, 5, 8) and nA <= 6 and nB <= 6:
                        for who in ('A', 'B'):
                            n = nA if who == 'A' else nB
                            ev = od = 0; atap_ev = atap_od = 0
                            for j in range(n):
                                if who == 'A': ia2 = ia ^ (1 << j); ib2 = ib
                                else: ia2 = ia; ib2 = ib ^ (1 << j)
                                A2 = rs[nA][ia2]; B2 = rs[nB][ib2]
                                C2 = simC(join, m, A2[:, :, 0], B2[:, :, 0], P); D2 = simC(join, m, A2[:, :, 1 % nA], B2[:, :, 1 % nB], P)
                                for t in range(0, 2 * max(nA, nB) + 2):
                                    J1 = np.stack([A[:, t, 0], B[:, t, 0], C[:, t + 1, 0], D[:, t + 1, 0]], 1)
                                    J2 = np.stack([A2[:, t, 0], B2[:, t, 0], C2[:, t + 1, 0], D2[:, t + 1, 0]], 1)
                                    ch = (J1 != J2).sum(1)
                                    ev += int(((ch > 0) & (ch % 2 == 0)).sum()); od += int((ch % 2 == 1).sum())
                            d07rows.append(dict(nA=nA, nB=nB, m=m, join=join, flip=who, even=ev, odd=od))
        print(nA, 'done', round(time.time() - t0), flush=True)
    json.dump(dict(rows=rows, d07=d07rows), open('results.json', 'w'))
    print('saved', len(rows), len(d07rows))
