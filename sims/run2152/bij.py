"""run2152: is one tick a bijection on two chronons? (task 2).  Labelled states (a, b, k): b sits k links behind a on
the link of this tick (x_a - x_b = k n_j); only such states can interact in one tick.  Domain |k| <= 8, targets |k| <= 4
(a hop changes k by at most 4, a meeting by 2 more from k = 0), so every past of a target is in the domain. Exact."""
from physics.engine import *
RES = {}
K = 8
A, B, KK = np.meshgrid(np.arange(240), np.arange(240), np.arange(-K, K + 1), indexing='ij')
A, B, KK = A.ravel(), B.ravel(), KK.ravel()
code = lambda a, b, k: (a * 240 + b) * 64 + (k + 32)
for var in ('A', 'Ap', 'B'):
    for plus1 in ('own', 'one'):
        ia = np.stack([A, B], 1); x = np.zeros((len(A), 2, 4), np.int64); x[:, 1, 0] = -KK
        ia2, x2, m = step(ia, x, 0, var, plus1)
        assert (x2[:, :, 1:] == 0).all()
        k2 = x2[:, 0, 0] - x2[:, 1, 0]
        o = {}
        for lab in ('labelled', 'unordered'):
            if lab == 'labelled':
                img = code(ia2[:, 0], ia2[:, 1], k2); dom = code(A, B, KK)
            else:
                img = np.minimum(code(ia2[:, 0], ia2[:, 1], k2), code(ia2[:, 1], ia2[:, 0], -k2)); dom = np.minimum(code(A, B, KK), code(B, A, -KK))
                if plus1 == 'one':
                    continue                           # the image of an unordered state is not defined (needs an order)
            tg = np.unique(dom[np.abs(KK) <= 4])
            u, c = np.unique(img, return_counts=True)
            if lab == 'unordered':                     # each unordered state was listed twice (once when a = b, k = 0)
                mult = np.unique(dom, return_counts=True)
                md = dict(zip(mult[0].tolist(), mult[1].tolist()))
                c = np.array([cc // 2 if cc % 2 == 0 else cc for cc in c])   # pairs of listings; odd only for self-mirror states
            npast = np.zeros(len(tg), np.int64)
            pos = np.searchsorted(u, tg); ok = (pos < len(u)); ok[ok] &= u[pos[ok]] == tg[ok]
            npast[ok] = c[pos[ok]]
            o[lab] = dict(targets=int(len(tg)), no_past=int((npast == 0).sum()), one_past=int((npast == 1).sum()),
                          two_pasts=int((npast == 2).sum()), more=int((npast > 2).sum()))
            if lab == 'labelled':
                # where are they?  by k and product of the target
                tk = (tg % 64) - 32; ta = tg // 64 // 240; tb = tg // 64 % 240
                for nm, sel in (('no_past', npast == 0), ('two_pasts', npast == 2)):
                    cc = {}
                    for kk, pp in zip(tk[sel].tolist(), PR[ta[sel], tb[sel]].tolist()):
                        cc[f"k={kk},product={pp}"] = cc.get(f"k={kk},product={pp}", 0) + 1
                    o[lab][nm + '_where'] = dict(sorted(cc.items()))
        RES[f"{var},{plus1}"] = o
        log(f"{var},{plus1}: " + '; '.join(f"{lab}: no past {v['no_past']}, two pasts {v['two_pasts']}, more {v['more']} of {v['targets']}" for lab, v in o.items()))

# three chronons, variant A, 'nobody meets with three on a pixel': a pair hopped by its meeting onto an occupied pixel
rng = np.random.default_rng(2152)
m1 = np.argwhere(PR == -1); pick = m1[rng.choice(len(m1), 2000, replace=False)]
d = rng.integers(0, 240, 2000)
WINV = np.argsort(WPERM)
coll = 0
for (a, b), dd in zip(pick, d):
    # after the hop: s1 = {a at 0, b at 0, d at n_1};  s2 = {-b, -a, d all at n_1}.  Pull both back through the hop (a bijection).
    def back(roots, pos):
        ia = WINV[np.array(roots)]; x = np.zeros((1, 3, 4), np.int64); x[0, :, 0] = np.array(pos) - G1[ia]
        return ia[None, :], x
    i1, x1 = back([a, b, dd], [0, 0, 1]); i2, x2 = back([NEG[b], NEG[a], dd], [1, 1, 1])
    o1 = step(i1, x1, 0, 'A'); o2 = step(i2, x2, 0, 'A')
    s1 = sorted(zip(o1[0][0].tolist(), o1[1][0, :, 0].tolist())); s2 = sorted(zip(o2[0][0].tolist(), o2[1][0, :, 0].tolist()))
    diff = sorted(zip(i1[0].tolist(), x1[0, :, 0].tolist())) != sorted(zip(i2[0].tolist(), x2[0, :, 0].tolist()))
    coll += (s1 == s2) and diff
RES['A_V0_three_chronons_two_different_states_one_image'] = dict(tried=2000, collide=int(coll),
    note='pair of product -1 hopped by its meeting onto the pixel of a third: the same state is also the image of the three sitting there (nobody meets)')
log(f"A, V0, three chronons: {coll} of 2000 sampled constructions give two pasts")
save('bijection', RES)
