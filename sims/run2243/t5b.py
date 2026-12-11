# T5b: one hand's day (m = 0) on ring 2 (odd f) and ring 0 (even f): flat bands, gap at the corners, and a scan for zero modes.
import sys, json, numpy as np
sys.path.insert(0, '<local-path>')
from ringsetup import *
def hand_day(ri, q, hand='L'):
    gs = [int(GAIN[i]) for i in rings[ri]]
    D = np.eye(8, dtype=complex)
    for g in gs:
        U = Uh(g*np.asarray(q, float), Lq if hand == 'L' else Rq)
        if hand == 'R': U = S8 @ U @ S8
        D = U @ D
    return np.linalg.matrix_power(D, 30//len(gs))
def ph(M): return np.angle(np.linalg.eigvals(M))
classes = [(0,0,0),(0,0,2),(0,1,1),(0,1,3),(1,0,1),(1,0,3),(1,1,0),(1,1,2)]
res = {}
for ri in (2, 6, 13, 0, 12, 22):
    print(f'--- ring {ri} gains {[int(GAIN[i]) for i in rings[ri]]}')
    rng = np.random.default_rng(3)
    gen = [np.sort(np.round(ph(hand_day(ri, rng.uniform(-6, 6, 3))), 6)) for _ in range(3)]
    print('  phases at 3 random k (flat ones repeat):'); [print('   ', g) for g in gen]
    for c in classes:
        print('  class', c, 'phases m=0:', np.round(np.sort(ph(hand_day(ri, np.pi*np.array(c, float)))), 5))
    # grid scan of the smallest |phase| over the dispersive bands (drop phases exactly flat: those equal at all k).
    n = 40
    ks = np.linspace(0, 4*np.pi, n, endpoint=False)
    best = []
    for a in ks:
        for b in ks:
            for c3 in ks:
                p = np.abs(ph(hand_day(ri, (a, b, c3))))
                best.append((float(np.sort(p)[0]), float(np.sort(p)[1]), a, b, c3))
    best.sort()
    # report the zero set's points (smallest |phase| < 0.05) by class
    near = [(round(a/np.pi, 3), round(b/np.pi, 3), round(c/np.pi, 3), round(s0, 4)) for s0, s1, a, b, c in best if s0 < 0.08]
    print(f'  grid {n}^3 on the 4pi torus: points with a phase below 0.08: {len(near)}; first 20:', near[:20])
    res[ri] = dict(near=near[:200])
json.dump(res, open('<local-path>', 'w'), indent=1, default=float)
