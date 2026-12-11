"""run2153 part D: places in E12 = E8 + M (and in E9).  A vector is (a, x): a in the E8 root lattice (simple-root
coordinates), x in Z^4 on the four null links; norm <a,a> + q(x), q(x) = sum x^2 - (sum x)^2.
Box: <a,a> <= 8, |x_i| <= 2."""
from common import *
from math import comb
GM = np.eye(4, dtype=np.int64) - np.ones((4, 4), dtype=np.int64)
S8 = np.load(os.path.join(HERE, 'sets.npy')).tolist()
H = S8[0][:5]
res = {}
# E8 lattice vectors of norm <= 8: grow from 0 by adding roots (each vector v != 0 has a root with <v, r> >= 1, so v - r is no longer)
seen = {tuple([0] * 8)}; frontier = [np.zeros(8, dtype=np.int64)]
while frontier:
    F = np.array(frontier); nxt = []
    cand = (F[:, None, :] + R[None, :, :]).reshape(-1, 8)
    nr = np.einsum('ij,jk,ik->i', cand, C8, cand)
    for v in cand[nr <= 8]:
        t = tuple(v.tolist())
        if t not in seen:
            seen.add(t); nxt.append(v)
    frontier = nxt
A = np.array(sorted(seen), dtype=np.int64); NA = np.einsum('ij,jk,ik->i', A, C8, A)
shells = cnt(NA.tolist()); log('E8 vectors of norm <= 8:', shells)
assert shells == {'0': 1, '2': 240, '4': 2160, '6': 6720, '8': 17520}
res['E8_shells'] = shells
box = np.array(list(itertools.product(range(-2, 3), repeat=4)), dtype=np.int64)
qb = np.einsum('ij,jk,ik->i', box, GM, box)
res['box_x_by_q'] = cnt(qb[np.isin(qb, [2, 0, -2, -4, -6])].tolist())

def candidates(S):
    """norm-2 vectors (a, x) of E12 in the box with product +1 with every place of S (places: (root, x) pairs)"""
    Sa = np.array([s[0] for s in S]); Sx = np.array([s[1] for s in S])
    PA = A @ C8 @ Sa.T                       # (NA, m)
    PX = box @ GM @ Sx.T                     # (625, m)
    out = []
    for na in (0, 2, 4, 6, 8):
        ia = np.nonzero(NA == na)[0]; ix = np.nonzero(qb == 2 - na)[0]
        if not len(ia) or not len(ix): continue
        ok = ((PA[ia][:, None, :] + PX[ix][None, :, :]) == 1).all(2)
        for i, j in zip(*np.nonzero(ok)):
            out.append((tuple(A[ia[i]].tolist()), tuple(box[ix[j]].tolist())))
    return out
pl = lambda r: (tuple(R[r].tolist()), (0, 0, 0, 0))
prod = lambda u, v: int(np.array(u[0]) @ C8 @ np.array(v[0]) + np.array(u[1]) @ GM @ np.array(v[1]))
n8 = lambda u: int(np.array(u[0]) @ C8 @ np.array(u[0]))

# --- a full set of eight
for s in (0, 1):
    c = candidates([pl(r) for r in S8[s]])
    res[f'eight_set{s}_can_be_joined_by'] = len(c)
    log(f'set {s} of eight: vectors of E12 in the box that can join:', len(c))
v9 = R[S8[0]].sum(0)
res['eight_by_hand'] = {'sum_of_eight': v9.tolist(), 'norm': int(v9 @ C8 @ v9), 'E8_part_needed': 'a = (1/9) sum h, norm 72/81 = 8/9',
                        'sum_divisible_by_9': bool((v9 % 9 == 0).all()), 'gcd_of_coordinates': int(np.gcd.reduce(v9))}

# --- the five, six, seven: all candidates, then the largest sets
def grow_max(S, tlimit=150):
    """largest sets of places holding S: exact backtracking over the candidates (product +1 graph), with a time limit"""
    c = candidates(S)
    if not c: return {'candidates': 0, 'largest': len(S)}, []
    Ca = np.array([u[0] for u in c]); Cx = np.array([u[1] for u in c])
    P = Ca @ C8 @ Ca.T + Cx @ GM @ Cx.T
    adj = [set(np.nonzero(P[i] == 1)[0].tolist()) - {i} for i in range(len(c))]
    kinds = cnt((n8(u), int(np.array(u[1]) @ GM @ np.array(u[1])), int(sum(u[1]))) for u in c)
    best = [[]]; t0 = time.time(); done = [True]; hist = collections.Counter()
    def rec(cl, cand):
        if time.time() - t0 > tlimit:
            done[0] = False; return
        if not cand:
            hist[len(S) + len(cl)] += 1
            if len(cl) > len(best[0]): best[0] = list(cl)
            return
        if len(cl) + len(cand) <= len(best[0]) and len(best[0]) + len(S) >= 11: return
        for v in sorted(cand):
            rec(cl + [v], {w for w in cand if w > v and w in adj[v]})
    rec([], set(range(len(c))))
    info = {'candidates': len(c), 'candidates_by (norm of E8 part, q(x), T)': kinds, 'largest': len(S) + len(best[0]), 'search_complete': done[0],
            'maximal_sets_by_size (ordered search, each set once)': {str(k): v for k, v in sorted(hist.items())}}
    return info, [c[i] for i in best[0]]
starts = {'five': [pl(r) for r in H], 'six': [pl(r) for r in S8[0][:6]], 'seven': [pl(r) for r in S8[0][:7]]}
grown = {}
for name, S in starts.items():
    info, add = grow_max(S, tlimit=100)
    info['added'] = [[list(u[0]), list(u[1]), n8(u)] for u in add]
    res[f'grow_from_{name}'] = info; grown[name] = S + add
    log(name, {k: v for k, v in info.items() if k != 'added'}); log('   added:', info['added'])
save('D', res)

# --- sort E12's norm-2 vectors in the box over the largest grown set
def sort_over(S):
    Sa = np.array([s[0] for s in S]); Sx = np.array([s[1] for s in S]); m = len(S)
    PA = A @ C8 @ Sa.T; PX = box @ GM @ Sx.T
    c = collections.Counter(); total = 0
    for na in (0, 2, 4, 6, 8):
        ia = np.nonzero(NA == na)[0]; ix = np.nonzero(qb == 2 - na)[0]
        if not len(ia) or not len(ix): continue
        for chunk in np.array_split(ia, max(1, len(ia) // 500)):
            pat = PA[chunk][:, None, :] + PX[ix][None, :, :]
            pat = pat.reshape(-1, m); total += len(pat)
            small = (np.abs(pat) <= 1).all(1)
            p = (pat == 1).sum(1); n = (pat == -1).sum(1); two = (np.abs(pat) == 2).sum(1)
            isplace = ((pat == 2).sum(1) == 1) & ((pat == 1).sum(1) == m - 1)
            isopp = ((pat == -2).sum(1) == 1) & ((pat == -1).sum(1) == m - 1)
            c['place'] += int(isplace.sum()); c['opposite of a place'] += int(isopp.sum())
            for a, b in zip(p[small].tolist(), n[small].tolist()):
                c[(a, b)] += 1
            c['other (a product beyond +-1)'] += int((~small & ~isplace & ~isopp).sum())
    out = {'norm2_vectors_in_box': total, 'place': c.pop('place'), 'opposite of a place': c.pop('opposite of a place'), 'other (a product beyond +-1)': c.pop('other (a product beyond +-1)')}
    out['fills p, against n : count'] = {f'fills {a}, against {b}': v for (a, b), v in sorted(c.items())}
    out['C(m,k)'] = {str(k): comb(m, k) for k in range(m + 1)}
    return out
for name in ('five', 'seven'):
    S = grown[name]
    if len(S) > 8:
        G = np.array([[prod(u, v) for v in S] for u in S])
        assert (G == np.eye(len(S), dtype=int) + 1).all()
        res[f'sorting_over_grown_from_{name}'] = dict(m=len(S), **sort_over(S)); log('sorting over', len(S), 'places:', res[f'sorting_over_grown_from_{name}'])
# the E8 roots alone over the grown set (x = 0): how the 240 sort when some places have a part in M
S = grown['five']
if len(S) > 8:
    Sa = np.array([s[0] for s in S]); pat = R @ C8 @ Sa.T
    res['the_240_roots_over_grown_from_five'] = cnt(tuple(sorted(collections.Counter(row.tolist()).items())) for row in pat)

# --- E9: roots alpha + n delta; <alpha + n delta, beta + m delta> = <alpha, beta>
res['E9'] = {'by_hand': 'delta is null and has product 0 with every root and with itself, so <alpha + n delta, beta + m delta> = <alpha, beta>: a set of places of E9 '
                        'is a set of places of E8 with any levels n; a ninth would need an E8 root with product +1 with all eight: none (A_growth, 8: 0 can join). '
                        'delta itself: norm 0, product 0 with all eight: not a place, and not a three-filler either.',
             'roots_of_E8_joining_a_full_eight': 0}
save('D', res)
