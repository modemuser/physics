"""run2153 part C: the four null links as 'places'.  M = Z^4 on the four links, form G_M = I - J (run 2139, run 2150:
n_i.n_i = 0, n_i.n_j = -1, signature (3,1); E12 = E8 + M has signature (11,1)).  The brief writes n_i.n_j = +1: that is
-G_M; both signs are tabulated where the sign matters."""
from common import *
from math import comb
GM = np.eye(4, dtype=np.int64) - np.ones((4, 4), dtype=np.int64)
E = np.eye(4, dtype=np.int64)
res = {'form': 'G_M = I - J: n_i.n_i = 0, n_i.n_j = -1 (run 2150 common.py); signature (3,1)', 'gram_links': GM.tolist(),
       'eigenvalues_of_I_minus_J': [1, 1, 1, -3]}
diffs = [(i, j) for i in range(4) for j in range(4) if i != j]
D = np.array([E[i] - E[j] for i, j in diffs])
GD = D @ GM @ D.T
res['twelve_differences'] = {'norms': cnt(np.diag(GD).tolist()), 'products_between_distinct': cnt(GD[np.triu_indices(12, 1)].tolist()),
                             'gram_equals_that_of_e_i_minus_e_j': bool((GD == D @ D.T).all())}
# root system: simple roots n1-n2, n2-n3, n3-n4
simple = np.array([E[0] - E[1], E[1] - E[2], E[2] - E[3]])
res['twelve_differences']['cartan_of_n1-n2,n2-n3,n3-n4'] = (simple @ GM @ simple.T).tolist()
res['twelve_differences']['root_system'] = 'A3 (12 roots, Cartan matrix of the chain of three), norm +2: space-like'
# closed under reflection? the only norm-2 vectors of M with T = 0
box = np.array(list(itertools.product(range(-2, 3), repeat=4)), dtype=np.int64)
q = np.einsum('ij,jk,ik->i', box, GM, box)
T = box.sum(1)
res['box'] = {'vectors': len(box), 'by_norm': cnt(q.tolist())}
res['twelve_differences']['all_norm2_with_T0_in_box'] = int(((q == 2) & (T == 0)).sum())
# closed threes among the twelve (a + b + c = 0, products -1 two by two)
key = {tuple(v): k for k, v in enumerate(D)}
th = set()
for a in range(12):
    for b in range(12):
        if GD[a, b] == -1:
            c = key.get(tuple(-(D[a] + D[b])))
            if c is not None:
                th.add(frozenset(min(k, key[tuple(-D[k])]) for k in (a, b, c)))
res['closed_threes_of_roots_among_twelve'] = len(th)
# NUCLEUS.md's count on k places, done on k links: the triples {v_i, v_j, v_i - v_j} and {v_i - v_j, v_j - v_l, v_l - v_i}
tab = {}
for k in (2, 3, 4):
    L = E[:k]
    mixed = [(i, j) for i, j in itertools.combinations(range(k), 2)]
    tri = list(itertools.combinations(range(k), 3))
    mixed_pattern = cnt((int(L[i] @ GM @ L[i]), int(L[j] @ GM @ L[j]), int((L[i] - L[j]) @ GM @ (L[i] - L[j])), int(L[i] @ GM @ L[j]),
                         int(L[i] @ GM @ (L[j] - L[i])), int(-L[j] @ GM @ (L[j] - L[i]))) for i, j in mixed)
    tab[k] = {'threes_with_two_links_and_their_difference': len(mixed), 'threes_of_three_differences': len(tri), 'total': len(mixed) + len(tri),
              'C(k,2)+C(k,3)': comb(k, 2) + comb(k, 3),
              'two_link_threes (norms of n_i, n_j, n_i-n_j; products n_i.n_j, n_i.(n_j-n_i), -n_j.(n_j-n_i))': mixed_pattern}
res['threes_on_k_links'] = tab
res['threes_on_k_links']['note'] = ('for a + b + c = 0 with a = n_i, b = -n_j, c = n_j - n_i: norms (0, 0, 2), products a.b = +1, a.c = -1, b.c = -1. '
                                    "E8's rule is norms (2, 2, 2) and products (-1, -1, -1). Only the C(k,3) threes of differences keep E8's rule.")
# sorting of M's vectors by products with the four links: <x, n_k> = x_k - T
prod = box @ GM            # column k: <x, n_k>
sort = {}
for nrm in (0, 2, -2):
    rows = collections.Counter()
    for v, pr in zip(box[q == nrm], prod[q == nrm]):
        if not v.any(): continue
        rows[tuple(sorted(int(p) for p in pr))] += 1
    sort[str(nrm)] = {str(k): v for k, v in sorted(rows.items())}
res['sorting_by_products_with_links (|c_i| <= 2; sorted products: count)'] = sort
# named classes, as inside the pixel
def named(v):
    pr = sorted(int(p) for p in v @ GM)
    c = collections.Counter(pr)
    if set(pr) <= {-1, 0, 1}:
        p, n = c.get(1, 0), c.get(-1, 0)
        if p == 1 and n == 1: return 'like a mover (+1, -1, 0, 0)'
        if n == 0: return f'fills {p}'
        if p == 0: return f'against {n}'
        return f'mixed +{p} -{n}'
    return 'has a product beyond +-1'
nm = {}
for nrm in (0, 2, -2):
    c = collections.defaultdict(list)
    for v in box[q == nrm]:
        if v.any(): c[named(v)].append(v.tolist())
    nm[str(nrm)] = {k: {'count': len(v), 'vectors': v if len(v) <= 12 else v[:6] + ['...']} for k, v in sorted(c.items())}
res['named_classes_in_box'] = nm
# the unique solutions by hand, checked: fills three (one 0) <=> x = -n_k ; fills all four <=> none integral
res['fills_three_exactly'] = [v.tolist() for v in box if sorted((v @ GM).tolist()) == [0, 1, 1, 1]]
res['fills_two'] = [(v.tolist(), int(v @ GM @ v)) for v in box if sorted((v @ GM).tolist()) == [0, 0, 1, 1]]
res['fills_one'] = [(v.tolist(), int(v @ GM @ v)) for v in box if sorted((v @ GM).tolist()) == [0, 0, 0, 1]]
res['fills_four'] = [(v.tolist(), int(v @ GM @ v)) for v in box if sorted((v @ GM).tolist()) == [1, 1, 1, 1]]
res['by_hand'] = ('<x, n_k> = x_k - T, T = sum x. Products (p_1..p_4) given: T = sum(p) + 4T, so T = -sum(p)/3 must be whole, x_k = p_k + T, '
                  'and the norm is sum x_k^2 - T^2 = sum p_k^2 - sum(p)^2/3. So a pattern of products fixes the vector and exists iff 3 divides sum(p): '
                  'fills three: sum 3, T = -1, x = -n_k (norm 0); fills two or one: none; fills four: none; mover-like (+1, -1, 0, 0): n_i - n_j (norm 2); '
                  'against three: +n_k. Unlike E8 over eight places, the pattern decides the vector: every class has at most one member per pattern.')
save('C', res)
for k, v in res.items(): log(k, json.dumps(v, default=str)[:1500])
