"""run2153 part D, second script (written after partD.py's output, same rules): with eleven places in E12 the sorting can be
done without a box. A norm-2 vector v is fixed by its products p_k = <v, s_k> with the eleven places up to its part along w,
the one direction orthogonal to all eleven (time-like): v = sum_k c_k s_k + t w, c = p - sum(p)/12,
<v,v> = sum p^2 - (sum p)^2/12 + t^2 <w,w> = 2. All patterns p in {-1,0,1}^11 are tried; exact rationals."""
from common import *
from fractions import Fraction as F
from math import comb, isqrt
import sympy
GM = np.eye(4, dtype=np.int64) - np.ones((4, 4), dtype=np.int64)
G12 = np.zeros((12, 12), dtype=np.int64); G12[:8, :8] = C8; G12[8:, 8:] = GM
D = json.load(open(os.path.join(HERE, 'results.json')))['D']
S8 = np.load(os.path.join(HERE, 'sets.npy')).tolist()
S = [list(R[r]) + [0, 0, 0, 0] for r in S8[0][:5]] + [u[0] + u[1] for u in D['grow_from_five']['added']]
S = np.array(S, dtype=np.int64); m = len(S); assert m == 11
assert (S @ G12 @ S.T == np.eye(11, dtype=np.int64) + 1).all()
ns = sympy.Matrix((S @ G12).tolist()).nullspace(); assert len(ns) == 1
w = ns[0] * sympy.ilcm(*[x.q for x in ns[0]]); w = np.array([int(x) for x in w], dtype=np.int64); w //= np.gcd.reduce(w)
ww = int(w @ G12 @ w)
res = {'eleven_places': S.tolist(), 'w': w.tolist(), '<w,w>': ww, 'det_of_Gram_I+J_on_11': 12, 'det_E12': -3,
       'index_of_A11+Zw_in_E12': isqrt(12 * (-ww) // 3)}
log('w', w.tolist(), 'norm', ww, 'index', res['index_of_A11+Zw_in_E12'])
found = collections.Counter(); ex = {}
for p in itertools.product((-1, 0, 1), repeat=11):
    sp = sum(p); pn = sum(x * x for x in p)
    rem = F(2) - (pn - F(sp * sp, 12))            # = t^2 <w,w>
    t2 = rem / ww
    if t2 < 0: continue
    num, den = t2.numerator, t2.denominator
    if isqrt(num) ** 2 != num or isqrt(den) ** 2 != den: continue
    t = F(isqrt(num), isqrt(den))
    base = [sum(F(12 * p[k] - sp, 12) * int(S[k][i]) for k in range(11)) for i in range(12)]
    for sg in ((1,) if t == 0 else (1, -1)):
        v = [base[i] + sg * t * int(w[i]) for i in range(12)]
        if all(x.denominator == 1 for x in v):
            key = (p.count(1), p.count(-1)); found[key] += 1
            ex.setdefault(str(key), [int(x) for x in v])
tab = {f'fills {a}, against {b}': {'count': c, 'C(11,a)*C(11-a,b)': comb(11, a) * comb(11 - a, b), 'example': ex[str((a, b))]} for (a, b), c in sorted(found.items())}
res['all_norm2_vectors_of_E12_with_products_in_{-1,0,1}_with_the_eleven'] = tab
res['total'] = sum(found.values())
for k, v in tab.items(): log(k, v['count'], v['C(11,a)*C(11-a,b)'], v['example'])
log('total', res['total'])
# the same test on E8's eight places as a check of the method (no w: rank 8): patterns p in {-1,0,1}^8, c = p - sum(p)/9
S8a = R[S8[0]]; chk = collections.Counter()
for p in itertools.product((-1, 0, 1), repeat=8):
    sp = sum(p)
    if sum(x * x for x in p) * 9 - sp * sp != 18: continue
    v = [sum(F(9 * p[k] - sp, 9) * int(S8a[k][i]) for k in range(8)) for i in range(8)]
    if all(x.denominator == 1 for x in v): chk[(p.count(1), p.count(-1))] += 1
res['check_on_E8_eight_places'] = {f'fills {a}, against {b}': c for (a, b), c in sorted(chk.items())}
log('check on E8:', res['check_on_E8_eight_places'])
save('D2', res)
