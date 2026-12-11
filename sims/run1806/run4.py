"""Run 1806 part 4: larger orbit sweep (rule for >=3-link supports), the electron's places, the meeting table. Run from repo root."""
import sys, itertools, json
src = open('sims/run1806/run.py').read().split('# ---- item 1: index')[0]
exec(src)
from collections import Counter, defaultdict
OUT = {}
def P(*a): print(*a); sys.stdout.flush()
# ---- A. orbit sweep: dominant weights up to norm 20
import sympy as sp
G8 = sp.Matrix(8, 8, lambda i, j: 2 if i == j else (-1 if E8idx[j] in NB[E8idx[i]] else 0))
G8i = [[int(x) for x in row] for row in G8.inv().tolist()]
def coords(p):
    c = [sum(G8i[i][j]*p[j] for j in range(8)) for i in range(8)]
    v = [0]*N
    for i, k in enumerate(E8idx): v[k] = c[i]
    return tuple(v), sum(p[i]*c[i] for i in range(8))
reps = []
for p in itertools.product(range(0, 3), repeat=8):
    if sum(p) == 0 or sum(p) > 4: continue
    v, nm = coords(p)
    if nm <= 20: reps.append((nm, p, v))
reps.sort()
B = 6
X = list(itertools.product(range(-B, B+1), repeat=4))
byn = defaultdict(list)
for c in X: byn[lnorm(c)].append(c)
rows = []
P("A. orbit sweep: dominant weights (nonzero, sum p<=4, entries<=2) with norm<=20")
for nm, p, l in reps:
    cand = byn[2 - nm]
    real = [c for c in cand if classify(add(l, link(c))) == 'real']
    sup = Counter(sum(1 for t in c if t) for c in real)
    even = all(t % 2 == 0 for t in p)
    q = (nm // 2) % 2
    cls = 'zero(2E8)' if even else ('root-class' if q == 1 else 'norm4-class')
    mx = max(sup) if sup else 0
    cand_sup = Counter(sum(1 for t in c if t) for c in cand)
    P(" norm %2d p=%s class=%-11s cand %3d real %3d support-sizes %s  (max support among candidates %s)" % (nm, p, cls, len(cand), len(real), dict(sup), dict(cand_sup)))
    rows.append(dict(norm=nm, p=p, cls=cls, cand=len(cand), real=len(real), support=dict(sup)))
OUT['sweep'] = rows
# ---- B. the electron
from tower import e8, sixteen
Rt = e8.ROOTS
bmap = [0, 2, 3, 4, 5, 6, 7, 1]       # Lean E8idx order (0..6, 11) <- Bourbaki 0-based indices
def tolean(vb):
    v = [0]*N
    for pos, k in enumerate([0,1,2,3,4,5,6,11]): v[k] = int(vb[bmap[pos]])
    return tuple(v)
Rl = {tolean(r): r for r in Rt}
assert set(Rl) == roots, "tower roots map onto Lean-numbered E8 roots"
assert all(ip(tolean(a), tolean(b)) == e8.pair(a, b) for a in Rt[:40] for b in Rt)
# find e_L as in run 1802
COPYLAB = {1: (1, 0, 0), 2: (1, 1, 0), 3: (1, 1, 1), 4: (-3, -2, -1)}
c1 = [v for v in Rt if (v[5], v[6], v[7]) == (1, 0, 0)]
name1 = {v: sixteen.name_of(sixteen.plus_set(v)) for v in c1}
eLb = [v for v in c1 if name1[v] == 'e'][0]; ecb = [v for v in c1 if name1[v] == 'e^c'][0]
eL = tolean(eLb); eC = tolean(ecb)
P("\nB. e_L (Lean coords):", eL, " e^c:", eC, " <e_L,e^c> =", ip(eL, eC))
Bx = 7
Xb = list(itertools.product(range(-Bx, Bx+1), repeat=4))
res_real = [c for c in Xb if lnorm(c) == 0 and classify(add(eL, link(c))) == 'real']
res_real_nz = [c for c in res_real if any(c)]
P(" x null, box 7: e_L + x real for", len(res_real), "x (incl. 0); all are multiples of one link:", all(sum(1 for t in c if t) <= 1 for c in res_real),
  "; per link m values:", {j+1: sorted(c[j] for c in res_real_nz if c[j]) for j in range(4)})
nullall = [c for c in Xb if lnorm(c) == 0]
P(" null x total in box:", len(nullall))
imag = defaultdict(list)
for c in Xb:
    nx = lnorm(c)
    if nx < 0 and 2 + nx <= 0:
        st = classify(add(eL, link(c)))
        imag[(nx, st)].append(c)
P(" e_L + x for x time-like (norm x = -2,-4,-6): status counts")
for k in sorted(imag): P("   ", k, len(imag[k]))
# patterns of imaginary x for norm -2 (total norm 0)
patI = Counter(tuple(sorted((c), reverse=False)) for c in imag.get((-2, 'imag'), []))
P(" x of norm -2 with e_L + x imaginary root (total norm 0), box 7: count", len(imag.get((-2, 'imag'), [])), " examples:", imag.get((-2, 'imag'), [])[:24])
P(" x of norm -2 with e_L + x NOT a root:", len(imag.get((-2, 'no'), [])))
# is e_L + x(norm -2) imaginary iff x = +-(n_i+n_j) or what: support/sign patterns
pt = Counter(tuple(sorted(abs(t) for t in c)) + (('pos' if all(t >= 0 for t in c) else ('neg' if all(t <= 0 for t in c) else 'mixed')),) for c in imag.get((-2, 'imag'), []))
P("   patterns (|c| sorted, sign class):", dict(pt))
pt2 = Counter(tuple(sorted(abs(t) for t in c)) + (('pos' if all(t >= 0 for t in c) else ('neg' if all(t <= 0 for t in c) else 'mixed')),) for c in imag.get((-2, 'no'), []))
P("   non-roots patterns:", dict(pt2))
OUT['electron'] = dict(eL=eL, null_real=len(res_real), single_link=True, imag_norm_m2=len(imag.get((-2, 'imag'), [])), no_norm_m2=len(imag.get((-2, 'no'), [])))
# ---- C. meetings
P("\nC. meeting table: (alpha + x) + (beta + y), x = m n_i, y = m' n_j, with both summands real (E9 stacks); sum status")
def status_sum(lam, x, y): return classify(add(lam, link([a+b for a, b in zip(x, y)])))
def unit(i, m): return tuple(m if j == i else 0 for j in range(4))
alpha = eL
beta_by_ip = {}
for r in R:
    beta_by_ip.setdefault(ip(alpha, r), r)
meet = {}
for ipv, beta in sorted(beta_by_ip.items()):
    lam = add(alpha, beta); nl = ip(lam, lam)
    cnt = defaultdict(Counter)
    ex = defaultdict(list)
    for i in range(4):
        for j in range(4):
            for m in range(-4, 5):
                for mp in range(-4, 5):
                    if m == 0 or mp == 0: continue
                    # both pieces must be real roots themselves
                    assert classify(add(alpha, link(unit(i, m)))) == 'real' and classify(add(beta, link(unit(j, mp)))) == 'real'
                    x = unit(i, m); y = unit(j, mp)
                    st = status_sum(lam, x, y)
                    key = 'same link' if i == j else 'two links'
                    cnt[key][st] += 1
                    if st in ('real', 'imag') and len(ex[(key, st)]) < 6: ex[(key, st)].append((i+1, m, j+1, mp))
    P(" <alpha,beta> =", ipv, " label sum norm", nl, {k: dict(v) for k, v in cnt.items()})
    for k, v in ex.items(): P("      ", k, v)
    meet[str(ipv)] = {k: dict(v) for k, v in cnt.items()}
OUT['meetings'] = meet
# meeting with the zero label: alpha and -alpha, all x,y (not only single-link), status of x+y
P(" alpha + (-alpha): label 0; x,y in X1 (single link multiples, |m|<=4): x+y real iff x+y = n_i - n_j:")
rr = []; ii = []
for i in range(4):
    for j in range(4):
        for m in range(-4, 5):
            for mp in range(-4, 5):
                if m == 0 or mp == 0: continue
                c = [a+b for a, b in zip(unit(i, m), unit(j, mp))]
                st = classify(link(c))
                if st == 'real': rr.append((i+1, m, j+1, mp))
                if st == 'imag': ii.append((i+1, m, j+1, mp))
P("   real:", len(rr), sorted(set((m, mp, i == j) for i, m, j, mp in rr)), " imaginary:", len(ii), "; examples", ii[:6])
json.dump(OUT, open('sims/run1806/results4.json', 'w'), indent=1, default=str)
