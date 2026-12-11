"""Run 1795: objects that are at rest in several four-link kinds of E16 at once, and what we read of them. Exact (sympy).
Eight null links n_1..n_8, Gram 1 - J. Ours: S = {1,2,3,4}; w_A = sum of ours. A kind B has rest direction w_B = sum of its links.
An object with world-volume  R w_A + V  (V a space-like subspace, zero-sum combinations of links) is at rest in kind B iff
w_B - w_A lies in V; it is localised in our space iff V meets our space (zero-sum vectors supported on S) only in 0.
Reading: at our event p (in our copy through the origin), the copy of kind B through p cuts the object in a line along w_B;
we read B's field at the distance, in B's own space, from p to that line."""
import sympy as sp, itertools, json
G = sp.eye(8) - sp.ones(8, 8)
e = lambda i: sp.Matrix([1 if j == i else 0 for j in range(8)])
ind = lambda S: sp.Matrix([1 if j in S else 0 for j in range(8)])
ip = lambda a, b: sp.expand((a.T*G*b)[0])
S = (0, 1, 2, 3); wA = ind(S)
kinds = [B for B in itertools.combinations(range(8), 4) if B != S]
dB = {B: ind(B) - wA for B in kinds}
Aspace = [e(0)-e(3), e(1)-e(3), e(2)-e(3)]
def analyse(Vbasis, name):
    V = sp.Matrix.hstack(*Vbasis)
    assert sp.Matrix.hstack(V, *Aspace).rank() == V.rank() + 3, 'V meets our space'
    inV = [B for B in kinds if sp.Matrix.hstack(V, dB[B]).rank() == V.rank()]
    a = sp.symbols('a1:5'); p = sum((a[i]*e(i) for i in range(4)), sp.zeros(8, 1))
    ours = sp.expand(ip(p, p) - ip(p, wA)**2/ip(wA, wA))               # our own squared distance from our centre line
    ok = []
    for B in inV:
        lam = sp.Symbol('lam'); mu = sp.symbols(f'm0:{V.shape[1]}'); beta = sp.symbols('b0:4')
        obj = lam*wA + V*sp.Matrix(mu); cut = p + sum((beta[k]*e(B[k]) for k in range(4)), sp.zeros(8, 1))
        sol = sp.solve(list(obj - cut), list(mu) + list(beta), dict=True)[0]      # a line, parametrised by lam
        b = (cut - p).subs(sol); wB = ind(B)
        d2 = sp.expand(ip(b, b) - ip(b, wB)**2/ip(wB, wB))                         # squared distance in B's space
        ok.append((B, sp.simplify(d2 - ours) == 0, len(set(B) & set(S))))
    return dict(name=name, dimV=V.rank(), kinds_at_rest=len(inV), by_shared_links={k: sum(1 for _, _, s in ok if s == k) for k in (3, 2, 1, 0)},
                distance_equal_for_all=all(x for _, x, _ in ok), kinds=[[i+1 for i in B] for B in inV])
out = []
out.append(analyse([e(3)-e(4)], 'one direction n4 - n5'))
out.append(analyse([e(3)-e(j) for j in (4, 5, 6, 7)], 'four directions n4 - n_j'))
out.append(analyse([e(i)-e(i+4) for i in range(4)], 'pairing 1-5, 2-6, 3-7, 4-8'))
# the bound: V meets our space only in 0, so the projection to the outside coordinates is one-to-one on V; d_B projects to the
# indicator of B's outside links J, so V holds at most one d_B for each non-empty J: at most 15. Check all 24 pairings reach 15.
cnt = []
for perm in itertools.permutations(range(4)):
    V = sp.Matrix.hstack(*[e(perm[i]) - e(i+4) for i in range(4)])
    cnt.append(sum(1 for B in kinds if sp.Matrix.hstack(V, dB[B]).rank() == 4))
out.append(dict(name='all 24 pairings', counts=sorted(set(cnt))))
# the distance form itself: our squared distance as a function of a_i, to compare with the paper's |x|^2
a = sp.symbols('a1:5'); p = sum((a[i]*e(i) for i in range(4)), sp.zeros(8, 1))
out.append(dict(name='our squared distance', form=str(sp.factor(sp.expand(ip(p, p) - ip(p, wA)**2/ip(wA, wA))*4))+' / 4'))
for o in out: print(o)
json.dump(out, open(__file__.replace('run.py', 'results.json'), 'w'), indent=1, default=str)
