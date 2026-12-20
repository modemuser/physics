"""run2348: the neutrino-layer lead in code; the framework's pair form fills the slots."""
import itertools, json
import numpy as np
from physics import e8
from physics.nuclei import slots as S

out = {}
nu = S.neutrinos(); pr = S.protons(); ne = S.neutrons()
print("1. slots read from the roots")
for name, rs in (("neutrino", nu), ("proton", pr), ("neutron", ne)):
    sl = [S.slot(r) for r in rs]
    print(f"   {name:8s}: {len(rs)} roots on {len(set(sl))} distinct pairs of places")
    assert len(set(sl)) == 10
print("2. disjointness from products")
for name, rs in (("neutrino", nu), ("proton", pr), ("neutron", ne)):
    ok = all((e8.inner(a, b) == 0) == S.disjoint(S.slot(a), S.slot(b)) for a in rs for b in rs if a != b)
    vals = sorted({(S.disjoint(S.slot(a), S.slot(b)), e8.inner(a, b)) for a in rs for b in rs if a != b})
    print(f"   {name:8s}: product 0 exactly on disjoint pairs: {ok}; (disjoint, product) seen {vals}")
pn = sorted({(len(S.slot(a) & S.slot(b)), e8.inner(a, b)) for a in pr for b in ne})
print(f"   proton-neutron (shared places, product): {pn}")
print("3. layers from one root under 'product 0'")
for name, rs in (("neutrino", nu), ("proton", pr)):
    L = S.layers(rs[0], rs); print(f"   {name:8s}: layers {L}, running {list(np.cumsum(L))}, twice {list(2*np.cumsum(L))}")
    out[f"layers_{name}"] = L

def scan(roots, k, day):
    G = S.day_gram(roots) if day else S.gram(roots)
    X = np.array(list(itertools.product(range(k + 1), repeat=len(roots))))
    c = np.einsum("ni,ij,nj->n", X, G, X); n = X.sum(1)
    E = [int(c[n == m].min()) for m in range(0, k * len(roots) + 1)]
    return E

print("4-5. lowest cost for n of one kind, each root at most k times (k = 2: two a slot)")
for lab, roots in (("protons", pr), ("neutrinos", nu)):
    for k in (1, 2):
        for day in (False, True):
            E = scan(roots, k, day)
            d2 = [E[m + 1] - 2 * E[m] + E[m - 1] for m in range(1, len(E) - 1)]
            sep = [E[m] - E[m - 1] for m in range(1, len(E))]
            big = [m for m in range(1, len(E) - 1) if d2[m - 1] == max(d2)]
            print(f"   {lab}, k={k}, {'day overlap' if day else '|S|^2'}:")
            print(f"      E(n) = {E}")
            print(f"      cost of the n-th member = {sep}")
            print(f"      second difference at n=1.. = {d2}; largest at n = {big}")
            out[f"{lab}_k{k}_{'day' if day else 'pair'}"] = {"E": E, "d2": d2}
json.dump(out, open("sims/run2348/results.json", "w"), indent=1)

print("6. a hop between disjoint slots (the Higgs-type relation), with and without the bracket's signs")
from physics.particles.feynman import eps
for lab, roots in (("protons", pr), ("neutrinos", nu)):
    n = len(roots); A = np.zeros((n, n)); As = np.zeros((n, n))
    for i in range(n):
        for j in range(n):
            if i != j and S.disjoint(S.slot(roots[i]), S.slot(roots[j])):
                A[i, j] = 1
                # through the root that joins them: roots[j] - roots[i] is not a root; go via the place k outside both
                k = ({0, 1, 2, 3, 4} - S.slot(roots[i]) - S.slot(roots[j])).pop()
                h = S.places()[k]
                d1 = tuple(x - y for x, y in zip(h, roots[i]))   # a -> h
                d2 = tuple(x - y for x, y in zip(roots[j], h))   # h -> b
                ok1 = d1 in set(e8.ROOTS); ok2 = d2 in set(e8.ROOTS)
                As[i, j] = (eps(d1, roots[i]) if ok1 else 0) * (eps(d2, h) if ok2 else 0)
    w = np.round(np.linalg.eigvalsh(A), 6); print(f"   {lab}: unsigned levels {sorted(set(w))} multiplicities {[int((w==x).sum()) for x in sorted(set(w))]}")
    Ssym = (As + As.T) / 2
    w2 = np.round(np.linalg.eigvalsh(Ssym), 6); print(f"   {lab}: signed (bracket) nonzero entries {int((As!=0).sum())}, symmetric {np.allclose(As, As.T)}, levels {sorted(set(w2))} multiplicities {[int((w2==x).sum()) for x in sorted(set(w2))]}")
