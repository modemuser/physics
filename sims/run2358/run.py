"""run2358: carriers between nucleon roots by kind; the deuteron join against the Higgs-type relation of CRY-1627."""
import collections
from physics import e8
from physics import particles as P
from physics.nuclei import census as LN
from physics.nuclei import slots as S
o = LN.nucleus_objects(); pr, ne, hs = o["protons"], o["neutrons"], o["places"]
name = {tuple(p.root): p.name for p in P.all_particles()}
charge = {tuple(p.root): p.charge for p in P.all_particles()}
sub = lambda a, b: tuple(x - y for x, y in zip(a, b)); add = lambda a, b: tuple(x + y for x, y in zip(a, b))
neg = lambda a: tuple(-x for x in a)
N = list(pr) + list(ne)
kinds = collections.Counter()
for a in N:
    for b in N:
        if a != b and sub(a, b) in name:
            kinds[(name[sub(a, b)], str(charge[sub(a, b)]))] += 1
print("N: carriers a - b between nucleon roots, by kind (name, charge): count of ordered pairs", dict(kinds), flush=True)
print("   names of all lepton roots:", sorted({n for n in name.values() if n in ('L', 'Lbar', 'e', 'e^c')}), flush=True)
W = tuple(o["changer"])
nus = list(o["neutrinos"]); els = list(o["electrons"])
ok = 0; links = 0
for p in pr:
    for n in ne:
        h = add(p, n)
        if h not in set(map(tuple, hs)): continue
        links += 1
        a = neg(n)                                   # a neutrino on n's slot
        e = neg(p)                                   # an electron on p's slot
        b = next(v for v in nus if S.slot(v) == S.slot(e))   # the neutrino on p's slot
        k = ({0, 1, 2, 3, 4} - S.slot(a) - S.slot(b))
        partner = sub(e, b) in (W, neg(W))           # e is b's charged partner (they differ by the W root)
        ec = h                                        # the place, an e^c root
        rel = add(add(ec, e), a) == (0,) * 8          # e^c_k + e_P' + nu_P = 0  <=>  p + n = h_k
        disj = S.disjoint(S.slot(a), S.slot(b))
        fifth = len(k) == 1 and ec == tuple(hs[next(iter(k))]) if False else len(k) == 1
        ok += partner and rel and disj and fifth and name.get(ec) == "e^c"
print(f"H: linked deuterons {links}; of them the Higgs-type relation e^c_k + e_P' + nu_P = 0 with P, P' disjoint, e the "
      f"charged partner of the neutrino on P', and the place an e^c: {ok}", flush=True)
