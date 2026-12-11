"""Verify exact integers for H1, H2, H3 using src/python/physics/ and run1950 logic."""
from collections import Counter, defaultdict
from fractions import Fraction
import sys
sys.path.insert(0, ".")
from physics import e8, labels, tick

# H1: 40 colourless weak doublets with |Y|=1/2
doublets = [r for r in e8.ROOTS if (lab := labels.tick_frame_label(r)).colour == "1" and abs(lab.T3) == Fraction(1, 2) and abs(lab.Y) == Fraction(1, 2)]
print("H1 total colourless weak doublets |Y|=1/2:", len(doublets))
kinds = Counter(labels.tick_frame_label(r).kind for r in doublets)
print("  kinds:", kinds)
neutral = [r for r in doublets if labels.tick_frame_label(r).charge == 0]
print("H1 neutral doublets:", len(neutral), "kinds:", Counter(labels.tick_frame_label(r).kind for r in neutral))
gen_neutral = [r for r in neutral if all(p != 4 for p in labels.tick_frame_label(r).generation[1])]
print("H1 generation-crossing neutral (no X=4):", len(gen_neutral))
print("  pairs on neutral:", sorted((labels.tick_frame_label(r).generation, labels.tick_frame_label(r).kind, tick.counts(r), tick.day_sum(r)) for r in neutral))

# H1 orbit length under W & ring projections P1, P2, P3, P5 (scaled ints as in TheReadersRings)
W = tick.tick_matrix()
def mat_mul_vec(M, v):
    return tuple(sum(M[i][j] * v[j] for j in range(8)) for i in range(8))
seen_orbs = []
visited = set()
for r in neutral:
    if r in visited:
        continue
    orb = []
    cur = r
    for _ in range(30):
        if cur in orb:
            break
        orb.append(cur)
        visited.add(cur)
        cur = mat_mul_vec(W, cur)
    seen_orbs.append((len(orb), orb))
print("H1 orbits of neutral under W:", [len(o) for _, o in seen_orbs])

# Ring polynomials & projections: check ring_proj as in TheReadersRings / FivePolynomials?
# Wait: compute P1, P2, P3, P5 norm^2 via powers of W: actually just check src/python/physics/ or Batch27/TheReadersRings.lean!
# Let's check H2: a + b + h = 0 for h in neutral (12 gen-crossing and 20 all neutral)
root_set = set(e8.ROOTS)
def add(a, b): return tuple(x + y for x, y in zip(a, b))
def neg(a): return tuple(-x for x in a)

for label_name, lkind, rkind in [("e", "L", "e^c"), ("d", "Q", "d^c"), ("u", "Q", "u^c"), ("nu", "L", "nu^c/singlet")]:
    ls = [r for r in e8.ROOTS if labels.tick_frame_label(r).kind == lkind]
    rs = [r for r in e8.ROOTS if labels.tick_frame_label(r).kind == rkind]
    pairs_20 = []
    pairs_12 = []
    for a in ls:
        for b in rs:
            h = neg(add(a, b))
            if h in neutral:
                la = labels.tick_frame_label(a).generation
                lb = labels.tick_frame_label(b).generation
                lh = labels.tick_frame_label(h).generation
                pairs_20.append((la, lb, lh))
                if h in gen_neutral:
                    pairs_12.append((la, lb, lh))
    print(f"H2 {label_name}: total joins via 20 neutral = {len(pairs_20)}, via 12 gen-neutral = {len(pairs_12)}")
    if label_name == "nu":
        print("  nu sample tl:", pairs_20[:8])
    else:
        print("  sample tl:", pairs_20[:5])

# H3: M_t(L, R^c) for charged kinds e, d, u across every pair of places (0..3 or 0..4)
def inner(a, b): return e8.inner(a, b)
for label_name, lkind, rkind, qL, qR in [
    ("e", "L", "e^c", Fraction(-1), Fraction(1)),
    ("d", "Q", "d^c", Fraction(-1, 3), Fraction(1, 3)),
    ("u", "Q", "u^c", Fraction(2, 3), Fraction(-2, 3)),
]:
    ls = [r for r in e8.ROOTS if labels.tick_frame_label(r).kind == lkind and labels.tick_frame_label(r).charge == qL]
    rs = [r for r in e8.ROOTS if labels.tick_frame_label(r).kind == rkind and labels.tick_frame_label(r).charge == qR]
    hists = set()
    seqs = defaultdict(list)
    for a in ls:
        for b in rs:
            seq = []
            cur = a
            for _ in range(30):
                seq.append(inner(cur, b))
                cur = mat_mul_vec(W, cur)
            hists.add(tuple(sorted(Counter(seq).items())))
            seqs[tuple(sorted(Counter(seq).items()))].append((labels.tick_frame_label(a).generation, labels.tick_frame_label(b).generation))
    print(f"H3 {label_name} (|L|={len(ls)}, |R^c|={len(rs)}): distinct hists = {hists}")
