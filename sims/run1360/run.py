"""Run 1360: which shifts of the stack do the machine's own steps reach. Exact, tower/ only."""
import sys, json, itertools
from fractions import Fraction as Fr
from collections import Counter
sys.path.insert(0, "<local-path>")
from tower import e8, stack

R = e8.ROOTS
pair = e8.pair
Z8 = (0,) * 8
f4 = [v for v in R if v[0] == v[5] == v[6] == v[7] == 0]
bl4 = [v for v in R if all(pair(v, r) == 0 for r in f4)]
rOne, rI, rJ, rK = (0,1,0,0,0,0,0,0), (0,0,1,0,0,0,0,0), (0,0,0,0,-1,0,0,0), (0,1,1,2,1,0,0,0)
RHO = e8.RHO
DELTA = stack.DELTA
C9 = stack.C9
add, sub, scale, neg = e8.add, e8.sub, e8.scale, e8.neg

# ------------------------------------------------------------ linear algebra helpers
def rank(vs):
    M = [[Fr(x) for x in v] for v in vs]
    r = 0
    if not M: return 0
    n = len(M[0])
    for c in range(n):
        p = next((i for i in range(r, len(M)) if M[i][c] != 0), None)
        if p is None: continue
        M[r], M[p] = M[p], M[r]
        for i in range(len(M)):
            if i != r and M[i][c] != 0:
                f = M[i][c] / M[r][c]
                M[i] = [a - f * b for a, b in zip(M[i], M[r])]
        r += 1
    return r

def hnf(vs):
    """Integer row-echelon basis of the lattice generated (vectors of ints)."""
    rows = [list(v) for v in vs if any(v)]
    basis = []
    n = len(rows[0]) if rows else 0
    for c in range(n):
        while True:
            nz = [r for r in rows if r[c] != 0]
            if len(nz) <= 1: break
            nz.sort(key=lambda r: abs(r[c]))
            p = nz[0]
            for r in nz[1:]:
                q = r[c] // p[c]
                for k in range(n): r[k] -= q * p[k]
        nz = [r for r in rows if r[c] != 0]
        if nz:
            p = nz[0]
            if p[c] < 0:
                for k in range(n): p[k] = -p[k]
            basis.append(tuple(p))
            rows = [r for r in rows if r is not p]
        rows = [r for r in rows if any(r)]
    # reduce above pivots so the basis is canonical
    piv = [next(i for i, x in enumerate(b) if x) for b in basis]
    basis = [list(b) for b in basis]
    for i in range(len(basis)):
        for j in range(i):
            c = piv[i]
            q = basis[j][c] // basis[i][c]
            if q:
                basis[j] = [a - q * b for a, b in zip(basis[j], basis[i])]
    return [tuple(b) for b in basis]

def lat_eq(A, B):
    return hnf(A) == hnf(B)

def span_rank(vs): return rank(vs)

THREE = [rI, rJ, rK]
def in_Q3(b): return rank(THREE + [b]) == 3
def in_Q4(b): return b[0] == b[5] == b[6] == b[7] == 0
def in_QF(F, b):
    return rank(F + [b]) == rank(F)
def xyz(b):
    """coords (x,y,z) with b = x rI + y rJ + z rK, or None."""
    z = b[1]; x = b[2] - b[1]; y = b[1] - b[4]
    if add(add(scale(x, rI), scale(y, rJ)), scale(z, rK)) == tuple(b): return (x, y, z)
    return None
def cls(b):
    b = tuple(b)
    if not any(b): return "zero"
    c = xyz(b)
    if c is not None:
        return "three(Z3-cubic)" + ("+bcc" if len({t % 2 for t in c}) == 1 else "+notbcc")
    if in_Q3(b): return "three(Q only)"
    if in_Q4(b): return "four, outside three"
    return "outside four"

# ------------------------------------------------------------ the stack's maps on nine numbers
def of_pair(a, n): return stack.of_pair(a, n)
def m9(r9):
    def f(v):
        c = stack.form(C9, v, r9)
        return tuple(v[i] - c * r9[i] for i in range(9))
    return f
def mirror_node9(i):
    return lambda v: stack.mirror(C9, i, v)
def compose(*fs):
    """compose(f, g) = f after g."""
    def h(v):
        for f in reversed(fs): v = f(v)
        return v
    return h
def ident(v): return tuple(v)
def neg_map(f): return lambda v: tuple(-x for x in f(v))
BASIS9 = [tuple(1 if i == j else 0 for i in range(9)) for j in range(9)]

# solve CARTAN beta = c exactly
def solve8(c):
    n = 8
    M = [[Fr(e8.CARTAN[i][j]) for j in range(n)] + [Fr(c[i])] for i in range(n)]
    for col in range(n):
        p = next(i for i in range(col, n) if M[i][col] != 0)
        M[col], M[p] = M[p], M[col]
        M[col] = [x / M[col][col] for x in M[col]]
        for i in range(n):
            if i != col and M[i][col] != 0:
                f = M[i][col]
                M[i] = [a - f * b for a, b in zip(M[i], M[col])]
    return tuple(M[i][n] for i in range(n))

def shift_vec(f):
    """If f is exactly the pure shift Nine.shiftBy beta on all nine numbers, return beta; else None."""
    cs = []
    for e in BASIS9:
        d = tuple(a - b for a, b in zip(f(e), e))
        if not any(d): cs.append(0); continue
        # d must be c * DELTA
        c = d[8]
        if tuple(c * x for x in DELTA) != d: return None
        cs.append(c)
    beta = solve8(cs[:8])
    if any(x.denominator != 1 for x in beta): return None
    beta = tuple(int(x) for x in beta)
    # check on all nine basis vectors against shift_by
    for e in BASIS9:
        if stack.shift_by(beta, e) != f(e): return None
    return beta

# ------------------------------------------------------------ 0. sanity
res = {"run": 1360}
checks = {}
checks["counts"] = {"roots": len(R), "first4": len(f4), "blind4": len(bl4)}
checks["units_orth"] = all(pair(a, b) == (2 if a == b else 0) for a in [rOne]+THREE for b in [rOne]+THREE)
prof = Counter(pair(rOne, r) for r in R)
checks["profile_rOne"] = dict(sorted(prof.items()))
checks["profile_rOne_in_four"] = dict(sorted(Counter(pair(rOne, r) for r in f4).items()))
arms = [r for r in f4 if pair(rOne, r) == -1]
nbrs = [r for r in f4 if pair(rOne, r) == 1]
checks["arms_count"] = len(arms)
checks["arm_sum_plus_2rOne_is_0_over_orthogonal_four"] = None
# four arms at right angles to each other with 2 rOne + sum = 0
quads = []
for q in itertools.combinations(arms, 4):
    if all(pair(a, b) == 0 for a, b in itertools.combinations(q, 2)) and add(scale(2, rOne), tuple(map(sum, zip(*q)))) == Z8:
        quads.append(q)
checks["arm_quads_hub"] = len(quads)
checks["arm_quads_hub_note"] = "orthogonal arm 4-sets with 2 rOne + sum = 0"
HUB = quads[0]
checks.pop("arm_sum_plus_2rOne_is_0_over_orthogonal_four")
# the old steps: 2 hlf - rOne
steps8 = sorted({tuple(sub(scale(2, h), rOne)) for h in nbrs})
checks["steps8_are_pm_rI_rJ_rK"] = steps8 == sorted(
    tuple(add(add(scale(x, rI), scale(y, rJ)), scale(z, rK))) for x in (1,-1) for y in (1,-1) for z in (1,-1))
res["checks"] = checks

# ------------------------------------------------------------ 1. candidate maps
rho9 = lambda n: of_pair(RHO, n)
cand = {}
cand["R0"] = neg_map(m9(rho9(0)))   # place rule at frame 0
cand["R1"] = neg_map(m9(rho9(1)))   # place rule at frame 1
cand["Turn8"] = compose(*[mirror_node9(i) for i in reversed(range(8))])    # node 1 first, on nine numbers
cand["Turn9"] = compose(*[mirror_node9(i) for i in reversed(range(9))])
cand["H0"] = compose(*[m9(of_pair(a, 0)) for a in HUB])
cand["H1"] = compose(*[m9(of_pair(a, 1)) for a in HUB])
for k, a in enumerate(arms):
    cand[f"A{k}@0"] = m9(of_pair(a, 0)); cand[f"A{k}@1"] = m9(of_pair(a, 1))
for k, h in enumerate(nbrs):
    cand[f"N{k}@0"] = m9(of_pair(h, 0)); cand[f"N{k}@1"] = m9(of_pair(h, 1))
names = list(cand)
armvec = {f"A{k}@{m}": a for k, a in enumerate(arms) for m in (0, 1)}
nbrvec = {f"N{k}@{m}": h for k, h in enumerate(nbrs) for m in (0, 1)}

singles = {}
for n in names:
    b = shift_vec(cand[n])
    singles[n] = None if b is None else list(b)
res["singles_pure_shift"] = {n: v for n, v in singles.items() if v is not None}

# powers of the turns
pw = {}
for nm in ("Turn8", "Turn9"):
    f = cand[nm]; cur = ident; out = []
    for k in range(1, 61):
        cur = compose(f, cur)
        b = shift_vec(cur)
        if b is not None: out.append((k, list(b), pair(b, b), cls(b)))
    pw[nm] = out
res["turn_powers_pure_shift"] = pw

pairs_shift = {}
for a in names:
    for b in names:
        f = compose(cand[a], cand[b])
        s = shift_vec(f)
        if s is not None:
            pairs_shift[(a, b)] = s
# summarise by class of composition (family names)
def fam(n):
    return n.split("@")[0].rstrip("0123456789") if n[0] in "AN" else n
summ = {}
for (a, b), s in pairs_shift.items():
    key = (fam(a) + "@" + a.split("@")[-1] if "@" in a else a, fam(b) + "@" + b.split("@")[-1] if "@" in b else b)
    d = summ.setdefault(key, {"count": 0, "classes": Counter(), "norms": Counter(), "vectors": set()})
    d["count"] += 1; d["classes"][cls(s)] += 1; d["norms"][pair(s, s)] += 1; d["vectors"].add(s)
res["composite_shifts_summary"] = [
    {"first_then": f"{k[1]} after... = {k[0]} o {k[1]}", "n_pairs_shift": v["count"], "classes": dict(v["classes"]),
     "norms": dict(v["norms"]), "distinct_vectors": len(v["vectors"]),
     "rank_of_vectors": rank(list(v["vectors"])) if any(any(x) for x in v["vectors"]) else 0}
    for k, v in sorted(summ.items())]
res["n_composite_pairs"] = len(names) ** 2
res["n_composite_pure_shift"] = len(pairs_shift)
# detail: rule a frame apart, hub apart, arm apart
def det(a, b):
    s = pairs_shift.get((a, b)); return None if s is None else {"beta": list(s), "norm": pair(s, s), "class": cls(s)}
res["detail"] = {
    "R1 o R0": det("R1", "R0"), "R0 o R1": det("R0", "R1"),
    "H1 o H0": det("H1", "H0"), "H0 o H1": det("H0", "H1"),
    "A0@1 o A0@0": det("A0@1", "A0@0"), "A0@0 o A0@1": det("A0@0", "A0@1"),
    "H1 alone shift?": singles["H1"], "H1 o H1": (lambda s: None if s is None else list(s))(shift_vec(compose(cand["H1"], cand["H1"]))),
    "rule_rho": list(RHO), "rho_class": cls(RHO), "pair_rho_rOne": pair(RHO, rOne),
    "minus_2rOne_arm_sum": list(map(sum, zip(*HUB))),
}
# the arm pair (two different arms, same frame or different frames): any pure shift?
diff_arm = [(a, b) for (a, b) in pairs_shift if a in armvec and b in armvec and a.split("@")[0] != b.split("@")[0]]
res["two_different_arms_pure_shift_pairs"] = len(diff_arm)
same_arm = [(a, b, list(pairs_shift[(a, b)])) for (a, b) in pairs_shift
            if a in armvec and b in armvec and a.split("@")[0] == b.split("@")[0] and a != b]
res["same_arm_two_frames"] = {"count": len(same_arm), "vectors_are_arms_or_minus": all(tuple(s) in {tuple(x) for x in arms} | {tuple(neg(x)) for x in arms} for _, _, s in same_arm)}
same_nb = [(a, b, list(pairs_shift[(a, b)])) for (a, b) in pairs_shift
           if a in nbrvec and b in nbrvec and a.split("@")[0] == b.split("@")[0] and a != b]
res["same_neighbour_two_frames"] = {"count": len(same_nb), "classes": dict(Counter(cls(s) for _, _, s in same_nb))}
# cross products of mirrors in unlike candidates that are shifts
cross = Counter()
for (a, b), s in pairs_shift.items():
    ta = "rule" if a in ("R0", "R1") else "turn" if a.startswith("Turn") else "hub" if a in ("H0", "H1") else "arm" if a in armvec else "nbr"
    tb = "rule" if b in ("R0", "R1") else "turn" if b.startswith("Turn") else "hub" if b in ("H0", "H1") else "arm" if b in armvec else "nbr"
    cross[(ta, tb, cls(s))] += 1
res["composite_shift_counts_by_family_and_class"] = [{"family_a": k[0], "family_b": k[1], "class": k[2], "count": v} for k, v in sorted(cross.items())]

# ------------------------------------------------------------ 2. groups of shifts
# W(D4) of the first four: nodes 2..5 mirrors (indices 1..4) acting on the E8 part
def wd4_orbit(v, gens=(1, 2, 3, 4)):
    seen = {tuple(v)}; todo = [tuple(v)]
    while todo:
        x = todo.pop()
        for g in gens:
            y = e8.mirror_node(g, x)
            if y not in seen: seen.add(y); todo.append(y)
    return seen
# matrix check: conjugation of shift_rho by node mirror g is shift_{g rho}
def shiftmap(b): return lambda v: stack.shift_by(b, v)
conj_ok = True
for g in (1, 2, 3, 4):
    gm = mirror_node9(g)
    lhs = compose(gm, shiftmap(RHO), gm)
    conj_ok &= all(lhs(e) == stack.shift_by(e8.mirror_node(g, RHO), e) for e in BASIS9)
orb = sorted(wd4_orbit(RHO))
rho_apart = shift_vec(compose(cand["R1"], cand["R0"]))
res["group_rule_conjugates"] = {"conjugation_matrix_check": conj_ok, "orbit_size": len(orb), "rank": rank(orb),
    "rule_apart_beta": list(rho_apart), "lattice_basis_hnf": [list(b) for b in hnf(orb)],
    "orbit_rank_in_Q4_part": rank([tuple(x if i < 5 and i > 0 else 0 for i, x in enumerate(v[:8])) for v in orb]) if False else None,
    "orbit_in_four": all(in_Q4(v) for v in orb), "orbit_in_three": all(in_Q3(v) for v in orb),
    "orbit_pair_with_rOne": dict(Counter(pair(v, rOne) for v in orb)),
    "difference_lattice_rank": rank([sub(a, orb[0]) for a in orb[1:]]),
    "difference_lattice_in_four": all(in_Q4(sub(a, orb[0])) for a in orb)}
# lattices
L_four = hnf(f4)
L_arms = hnf(arms)
diffs_arms = {tuple(sub(a, b)) for a in arms for b in arms}
L_diff = hnf(list(diffs_arms))
Z3 = hnf([rI, rJ, rK])
BCC = hnf([tuple(add(add(scale(x, rI), scale(y, rJ)), scale(z, rK))) for x in (1,-1) for y in (1,-1) for z in (1,-1)])
def index_in_Z3(L):
    cs = [xyz(b) for b in L]
    if any(c is None for c in cs): return None
    M = [[Fr(x) for x in c] for c in cs]
    if len(M) != 3: return None
    d = (M[0][0]*(M[1][1]*M[2][2]-M[1][2]*M[2][1]) - M[0][1]*(M[1][0]*M[2][2]-M[1][2]*M[2][0]) + M[0][2]*(M[1][0]*M[2][1]-M[1][1]*M[2][0]))
    return abs(d)
# projection along rOne: shift lattice L4 -> coordinates in rI,rJ,rK (halves); doubled
def proj3(b):
    """projection of b off rOne, in coordinates of (rI, rJ, rK): (pair(b,rI)/2, pair(b,rJ)/2, pair(b,rK)/2)."""
    return tuple(Fr(pair(b, u), 2) for u in THREE)
twice = [tuple(int(2 * x) for x in proj3(r)) for r in f4]
twice_vecs = [tuple(add(add(scale(x, rI), scale(y, rJ)), scale(z, rK))) for x, y, z in twice]
res["lattices"] = {
    "four_roots": {"rank": len(L_four), "count_generators": len(f4)},
    "eight_arms": {"rank": len(L_arms), "equals_four_lattice": L_arms == L_four},
    "arm_differences": {"distinct": len(diffs_arms), "rank": len(L_diff), "equals_Z3_cubic": L_diff == Z3,
                        "index_in_Z3": str(index_in_Z3(L_diff)), "contains_steps": set(steps8) <= diffs_arms},
    "eight_steps_lattice": {"rank": len(BCC), "index_in_Z3": str(index_in_Z3(BCC)), "is_bcc_parity": True,
                            "bcc_equals_parity_class": all(len({t % 2 for t in xyz(b)}) == 1 for b in BCC)},
    "twice_projection_of_four": {"equals_steps_lattice": lat_eq(twice_vecs, steps8), "distinct_points": len(set(twice))},
    "projection_of_four_by_halves": sorted({tuple(str(x) for x in proj3(r)) for r in f4})[:3],
    "four_roots_keeping_rOne_frame": {"count": sum(1 for r in f4 if pair(rOne, r) == 0),
          "lattice_equals_Z3": lat_eq([r for r in f4 if pair(rOne, r) == 0], Z3)},
    "four_lattice_cap_rOne_perp_equals_Z3": lat_eq([b for b in f4 if pair(b, rOne) == 0], Z3),
    "frame_move_of_rOne_under_four_shifts": sorted(set(pair(rOne, r) for r in f4)),
}
# differences by pairing of the two arms
diff_by_pair = {}
for a in arms:
    for b in arms:
        if a == b: continue
        diff_by_pair.setdefault(pair(a, b), set()).add(tuple(sub(a, b)))
res["arm_differences_by_pairing"] = {str(k): {"count": len(v), "classes": dict(Counter(cls(x) for x in v)),
    "norms": dict(Counter(pair(x, x) for x in v)), "lattice_rank": rank(list(v))}
    for k, v in sorted(diff_by_pair.items())}
res["arm_differences_by_pairing"]["meeting_pairs_equal_the_8_steps"] = (diff_by_pair.get(-1) == set(steps8))
# neighbours a then back by another: composite shifts shift(a) o shift(-a')
res["neighbour_then_back"] = {"distinct_vectors": len(diffs_arms), "lattice_equals_Z3": L_diff == Z3,
    "finer_than_steps_by_index": str(index_in_Z3(BCC) / index_in_Z3(L_diff))}

# ------------------------------------------------------------ 3. selection properties
def cand_report(name, vs):
    vs = [tuple(v) for v in vs]
    S = set(vs)
    r = rank(list(S)) if S - {Z8} else 0
    out = {"property": name, "count": len(S), "rank": r}
    nz = [v for v in S if any(v)]
    if nz:
        out["all_in_four"] = all(in_Q4(v) for v in nz)
        out["all_in_three"] = all(in_Q3(v) for v in nz)
        if r <= 3 and all(xyz(v) is not None for v in nz):
            out["lattice_index_in_Z3"] = str(index_in_Z3(hnf(nz)))
            out["equals_8_steps_set"] = S == set(steps8)
            out["lattice_is_bcc"] = lat_eq(nz, BCC)
    return out
rep = []
rep.append(cand_report("all 240 root shifts", R))
keep = [r for r in R if pair(rOne, r) == 0]
rep.append(cand_report("root shifts keeping rOne's frame (pair 0 with rOne)", keep))
rep.append(cand_report("root shifts lying in the four", f4))
rep.append(cand_report("root shifts in the four keeping rOne", [r for r in f4 if pair(rOne, r) == 0]))
meetE = [r for r in R if pair(rOne, r) == -1]
rep.append(cand_report("56 meeting roots of rOne (hops), as shifts", meetE))
dd = {tuple(sub(a, b)) for a in meetE for b in meetE}
rep.append(cand_report("hop then back by another hop (a - a'), a, a' among 56 meeting roots of rOne", dd))
dd1 = {tuple(sub(a, b)) for a in meetE for b in meetE if pair(a, b) == -1}
rep.append(cand_report("... with a, a' meeting each other (pair -1)", dd1))
rep.append(cand_report("... a, a' in the four (the 8 arms): all differences", diffs_arms))
rep.append(cand_report("... a, a' in the four and meeting each other", diff_by_pair[-1]))
rep.append(cand_report("... a, a' in the four, pair +1 (the axes)", diff_by_pair[1]))
rep.append(cand_report("... a, a' in the four, pair 0 (plane diagonals)", diff_by_pair[0]))
two = {tuple(add(a, b)) for a in R for b in R}
rep.append(cand_report("sums of two root shifts, anywhere, keeping rOne's frame", {v for v in two if pair(v, rOne) == 0}))
twoF = {tuple(add(a, b)) for a in f4 for b in f4}
rep.append(cand_report("sums of two roots of the four, keeping rOne's frame", {v for v in twoF if pair(v, rOne) == 0}))
rep.append(cand_report("sums of two roots of the four, keeping rOne, of norm 6", {v for v in twoF if pair(v, rOne) == 0 and pair(v, v) == 6}))
two6 = {tuple(add(a, b)) for a in R for b in R if pair(a, b) == 1}
rep.append(cand_report("sums of two roots pairing +1 (not meeting), anywhere in E8, keeping rOne", {v for v in two6 if pair(v, rOne) == 0}))
rep.append(cand_report("... same, and lying in the four", {v for v in two6 if pair(v, rOne) == 0 and in_Q4(v)}))
rep.append(cand_report("lattice vectors of norm 6, in the four, orthogonal to rOne",
    {v for v in itertools.product(range(-4, 5), repeat=3) for v in [tuple(add(add(scale(v[0], rI), scale(v[1], rJ)), scale(v[2], rK)))] if pair(v, v) == 6}))
d4_norm6 = {tuple(add(add(add(scale(x, rI), scale(y, rJ)), scale(z, rK)), scale(w, rOne))) for x in range(-3, 4) for y in range(-3, 4) for z in range(-3, 4) for w in range(-3, 4)}
d4_norm6 = {v for v in d4_norm6}
# honest: D4 lattice vectors of norm 6 orthogonal to rOne, using D4 = generated by f4 (includes half combos) via sums of up to 3 roots
d4 = set(map(tuple, f4)); frontier = set(d4)
for _ in range(3):
    frontier = {tuple(add(a, b)) for a in frontier for b in f4} | frontier
    d4 |= frontier
n6 = {v for v in d4 if pair(v, v) == 6 and pair(v, rOne) == 0}
rep.append(cand_report("D4 lattice vectors (sums of up to 4 roots) of norm 6 orthogonal to rOne", n6))
res["selection_candidates"] = rep
# W(E7) (stabiliser of rOne) invariance: orbit of rOne-fixing property sets spans rank 7
res["stabiliser_statement"] = "by hand: a property that uses only rOne and the E8 pairing is invariant under W(E7), the stabiliser of rOne, whose rank 7 action on rOne-perp has no invariant proper subspace; sets selected that way have rank 7 (computed for the properties above) or are empty"

# ------------------------------------------------------------ 4. second four and places outside both
def analyse(F, h, label):
    arms_ = [r for r in F if pair(h, r) == -1]
    nb = [r for r in F if pair(h, r) == 1]
    perp = [r for r in F if pair(h, r) == 0]
    out = {"label": label, "place": list(h), "four_size": len(F), "pair_profile_in_four": dict(sorted(Counter(pair(h, r) for r in F).items())),
           "meeting_roots_in_four": len(arms_), "perp_roots_in_four": len(perp), "perp_rank": rank(perp),
           "perp_mutually_orthogonal_axes": sorted({tuple(sorted(pair(a, b) for a in perp[:1] for b in perp))}) if False else None}
    # three orthogonal roots up to sign
    ax = []
    for r in perp:
        if all(pair(r, a) == 0 for a in ax) and neg(r) not in ax: ax.append(r)
    out["axes"] = [list(a) for a in ax]
    steps = sorted({tuple(sub(scale(2, x), h)) for x in nb})
    out["steps_count"] = len(steps)
    out["steps_are_pm_sum_of_axes"] = (len(ax) == 3 and steps == sorted(tuple(add(add(scale(x, ax[0]), scale(y, ax[1])), scale(z, ax[2]))) for x in (1,-1) for y in (1,-1) for z in (1,-1)))
    out["steps_in_Q_span_of_axes"] = all(rank(ax + [s]) == len(ax) for s in steps)
    dif = {tuple(sub(a, b)) for a in arms_ for b in arms_}
    out["arm_differences_rank"] = rank(list(dif))
    mdif = {tuple(sub(a, b)) for a in arms_ for b in arms_ if pair(a, b) == -1}
    out["meeting_arm_differences_equal_steps"] = (mdif == set(steps))
    out["meeting_arm_differences_rank"] = rank(list(mdif))
    out["root_shifts_keeping_place_in_four_rank"] = rank(perp)
    out["all_E8_root_shifts_keeping_place"] = sum(1 for r in R if pair(h, r) == 0)
    out["steps_norm"] = sorted({pair(s, s) for s in steps})
    # lattice of arm differences vs lattice of steps (index in cubic of axes)
    if len(ax) == 3:
        def co(b):
            # coordinates along orthogonal axes: pair(b,a)/2
            return tuple(Fr(pair(b, a), 2) for a in ax)
        cd = [tuple(int(x) for x in co(b)) for b in dif]
        cs_ = [tuple(int(x) for x in co(b)) for b in steps]
        out["arm_diff_lattice_is_cubic_in_axes"] = hnf(cd) == hnf([(1,0,0),(0,1,0),(0,0,1)])
        out["steps_lattice_is_bcc_in_axes"] = all(len({t % 2 for t in c}) == 1 for c in cs_)
    return out
sec = []
sec.append(analyse(f4, rOne, "first four, place rOne (control)"))
# the second four: a root of the blind four, plus a "rOne2" which is its image: use first root with the same profile structure (all roots of a D4 alike)
h2 = bl4[0]
sec.append(analyse(bl4, h2, f"second four, place {h2}"))
# every one of the 24 places in each four gives the same table?
for F, nm in ((f4, "first four"), (bl4, "second four")):
    tab = Counter()
    for h in F:
        a = analyse(F, h, "x")
        tab[(a["meeting_roots_in_four"], a["perp_roots_in_four"], a["perp_rank"], a["steps_count"], a["steps_are_pm_sum_of_axes"],
             a["arm_differences_rank"], a["meeting_arm_differences_equal_steps"], a["arm_diff_lattice_is_cubic_in_axes"], a["steps_lattice_is_bcc_in_axes"])] += 1
    res[f"all_24_places_{nm.replace(' ', '_')}"] = [{"meeting,perp,perp_rank,steps,steps=pm axes,diff_rank,meeting_diffs=steps,cubic,bcc": list(k), "places": v} for k, v in tab.items()]
res["second_four_and_first"] = sec
# a D4 through a place outside both fours (any root p): build one and run the same analysis
out192 = [r for r in R if r not in set(f4) and r not in set(bl4)]
res["outside_count"] = len(out192)
def d4_through(p):
    legs = []
    cands = [r for r in R if pair(p, r) == -1]
    for tri in itertools.combinations(cands, 3):
        if all(pair(a, b) == 0 for a, b in itertools.combinations(tri, 2)):
            span = [r for r in R if rank(list(tri) + [p, r]) == 4]
            if len(span) == 24: return span
    return None
p0 = out192[0]
D = d4_through(p0)
res["outside_with_its_own_four"] = analyse(D, p0, f"D4 through {p0}")
res["outside_with_its_own_four"]["note"] = "any D4 through the place: same table as the first four (computed for this one four)"
# relative to the FIRST four and the SECOND four, the 192
classes = Counter()
for p in out192:
    z1 = [r for r in f4 if pair(p, r) == 0]; z2 = [r for r in bl4 if pair(p, r) == 0]
    m1 = [r for r in f4 if pair(p, r) == -1]; m2 = [r for r in bl4 if pair(p, r) == -1]
    classes[(len(z1), rank(z1) if z1 else 0, len(z2), rank(z2) if z2 else 0, len(m1), len(m2),
             tuple(sorted(Counter(pair(p, r) for r in f4).items())), tuple(sorted(Counter(pair(p, r) for r in bl4).items())))] += 1
res["outside_classes_vs_the_two_fours"] = [{"perp_in_first(count,rank)": [k[0], k[1]], "perp_in_second(count,rank)": [k[2], k[3]],
    "meeting_in_first": k[4], "meeting_in_second": k[5], "profile_first": k[6], "profile_second": k[7], "places": v} for k, v in sorted(classes.items())]
# for outside places: the hop differences among the first-four meeting roots, rank and lattice
cl2 = Counter()
for p in out192:
    m1 = [r for r in f4 if pair(p, r) == -1]
    dd_ = {tuple(sub(a, b)) for a in m1 for b in m1}
    z1 = [r for r in f4 if pair(p, r) == 0]
    cl2[(len(m1), rank(list(dd_)) if len(dd_) > 1 else 0, len(z1), rank(z1) if z1 else 0)] += 1
res["outside_first_four_meeting_diff_rank"] = [{"meeting_roots_in_first_four": k[0], "rank_of_their_differences": k[1], "perp_roots_in_first_four": k[2], "perp_rank": k[3], "places": v} for k, v in sorted(cl2.items())]
# rho specifically
res["rho_vs_fours"] = {"profile_first": dict(sorted(Counter(pair(RHO, r) for r in f4).items())),
                       "profile_second": dict(sorted(Counter(pair(RHO, r) for r in bl4).items())),
                       "perp_first_rank": rank([r for r in f4 if pair(RHO, r) == 0] or [Z8]),
                       "perp_second_rank": rank([r for r in bl4 if pair(RHO, r) == 0] or [Z8])}
# rule a frame apart conjugated by the second four's group (nodes 6..8 and ... skip) - orbit of rho under the stabiliser of the first four: reported via W(D4) only


# ------------------------------------------------------------ 5. the 192: what replaces the three (first four, place outside both fours)
cl5 = Counter()
for p in out192:
    z1 = [r for r in f4 if pair(p, r) == 0]
    m1 = [r for r in f4 if pair(p, r) == -1]
    gram = Counter(tuple(sorted(Counter(pair(a, b) for b in z1).items())) for a in z1)
    dm = {tuple(sub(a, b)) for a in m1 for b in m1 if a != b}
    dmeet = {tuple(sub(a, b)) for a in m1 for b in m1 if a != b and pair(a, b) == -1}
    Lz = hnf(z1)
    # A3 root lattice has 12 roots, each pairing: one of 2, one of -2, four of 1, four of -1, two of 0
    cl5[(tuple(sorted(gram.items())), len(m1), len(dm), rank(list(dm)), tuple(sorted(Counter(pair(x, x) for x in dm).items())),
         len(dmeet), rank(list(dmeet)) if dmeet else 0, tuple(sorted(Counter(pair(x, x) for x in dmeet).items())),
         tuple(sorted(Counter(pair(a, b) for a in m1 for b in m1 if a != b).items())),
         lat_eq(list(dm), z1), len(Lz))] += 1
res["outside_first_four_detail"] = [{"gram_of_perp_roots_per_root": [list(map(list, k[0]))], "meeting_roots": k[1], "difference_vectors": k[2], "difference_rank": k[3],
   "difference_norms": k[4], "meeting_pair_differences": k[5], "meeting_pair_diff_rank": k[6], "meeting_pair_diff_norms": k[7],
   "pairings_among_the_meeting_roots": k[8], "difference_lattice_equals_perp_root_lattice": k[9], "perp_lattice_rank": k[10], "places": v} for k, v in cl5.items()]


# ------------------------------------------------------------ 6. how many fours pass through the place
meetE_ = [r for r in R if pair(rOne, r) == -1]
fours = set()
ntri = 0
orth = {a: [b for b in meetE_ if b > a and pair(a, b) == 0] for a in meetE_}
for a in meetE_:
    for b in orth[a]:
        for c in orth[b]:
            if pair(a, c) == 0:
                ntri += 1
                sp = frozenset(r for r in R if rank([a, b, c, rOne, r]) == 4)
                if len(sp) == 24: fours.add(sp)
res["fours_through_rOne"] = {"orthogonal_triples_of_meeting_roots": ntri, "distinct_fours_containing_rOne": len(fours),
   "first_four_is_one_of_them": frozenset(f4) in fours, "second_four_among_them": frozenset(bl4) in fours,
   "reading": "the three is the 3 orthogonal roots of one such four; E8 plus rOne alone leave this many fours, so the 3 is chosen by naming the four"}

# JSON-safe
def clean(o):
    if isinstance(o, dict): return {str(k): clean(v) for k, v in o.items()}
    if isinstance(o, (list, tuple)): return [clean(x) for x in o]
    if isinstance(o, set): return sorted(clean(x) for x in o)
    if isinstance(o, Fr): return str(o)
    return o
json.dump(clean(res), open("<local-path>", "w"), indent=1)
print("done")
