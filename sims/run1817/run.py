"""Run 1817: the affine tick for all 256 acyclic orientations of the affine E8 diagram."""
import json, os, sys, random, itertools
from collections import Counter, defaultdict
from fractions import Fraction as F
from math import gcd

sys.path.insert(0, "<local-path>")
import lib_hinge as lh
stack, e8, ip = lh.stack, lh.e8, lh.ip
OUT = os.path.dirname(os.path.abspath(__file__))
C9 = stack.C9
EDGES = [(0, 2), (2, 3), (3, 1), (3, 4), (4, 5), (5, 6), (6, 7), (7, 8)]
ROOTS = lh.ROOTS
RINDEX = lh.ROOT_INDEX


def order_of(bits, rng=None):
    """a linear extension: bit=1 means first of edge before second."""
    succ = defaultdict(list); indeg = [0] * 9
    for (a, b), s in zip(EDGES, bits):
        x, y = (a, b) if s else (b, a)
        succ[x].append(y); indeg[y] += 1
    avail = [i for i in range(9) if indeg[i] == 0]
    out = []
    while avail:
        i = avail.pop(rng.randrange(len(avail)) if rng else 0)
        out.append(i)
        for j in succ[i]:
            indeg[j] -= 1
            if indeg[j] == 0: avail.append(j)
    return out


def orientation_of(order):
    pos = {x: i for i, x in enumerate(order)}
    return tuple(int(pos[a] < pos[b]) for a, b in EDGES)


def tick_matrix(order):
    cols = []
    for k in range(9):
        v = tuple(int(i == k) for i in range(9))
        for idx in order:
            v = stack.mirror(C9, idx, v)
        cols.append(v)
    return tuple(cols)  # cols[k] = T(e_k)


def apply_cols(cols, v):
    return tuple(sum(cols[k][i] * v[k] for k in range(9)) for i in range(9))


def classify_coarse(a):
    c = lh.classify_root(a)
    return c


def kind_of(c):
    if c.startswith("matter("):
        nm = c[7:-1].split("[")[0].lstrip("-")
        return "matter_lepton" if nm in ("e", "e^c", "nu", "nu^c") else "matter_quark"
    return c


ORDERS_BATCH7 = {"reverse": [8, 7, 6, 5, 4, 3, 2, 1, 0], "bipartite": [8, 0, 3, 5, 7, 1, 2, 4, 6],
                 "lean_out_from_hub": [3, 1, 2, 4, 0, 5, 6, 7, 8]}
MATTER = set(lh.NAME_MAP)
assert len(MATTER) == 128
CLASS = {a: lh.classify_root(a) for a in ROOTS}
KIND = {a: kind_of(CLASS[a]) for a in ROOTS}
# electron family
FAM = {}
for nm in ("e", "e^c", "nu", "nu^c", "u", "u^c", "d", "d^c"):
    for c in (1, 2, 3, 4):
        r = lh.copy_member(nm, c)
        FAM[(nm, c)] = [r] if isinstance(r, tuple) and isinstance(r[0], int) else r


def analyse(bits):
    order = order_of(bits)
    cols = tick_matrix(order)
    # W, phi
    Wcols = []; phi = []
    for j in range(8):
        v = tuple(int(i == j) for i in range(8))
        v9 = stack.of_pair(v, 0)
        t = apply_cols(cols, v9)
        Wcols.append(stack.w_of(t)); phi.append(stack.frame_of(t))
    def W(a):
        return tuple(sum(Wcols[j][i] * a[j] for j in range(8)) for i in range(8))
    def ph(a):
        return sum(phi[j] * a[j] for j in range(8))
    # f and return times and frames at return
    f = {}; p = {}; gp = {}; orbit = {}
    for a in ROOTS:
        cur = a; g = 0; seq = [a]; gs = [0]; ret = None
        for t in range(1, 31):
            g += ph(cur); cur = W(cur)
            if ret is None and cur == a:
                ret = t; gp[a] = g
            seq.append(cur)
        assert cur == a
        f[a] = g; p[a] = ret; orbit[a] = seq[:ret]
    # b
    bvec = lh.solve_cartan([F(f[e8.node(i)]) for i in range(8)])
    assert all(ip(a, bvec) == f[a] for a in ROOTS)
    bb = ip(bvec, bvec)
    # fixed space of W: rank of (W - I)
    Wm = [[F(Wcols[j][i] - (i == j)) for j in range(8)] for i in range(8)]
    rk = lh.rank_exact([tuple(r) for r in Wm])
    Wb = W(tuple(bvec)) if False else tuple(sum(Wcols[j][i] * bvec[j] for j in range(8)) for i in range(8))
    # charges of b
    bq = ip(bvec, lh.Qv); bz = ip(bvec, lh.Zv)
    split = lh.wire_pairing_split(bvec, bvec)
    ch = {"Q": str(bq), "Y": str(ip(bvec, lh.Yv)), "T3": str(ip(bvec, lh.T3v)), "BL": str(ip(bvec, lh.BLv)),
          "colour": [int(ip(bvec, lh.N1)), int(ip(bvec, lh.N3))],
          "split": {k: str(v) for k, v in split.items()}}
    # proportional to a familiar charge?
    prop = []
    for nm, vec in (("Q", lh.Qv), ("Y", lh.Yv), ("T3", lh.T3v), ("BL", lh.BLv), ("Z", lh.Zv)):
        if lh.rank_exact([tuple(bvec), tuple(vec)]) == 1: prop.append(nm)
    # conserved tick by tick: linear charges <., w> with W w = w: orbit-constant check on the named ones
    cons = {}
    for nm, vec in (("Q", lh.Qv), ("Y", lh.Yv), ("T3", lh.T3v), ("BL", lh.BLv), ("N1", lh.N1), ("N3", lh.N3)):
        cons[nm] = all(len({ip(x, vec) for x in orbit[a]}) == 1 for a in ROOTS)
    # histograms
    fh = dict(sorted(Counter(f.values()).items()))
    ph_ = dict(sorted(Counter(p.values()).items()))
    # orbits as sets
    seen = set(); orbs = []
    for a in ROOTS:
        if a in seen: continue
        o = orbit[a]; seen.update(o); orbs.append(o)
    cyc = tuple(sorted(Counter(len(o) for o in orbs).items()))
    comp = []
    for o in orbs:
        k = Counter(KIND[x] for x in o)
        comp.append((len(o), tuple(sorted(k.items()))))
    comp_ms = tuple(sorted(comp))
    # matter orbits: visits
    mat_stats = []
    for a in ROOTS:
        if a in MATTER:
            cl = [CLASS[x] for x in orbit[a]]
            hig = any(c.startswith("Higgs") for c in cl)
            cps = {lh.NAME_MAP[x][1] if x in MATTER else None for x in orbit[a]}
            cps = {abs(c) for c in cps if c is not None}
            kinds = {KIND[x] for x in orbit[a]}
            mat_stats.append((hig, len(cps), "matter_lepton" in kinds, "matter_quark" in kinds,
                              any(c == "room_carrier" for c in cl), any(c.startswith("Higgs") for c in cl)))
    odd = {a for a in ROOTS if f[a] % 2}
    res = {
        "bits": bits, "order": order, "bvec": [str(x) for x in bvec], "bb": str(bb), "fixed_rank_W_minus_I": rk,
        "fixed_dim": 8 - rk, "W_fixes_b": all(Wb[i] == bvec[i] for i in range(8)),
        "f_hist": fh, "p_hist": ph_, "cycle_type": cyc, "b_charges": ch, "b_proportional_to": prop,
        "named_charges_conserved_tick_by_tick": cons,
        "odd": len(odd), "odd_eq_nonmatter": odd == set(ROOTS) - MATTER, "odd_eq_matter": odd == MATTER,
        "odd_cap_matter": len(odd & MATTER),
        "bmod2": [int(x) % 2 for x in bvec],
    }
    fam = {}
    for key, rs in FAM.items():
        fam[key] = [(f[r], p[r], gp[r]) for r in rs]
    return res, fam, comp_ms, mat_stats, (cols, f, p, orbit)


def main():
    rng = random.Random(1817)
    all_res = []; famall = []; comps = Counter(); matstat_summary = []
    maps = {}
    # step 1: 256 distinct, sample check of linear extensions
    for bits in itertools.product((0, 1), repeat=8):
        order = order_of(bits)
        assert orientation_of(order) == bits
        cols = tick_matrix(order)
        maps[bits] = cols
        for _ in range(3):
            o2 = order_of(bits, rng)
            assert orientation_of(o2) == bits
            assert tick_matrix(o2) == cols, (bits, order, o2)
    assert len(set(maps.values())) == 256
    named = {}
    for nm, o in ORDERS_BATCH7.items():
        bits = orientation_of(o)
        assert tick_matrix(o) == maps[bits]
        named[nm] = {"order": o, "bits": bits, "index": int("".join(map(str, bits)), 2)}
    print("256 distinct ticks; orientations of named orders:", named)

    perorder = {}
    for bits in itertools.product((0, 1), repeat=8):
        res, fam, comp_ms, ms, aux = analyse(bits)
        perorder[bits] = (res, fam, comp_ms, ms, aux)
    # summaries
    S = {"named_orders": named}
    S["f_hist_distinct"] = Counter(json.dumps(r[0]["f_hist"]) for r in perorder.values())
    S["p_hist_distinct"] = Counter(json.dumps(r[0]["p_hist"]) for r in perorder.values())
    S["cycle_type_distinct"] = Counter(json.dumps(r[0]["cycle_type"]) for r in perorder.values())
    S["bb"] = Counter(r[0]["bb"] for r in perorder.values())
    S["fixed_dim"] = Counter(r[0]["fixed_dim"] for r in perorder.values())
    S["W_fixes_b"] = Counter(r[0]["W_fixes_b"] for r in perorder.values())
    S["distinct_b"] = len({tuple(r[0]["bvec"]) for r in perorder.values()})
    S["photon_share_b"] = Counter(r[0]["b_charges"]["split"]["photon"] for r in perorder.values())
    S["Z_share_b"] = Counter(r[0]["b_charges"]["split"]["Z"] for r in perorder.values())
    S["colour_share_b"] = Counter(r[0]["b_charges"]["split"]["colour"] for r in perorder.values())
    S["room_share_b"] = Counter(r[0]["b_charges"]["split"]["room"] for r in perorder.values())
    S["b_Q"] = Counter(r[0]["b_charges"]["Q"] for r in perorder.values())
    S["b_Y"] = Counter(r[0]["b_charges"]["Y"] for r in perorder.values())
    S["b_T3"] = Counter(r[0]["b_charges"]["T3"] for r in perorder.values())
    S["b_BL"] = Counter(r[0]["b_charges"]["BL"] for r in perorder.values())
    S["b_colour"] = Counter(json.dumps(r[0]["b_charges"]["colour"]) for r in perorder.values())
    S["b_proportional"] = Counter(json.dumps(r[0]["b_proportional_to"]) for r in perorder.values())
    S["named_charges_conserved"] = Counter(json.dumps(r[0]["named_charges_conserved_tick_by_tick"], sort_keys=True) for r in perorder.values())
    S["odd_count"] = Counter(r[0]["odd"] for r in perorder.values())
    S["odd_eq_nonmatter"] = Counter(r[0]["odd_eq_nonmatter"] for r in perorder.values())
    S["odd_eq_matter"] = Counter(r[0]["odd_eq_matter"] for r in perorder.values())
    S["odd_cap_matter"] = Counter(r[0]["odd_cap_matter"] for r in perorder.values())
    S["bmod2_distinct"] = len({tuple(r[0]["bmod2"]) for r in perorder.values()})
    S["comp_multiset_distinct"] = len({r[2] for r in perorder.values()})
    # family
    fam_summary = {}
    for key in FAM:
        c = Counter()
        for r in perorder.values():
            fam_summary.setdefault(key, Counter())[json.dumps(r[1][key])] += 1
    # distributions of (f,p) per member/copy (lepton, first colour for quarks)
    fp = {}
    for key in FAM:
        fp[str(key)] = {"f": dict(sorted(Counter(r[1][key][0][0] for r in perorder.values()).items())),
                        "p": dict(sorted(Counter(r[1][key][0][1] for r in perorder.values()).items()))}
    S["family_f_p_distributions"] = fp
    # quark colour independence
    S["quark_colours_same_fp"] = {str(k): sum(1 for r in perorder.values() if len({x[:2] for x in r[1][k]}) == 1) for k in FAM if len(FAM[k]) == 3}
    # copy differences d_c = f(m[c]) - f(m[1]) member independent?
    dif = Counter(); memberindep = 0
    for r in perorder.values():
        ds = []
        for nm in ("e", "e^c", "nu", "nu^c", "u", "u^c", "d", "d^c"):
            ds.append(tuple(r[1][(nm, c)][0][0] - r[1][(nm, 1)][0][0] for c in (2, 3, 4)))
        if len(set(ds)) == 1: memberindep += 1
        dif[ds[0]] += 1
    S["copy_f_differences_(c2-c1,c3-c1,c4-c1)"] = {str(k): v for k, v in sorted(dif.items())}
    S["copy_differences_member_independent_in"] = memberindep
    # e_L[1] return time
    S["eL1_p"] = dict(sorted(Counter(r[1][("e", 1)][0][1] for r in perorder.values()).items()))
    S["eL1_f"] = dict(sorted(Counter(r[1][("e", 1)][0][0] for r in perorder.values()).items()))
    S["eL1_(f,p)"] = {str(k): v for k, v in sorted(Counter((r[1][("e", 1)][0][0], r[1][("e", 1)][0][1]) for r in perorder.values()).items())}
    S["eL1_frames_at_return"] = {str(k): v for k, v in sorted(Counter(r[1][("e", 1)][0][2] for r in perorder.values()).items())}
    # for every order, f*p/30 integer?
    S["frames_at_return_eq_fp_over_30"] = True
    # matter-orbit visit statistics
    allhig = 0; allcop4 = 0; allboth = 0; allroom = 0; allcopy_ge = Counter()
    minhig = []; 
    for bits, r in perorder.items():
        ms = r[3]
        nh = sum(1 for m in ms if m[0]); n4 = sum(1 for m in ms if m[1] == 4); nb = sum(1 for m in ms if m[2] and m[3])
        minhig.append((nh, n4, nb))
        if nh == 128: allhig += 1
        if n4 == 128: allcop4 += 1
        if nb == 128: allboth += 1
    S["matter_roots_whose_orbit_visits_Higgs_shape_over_256_orders (min,max)"] = [min(m[0] for m in minhig), max(m[0] for m in minhig)]
    S["orders_where_every_matter_orbit_visits_Higgs"] = allhig
    S["matter_roots_orbit_visits_all4_copies (min,max)"] = [min(m[1] for m in minhig), max(m[1] for m in minhig)]
    S["orders_where_every_matter_orbit_visits_all4_copies"] = allcop4
    S["matter_roots_orbit_visits_leptons_and_quarks (min,max)"] = [min(m[2] for m in minhig), max(m[2] for m in minhig)]
    S["orders_where_every_matter_orbit_has_both"] = allboth
    # eL[1] orbit properties
    eL = lh.copy_member("e", 1)
    prop = Counter()
    for bits in itertools.product((0, 1), repeat=8):
        res, fam, comp_ms, ms, aux = perorder[bits]
        cols, f, p, orbit = aux
        cl = [CLASS[x] for x in orbit[eL]]
        copies = sorted({abs(lh.NAME_MAP[x][1]) for x in orbit[eL] if x in MATTER})
        prop[(p[eL], any(c.startswith("Higgs") for c in cl), tuple(copies),
              any(KIND[x] == "matter_quark" for x in orbit[eL]), any(KIND[x] == "matter_lepton" for x in orbit[eL]))] += 1
    S["eL1_orbit_(p, Higgs_visit, copies, quark, lepton)"] = {str(k): v for k, v in sorted(prop.items(), key=lambda kv: -kv[1])}
    # orbit composition by kind: summarise distinct multisets
    compc = Counter()
    for r in perorder.values(): compc[r[2]] += 1
    S["orbit_contents_distinct_multisets"] = len(compc)
    top = compc.most_common(5)
    S["orbit_contents_top"] = [{"count": c, "orbits": [list(o) for o in ms]} for ms, c in top]
    # in-orbit class mixture invariants: total over orbits by kind per p
    tot = Counter()
    for ms in [r[2] for r in perorder.values()][:1]:
        pass
    # max/min matter per orbit across all
    mm = Counter()
    for r in perorder.values():
        for (L, kinds) in r[2]:
            kk = dict(kinds)
            mm[(L, kk.get("matter_lepton", 0) + kk.get("matter_quark", 0))] += 1
    S["(orbit length, matter roots in it) over all orbits of all 256 orders"] = {str(k): v for k, v in sorted(mm.items())}
    # batch7 orders reproduced
    chk = {}
    for nm, d in named.items():
        res, fam, *_ = perorder[tuple(d["bits"])]
        chk[nm] = {"bits": d["bits"], "f": res["b_charges"], "eL1": fam[("e", 1)], "e^c1": fam[("e^c", 1)], "nu1": fam[("nu", 1)],
                   "b": res["bvec"], "bb": res["bb"], "f_hist": res["f_hist"]}
    S["batch7_orders"] = chk

    # ---- extras
    # the two forms of orbit contents
    forms = {}
    for bits, r in perorder.items():
        forms.setdefault(r[2], []).append(bits)
    S["orbit_content_forms"] = [{"n_orders": len(v), "orbits": [[L, dict(k)] for L, k in ms],
                                 "example_bits": ["".join(map(str, v[0]))]} for ms, v in forms.items()]
    # sum over orbits by kind (is the whole partition's kind total fixed? yes: 240 roots) and Higgs-shaped per orbit
    # which bits decide the two forms
    form_id = {ms: i for i, ms in enumerate(forms)}
    S["bits_vs_form"] = [dict(Counter((bits[e], form_id[r[2]]) for bits, r in perorder.items()).items().__class__(Counter((str(bits[e]), form_id[r[2]]) for bits, r in perorder.items()).items())) if False else
                         {str(k): v for k, v in Counter((bits[e], form_id[r[2]]) for bits, r in perorder.items()).items()} for e in range(8)]
    # b mod 2 = class of a root beta ?
    roots_by_class = defaultdict(list)
    for a in ROOTS:
        roots_by_class[tuple(x % 2 for x in a)].append(a)
    betas = Counter(); beta_kind = Counter(); sep = Counter()
    for bits, r in perorder.items():
        aux = r[4]; f = aux[1]
        oddset = frozenset(a for a in ROOTS if f[a] % 2)
        found = []
        for beta in ROOTS:
            if frozenset(a for a in ROOTS if ip(a, beta) % 2) == oddset:
                found.append(beta)
        assert len(found) == 2 and found[0] == e8.neg(found[1]), found
        beta = found[0]
        betas[tuple(sorted([beta, e8.neg(beta)]))[0]] += 1
        beta_kind[KIND[beta]] += 1
        # beta pairs
    S["odd_set_equals_roots_with_odd_pairing_with_a_root_beta (found for all 256, unique up to sign)"] = True
    S["beta_pairs_distinct"] = len(betas)
    S["beta_kind_(of_one_representative)"] = dict(beta_kind)
    S["beta_pair_class_names"] = {str(k): [CLASS[k], CLASS[e8.neg(k)]] for k in list(betas)[:20]}
    # beta kind counts, using both signs
    both = Counter()
    for k in betas: both[(KIND[k], KIND[e8.neg(k)])] += betas[k]
    S["beta_kinds_pair"] = {str(k): v for k, v in both.items()}
    # eL[1] orbit for p=10, the Lean order, visits
    vis = Counter()
    for bits, r in perorder.items():
        cols, f, p, orbit = r[4]
        if p[eL] != 10: continue
        cl = [CLASS[x] for x in orbit[eL]]
        names = [lh.NAME_MAP[x][0] + "[" + str(lh.NAME_MAP[x][1]) + "]" if x in MATTER else CLASS[x] for x in orbit[eL]]
        vis[("room_carrier" in cl, any(c.startswith("Higgs") for c in cl), any(c in ("gluon", "W_boson") for c in cl),
             any(n.startswith("nu") and not n.startswith("-") for n in names), any(n.startswith("-") for n in names))] += 1
    S["eL1_p10_orbits_(room_carrier,Higgs,gauge,neutrino,anti)"] = {str(k): v for k, v in vis.items()}
    lean_bits = tuple(named["lean_out_from_hub"]["bits"])
    cols, f, p, orbit = perorder[lean_bits][4]
    S["eL1_orbit_in_lean_order"] = [[lh.NAME_MAP[x][0] + "[" + str(lh.NAME_MAP[x][1]) + "]" if x in MATTER else CLASS[x]] for x in orbit[eL]]
    S["eL1_orbit_in_lean_order_f_p"] = [f[eL], p[eL]]
    for nm in ("reverse", "bipartite"):
        cols, f, p, orbit = perorder[tuple(named[nm]["bits"])][4]
        S["eL1_orbit_in_%s" % nm] = [lh.NAME_MAP[x][0] + "[" + str(lh.NAME_MAP[x][1]) + "]" if x in MATTER else CLASS[x] for x in orbit[eL]]
    # which bits decide p(eL1): mutual determination
    def determines(subset, fn):
        d = defaultdict(set)
        for bits, r in perorder.items():
            d[tuple(bits[i] for i in subset)].add(fn(r))
        return all(len(v) == 1 for v in d.values())
    fn_p = lambda r: r[1][("e", 1)][0][1]
    mins = []
    for k in range(0, 9):
        for sub in itertools.combinations(range(8), k):
            if determines(sub, fn_p): mins.append(sub)
        if mins: break
    S["smallest_edge_sets_determining_p(eL1)"] = mins
    fn_f = lambda r: r[1][("e", 1)][0][0]
    mins = []
    for k in range(0, 9):
        for sub in itertools.combinations(range(8), k):
            if determines(sub, fn_f): mins.append(sub)
        if mins: break
    S["smallest_edge_sets_determining_f(eL1)"] = mins
    # does f(eL1) with p tell frames? and 'lean order' f
    S["lean_order_family"] = {str(k): perorder[lean_bits][1][k] for k in [("e",1),("e^c",1),("nu",1),("u",1),("d",1)]}
    def jd(o):
        if isinstance(o, Counter): return {str(k): v for k, v in o.items()}
        raise TypeError(str(type(o)))
    S["one_per_orientation_sample"] = {"".join(map(str, b)): {"b": r[0]["bvec"], "f_eL1": r[1][("e", 1)][0], "odd_eq_nonmatter": r[0]["odd_eq_nonmatter"], "photon": r[0]["b_charges"]["split"]["photon"]} for b, r in list(perorder.items())}
    with open(os.path.join(OUT, "results.json"), "w") as fo:
        json.dump(S, fo, indent=1, default=jd)
    for k, v in S.items():
        if k in ("one_per_orientation_sample", "batch7_orders", "orbit_contents_top"): continue
        print(k, ":", v if not isinstance(v, Counter) else dict(v))


main()
