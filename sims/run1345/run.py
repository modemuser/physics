"""Run 1345: the tower in use. Plug something in at a storey, look at the roof; try candidate days.

Uses the package `tower/` (exact: integers and fractions). The one numerical step is the flat
picture of the roof (the plane in which E8's own turn is a rotation by a thirtieth), found with
numpy from the turn's matrix; it is used for drawing only.

Writes results.json here and, with --page, the local page tower.html at the repo root.
Exploring: the candidate days are a guide, not a result. The machine's step is not known.
"""
import json
import os
import sys
from fractions import Fraction as F

HERE = os.path.dirname(os.path.abspath(__file__))
ROOT = os.path.dirname(os.path.dirname(HERE))
sys.path.insert(0, ROOT)

import numpy as np  # noqa: E402
from tower import e8, wires, charges, sixteen, days, plug, checks  # noqa: E402


def js(o):
    """Fractions to strings, tuples to lists, sets to sorted lists."""
    if isinstance(o, F):
        return int(o) if o.denominator == 1 else "%d/%d" % (o.numerator, o.denominator)
    if isinstance(o, dict):
        return {str(k): js(v) for k, v in o.items()}
    if isinstance(o, (list, tuple)):
        return [js(x) for x in o]
    if isinstance(o, (set, frozenset)):
        return sorted(js(x) for x in o)
    return o


def label(v):
    """What a vector is, in words."""
    v = tuple(v)
    if not e8.is_root(v):
        return "not a root (square %s)" % e8.pair(v, v)
    if v in sixteen.UP:
        return "sixteen: " + sixteen.name_of(sixteen.plus_set(v))
    if v in sixteen.DOWN:
        return "mirror sixteen: minus " + sixteen.name_of(sixteen.plus_set(e8.neg(v)))
    return "root of slab %d" % e8.top(v)


def main():
    out = {"run": 1345, "status_of_days": "exploring: a guide, not a result; the machine's step is not known"}
    asserts = checks.run_all()
    out["asserts"] = asserts
    print(len(asserts), "asserts pass")

    # ---------------- plug in
    a = plug.one_chi_root()
    hb = plug.half_root()
    w0 = plug.one_wire(0)
    w7 = plug.one_wire(7)
    s2 = plug.look((F(1, 2), F(1, 2), 0, 0, 0, 0, 0, 0))     # a wire of storey 2's own frame
    table = plug.five()
    kinds = {}
    for row in table:
        kinds.setdefault(row["name"], []).append(row)
    el = sixteen.ELECTRON
    # five wires of storey 5 on the roof
    five_on_roof = [wires.to_wires(wires.from_five(tuple(int(k == i) for k in range(5)))) for i in range(5)]
    # nearest ways to the electron
    nb = []
    for row in table:
        d = e8.sub(el, row["root"])
        if e8.is_root(d):
            nb.append({"from": row["name"], "from_plus": row["plus"], "root_added": d, "root_is": label(d),
                       "root_five_wires": wires.five(d) if e8.top(d) <= 5 else None,
                       "signs_flipped": sorted(set(row["plus"]) ^ set(sixteen.plus_set(el)))})
    allplus = [v for v in sixteen.DOWN if sixteen.plus_set(v) == frozenset(range(5))][0]
    empty = sixteen.BY_NAME["nu^c"][0]
    out["plug_in"] = {
        "one_chi_root": a, "half_root": hb, "one_roof_wire_0": w0, "one_roof_wire_7": w7,
        "one_wire_of_storey_2": s2,
        "five_wires_on_the_roof": five_on_roof,
        "five": [dict(r, charges=charges.all_charges(r["root"]), kind=plug.look(r["root"])["kind_at_roof"],
                      fours=wires.fours(r["root"]), index=e8.INDEX[r["root"]]) for r in table],
        "sixteen_kinds_at_roof": {k: sorted({plug.look(r["root"])["kind_at_roof"] for r in v}) for k, v in kinds.items()},
        "electron": dict(plug.look(el), mass_partner=label(sixteen.mass_pair(el))),
        "electron_one_root_away_from": nb,
        "electron_from_empty_choice": {"signs_flipped": 4, "difference_is_root": e8.is_root(e8.sub(el, empty)),
                                       "difference_square": e8.pair(e8.sub(el, empty), e8.sub(el, empty))},
        "electron_from_all_plus": {"all_plus_is": label(allplus), "signs_flipped": 1,
                                   "difference_is_root": e8.is_root(e8.sub(el, allplus)),
                                   "difference_square": e8.pair(e8.sub(el, allplus), e8.sub(el, allplus))},
    }

    # ---------------- days
    e1 = e8.node(0)
    out["days"] = []
    for key, f, text in days.CANDIDATES:
        M, t = days.affine(f)
        lin = lambda v, M=M: e8.mat_apply(M, v)
        # order of the turning part
        order, P = None, [list(r) for r in M]
        I = [[int(i == j) for j in range(8)] for i in range(8)]
        for n in range(1, 61):
            if P == I:
                order = n
                break
            P = [[sum(M[i][k] * P[k][j] for k in range(8)) for j in range(8)] for i in range(8)]
        closed = all(e8.is_root(f(v)) for v in e8.ROOTS)
        d = {"candidate": key, "what": text, "matrix": M, "shift": t, "order_of_turning_part": order,
             "keeps_the_240": closed}
        if closed:
            seen, lens = set(), []
            for v in e8.ROOTS:
                if v in seen:
                    continue
                o, w = [v], f(v)
                while w != v:
                    o.append(w)
                    w = f(w)
                seen.update(o)
                lens.append(len(o))
            d["orbits_on_the_240"] = {str(n): lens.count(n) for n in sorted(set(lens))}
        for nm, form in (("electric", charges.electric), ("electric_B", charges.electric_B)):
            d["keeps_%s_on_all_240" % nm] = all(form(f(v)) == form(v) for v in e8.ROOTS)
            d["turns_%s_round_on_all_240" % nm] = all(form(f(v)) == -form(v) for v in e8.ROOTS)
        for nm, v0 in (("electron", el), ("e1_root", e1)):
            orb = days.orbit(f, v0, 30)
            per = days.period(f, v0, 400)
            vis = [label(v) for v in orb]
            d["orbit_of_" + nm] = {
                "length": per if per else "does not return in 400 steps",
                "visits": vis,
                "distinct_kinds_visited": sorted(set(vis)),
                "sixteen_members_visited": sorted({x for x in vis if x.startswith("sixteen")}),
                "electric_along": [charges.electric(v) for v in orb],
                "electric_B_along": [charges.electric_B(v) for v in orb],
                "keeps_electric": all(charges.electric(v) == charges.electric(v0) for v in orb),
                "keeps_electric_B": all(charges.electric_B(v) == charges.electric_B(v0) for v in orb),
                "roof_wires_first_steps": [wires.to_wires(v) for v in orb[:7]],
                "leaves_the_240_at_step": next((i for i, v in enumerate(orb) if not e8.is_root(v)), None),
            }
        d["keeps_charge"] = {"electron_electric": d["orbit_of_electron"]["keeps_electric"],
                             "electron_electric_B": d["orbit_of_electron"]["keeps_electric_B"],
                             "all_240_electric": d["keeps_electric_on_all_240"],
                             "all_240_electric_B": d["keeps_electric_B_on_all_240"]}
        if key == "nine":
            z = (0,) * 8
            for nsteps in (6, order):
                w = z
                for _ in range(nsteps):
                    w = f(w)
                pure = all(e8.sub(days.orbit(f, v, nsteps)[-1], v) == w for v in e8.ROOTS)
                d["%d_steps" % nsteps] = {
                    "are_a_pure_shift": pure, "image_of_nought": w, "square": e8.pair(w, w),
                    "roof_wires": wires.to_wires(w), "electric": charges.electric(w),
                    "weak": charges.weak(w), "hyper_A": charges.hyper_A(w), "colour": charges.colour(w),
                    "is_fixed_by_turning_part": lin(w) == tuple(w)}
            d["turning_part_fixes_roots"] = [v for v in e8.ROOTS if lin(v) == v]
            d["turning_part_fixed_directions"] = 8 - checks.rank([[M[i][j] - int(i == j) for j in range(8)] for i in range(8)])
        if key == "place":
            d["charge_of_the_rule_root"] = {"electric": charges.electric(e8.RHO), "electric_B": charges.electric_B(e8.RHO)}
            d["fixed_roots"] = sum(1 for v in e8.ROOTS if f(v) == v)
            d["sixteen_under_it"] = {sixteen.name_of(sixteen.plus_set(v)) + " " + str(sorted(sixteen.plus_set(v))): label(f(v)) for v in sixteen.UP}
        if key == "turn":
            d["sixteen_by_orbit"] = {}
            reps = {}
            for v in e8.ROOTS:
                o = frozenset(days.orbit(f, v, 29))
                reps.setdefault(o, len(reps))
            for v in sixteen.UP:
                o = frozenset(days.orbit(f, v, 29))
                d["sixteen_by_orbit"].setdefault("orbit %d" % reps[o], []).append(sixteen.name_of(sixteen.plus_set(v)))
        out["days"].append(d)

    out["charges_of_named_roots"] = {
        "top_root": charges.all_charges(e8.THETA), "rule_root": charges.all_charges(e8.RHO),
        "nodes": [charges.all_charges(e8.node(j)) for j in range(8)]}

    # ---------------- the flat picture (numerical)
    C = np.array(e8.mat_of(days.turn), dtype=float)
    G = np.array(e8.CARTAN, dtype=float)
    vals, vecs = np.linalg.eig(C)
    zeta = np.exp(2j * np.pi / 30)
    k = int(np.argmin(abs(vals - zeta)))
    assert abs(vals[k] - zeta) < 1e-9
    g = G @ np.conj(vecs[:, k])            # f(v) = v . g ; f(turn v) = zeta f(v)
    pts = np.array([np.dot(np.array(v, dtype=float), g) for v in e8.ROOTS])
    g = g / np.max(abs(pts))
    pts = pts / np.max(abs(pts))
    assert all(abs(np.dot(np.array(days.turn(v), dtype=float), g) - zeta * np.dot(np.array(v, dtype=float), g)) < 1e-9 for v in e8.ROOTS)
    radii = sorted({round(abs(p), 6) for p in pts})
    ring_of = [radii.index(round(abs(p), 6)) for p in pts]
    assert len(radii) == 8 and all(ring_of.count(r) == 30 for r in range(8))
    out["flat_picture"] = {"how": "numerical (numpy eigenvector of the turn's matrix for the thirtieth root of one); for drawing only",
                           "rings": 8, "dots_a_ring": 30, "radii": radii,
                           "checked": "the turn moves every one of the 240 dots by a thirtieth of a turn (to 1e-9)",
                           "ring_of_electron": ring_of[e8.INDEX[el]], "ring_of_e1_root": ring_of[e8.INDEX[e1]],
                           "sixteen_by_ring": {str(r): sorted(sixteen.name_of(sixteen.plus_set(v)) for v in sixteen.UP if ring_of[e8.INDEX[v]] == r) for r in range(8)}}

    _, frames = wires.all_frames()
    out["frames"] = {"count": len(frames), "aligned": sum(1 for f in frames if wires.aligned(f))}

    with open(os.path.join(HERE, "results.json"), "w") as fh:
        json.dump(js(out), fh, indent=1)
    print("results.json written")

    if "--page" in sys.argv:
        page = {
            "roots": e8.ROOTS, "B": wires.B, "cartan": e8.CARTAN,
            "g": [[float(x.real), float(x.imag)] for x in g],
            "ring": ring_of,
            "up": {str(e8.INDEX[v]): {"name": sixteen.name_of(sixteen.plus_set(v)), "plus": sorted(sixteen.plus_set(v))} for v in sixteen.UP},
            "down": {str(e8.INDEX[v]): sixteen.name_of(sixteen.plus_set(e8.neg(v))) for v in sixteen.DOWN},
            "long": sixteen.LONG,
            "steps": [{"id": k_, "label": t_, "M": days.affine(f_)[0], "t": list(days.affine(f_)[1])} for k_, f_, t_ in days.CANDIDATES],
            "storeys": [len(e8.storey(n)) for n in range(9)], "slabs": [0] + [len(e8.slab(n)) for n in range(1, 9)],
            "theta": e8.THETA, "rho": e8.RHO, "uP": wires.UP,
            "electron": e8.INDEX[el], "e1": e8.INDEX[e1], "e1neg": e8.INDEX[e8.neg(e1)],
            "asserts": len(asserts),
        }
        tpl = open(os.path.join(HERE, "page_template.html")).read()
        html = tpl.replace("/*DATA*/null", json.dumps(js(page), separators=(",", ":")))
        with open(os.path.join(ROOT, "tower.html"), "w") as fh:
            fh.write(html)
        print("tower.html written,", len(html), "bytes")


if __name__ == "__main__":
    main()
