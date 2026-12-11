import json
d = json.load(open('notes/storeys/the-240-sorted.json'))
L = []
A = L.append
A("# The 240 roots and 8 wires of E8, sorted by the standard model's labels (run 1369)\n")
A("Exact (Fractions), `sims/run1369/run.py`; table in `notes/storeys/the-240-sorted.json`. Textbook: this is the breaking of E8 under SU(3) x SU(2) x U(1) and the room's own SU(5), E8 = (24,1)+(1,24)+(5,10bar)+(5bar,10)+(10,5)+(10bar,5bar) under the two SU(5)s. The point is to have it exact on OUR node order and readings, in one place. No bridge to the old map, no named law, no comparison with measurements.\n")
A("## Labels put in (once)\n")
for x in d["put_in"]: A("- " + x)
A("\n## The result in plain words\n")
A("- 248 states = 240 roots + 8 wires = **99 multiplets** of colour x weak x hypercharge (computed, exact peeling; each root lies in exactly one).")
A("- The standard model's own carriers: colour's 8 = 6 roots (storey 3, in the span of nodes 1 and 3) + 2 wires; weak's 3 = 2 roots (storey 2, node 2's pair) + 1 wire; hypercharge's 1 = a wire. 3 multiplets, 8 roots + 4 wires.")
A("- Matter of the usual kind: **8 copies of 16 roots** (CRY-054), each exactly one standard-model generation: (3,2)_{1/6} + (3bar,1)_{-2/3} + (3bar,1)_{1/3} + (1,2)_{-1/2} + (1,1)_{1} + (1,1)_{0} = 6+3+3+2+1+1. Four copies (the tower's, slab 6 (1,0,0), slab 7 (1,1,0), slab 8 (1,1,1) and (-3,-2,-1)) are the sixteen; their four mirrors are the conjugate content. 48 multiplets, 128 roots; all in blocks 1 and 2.")
A("- Everything else: 48 multiplets (104 roots + 4 room wires), none in a copy; with the carriers' 8 roots, the 112 roots outside the copies are exactly the first four (24), the second four (24) and block 0 (64); the copies are exactly blocks 1 and 2 (CRY-122) and the rest of E8 is the rest.")
A("- Charges: T3, Y and Q add to nought over the 240, over every copy of 16, and over the 248; a single multiplet adds to dim x Y (T3 sums to nought in it), nought only in sets of conjugates and in the sixteen.\n")
A("## 1. Multiplets with multiplicities (all 248)\n")
A("Count = number of copies of the multiplet. States each = roots + wires in it. kinds = how many are carriers, matter in a sixteen, matter in a mirror sixteen, or other.\n")
A("| multiplet | plain | count | states each | roots | wires | charges Q | storeys present | blocks | kinds |")
A("|---|---|---|---|---|---|---|---|---|---|")
for m in d["multiplets"]:
    A("| %s | %s | %d | %s | %d | %d | %s | %s | %s | %s |" % (m["shorthand"], m["name_plain"], m["count"], m["states_each"], m["roots_total"], m["wires_total"], ", ".join(m["charges"]), ",".join(map(str, m["storeys"])), ", ".join("%s %d" % kv for kv in m["blocks"].items()), ", ".join("%s %d" % kv for kv in m["kinds_of_instances"].items())))
A("\nTotal: %d roots + %d wires = 248 (checked)\n" % (sum(m["roots_total"] for m in d["multiplets"]), sum(m["wires_total"] for m in d["multiplets"])))
A("## 2. What else is there: the 99 multiplets by plain kind\n")
A("| kind | multiplets | roots | wires | which | storeys | blocks |")
A("|---|---|---|---|---|---|---|")
for g, v in d["what_else_groups"].items():
    A("| %s | %d | %d | %d | %s | %s | %s |" % (g, v["instances"], v["roots"], v["wires"], ", ".join("%s x%d" % kv for kv in v["multiplets"].items()), ",".join(map(str, v["storeys"])), ", ".join("%s %d" % kv for kv in v["blocks"].items())))
A("\nReadings, said once: the leptoquark carriers are the textbook X,Y of SU(5): (3,2)_{-5/6} and conjugate, all of storey 4 (slab 4 is exactly these 12 roots). Slab 5's 20 roots are exactly the six matter-shaped multiplets with no copy of the sixteen (quark doublet, up and positron shapes and conjugates): the fifth weight of the room's five. The room's 12 roots outside the copies and 4 room wires are the neutral singlets. Weak doublets with charges of a lepton doublet or of a Higgs doublet: by charges alone one cannot tell them apart, so 'Higgs' is only a charge shape here; 12 of them stand outside the sixteens, 6 of each sign of hypercharge, at storeys 7 and 8, all in block 0.\n")
A("## 3. How the storeys build it\n")
A("| storey n | new roots (slab) | multiplets complete at n (roots all in storey n) | first appearing at n | sixteen-copies complete |")
A("|---|---|---|---|---|")
for b in d["by_storey"]:
    A("| %d | %d | %d: %s | %s | %s |" % (b["storey"], b["new_roots"], b["complete_instances_total"], ", ".join("%s x%d" % kv for kv in b["complete_by_type"].items()) or "none", ", ".join("%s x%d" % kv for kv in b["first_appearing_by_type"].items()) or "none", ", ".join(map(str, map(tuple, b["copies_complete"]))) or "none"))
A("\nWires are not counted (they exist at every storey as the Cartan part). Colour's 6 roots complete at storey 3, weak's 2 at storey 2; storey 4's 20 roots are the SU(5) over them: the carriers plus the 12 leptoquark roots.\n")
A("## 4. The room (what colour, weak and hypercharge leave alone)\n")
r = d["the_room"]
A("- Rank %d, %d roots, root system A4 (Cartan matrix %s). First storeys %s; blocks %s; 8 of the 20 lie in a copy (%s): they are the neutral member of each copy.\n" % (r["rank"], r["roots"], r["cartan_matrix"], r["roots_by_first_storey"], r["roots_by_block"], r["roots_in_copies"]))
A("- Under colour x weak x hypercharge x room, E8 is exactly sixteen pieces (listed with the room's rep as Dynkin labels and dimension):\n")
for x in r["e8_under_forces_and_room"]:
    A("  - %s with room rep %s (dim %d): %d states" % (x["colour_weak_hyper"], x["room_rep_dynkin"], x["room_dim"], x["dim"]))
A("\n- Adding a room root (the room's own generators) to roots of copies: %s. So the room moves a sixteen to another copy of the SAME kind, never to its mirror; and it also moves roots out of the copies (to the 5th weight, in the first four and block 0)." % r["adding_a_room_root_to_roots_of_copies"])
A("- Reflection in a room root, per (root, copy): %s." % r["reflection_in_a_room_root_per_root_and_copy"])
A("- Each of the 5-dimensional room reps (the quark doublet, up antiquark, positron) holds 5 multiplets: four are in the four copies of one kind, the fifth is the storey-5 one: the four copies of a kind are four of the five weights of the room's five (an SU(4) inside the room's SU(5)); the lepton doublet and d-type singlets sit in a 10 (4 in copies, 6 outside).\n")
A("## 5. All 248, one row each\n")
A("Columns: index in tower/e8.py order; node coefficients; storey (= slab); hub level (coefficient on node 4); block; colour Dynkin pair (nodes 1,3); 2 T3; Y; Q; multiplet; multiplet id; copy of the sixteen (its triple) and kind; state name where one copy is the sixteen.\n")
A("| # | root | st | hub | block | col | 2T3 | Y | Q | multiplet (id) | copy | state |")
A("|---|---|---|---|---|---|---|---|---|---|---|---|")
for x in d["roots"]:
    cp = "" if x["copy"] is None else "%s %s" % (tuple(x["copy"]), x["copy_kind"])
    A("| %d | %s | %d | %d | %s | %s | %d | %s | %s | %s (%d) | %s | %s |" % (x["id"], "".join(map(str, x["root"])) if max(map(abs, x["root"])) < 10 and min(x["root"]) >= 0 else ",".join(map(str, x["root"])), x["storey"], x["hub_level"], x["block"], tuple(x["colour"]), x["weak2"], x["Y"], x["Q"], x["multiplet"], x["multiplet_id"], cp, x["state"]))
for w in d["wires"]:
    A("| wire %d | - | - | - | - | - | - | - | - | %s (%d) | | %s |" % (w["wire"], w["multiplet"], w["multiplet_id"], w["role"]))
open('notes/storeys/the-240-sorted.md', 'w').write("\n".join(L) + "\n")
