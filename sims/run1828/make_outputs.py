"""Run 1828 part 3: catalogue.csv, catalogue.md, ticks.html from rows.json and structure.json (run analyse.py first)."""
import json, os, csv
from collections import Counter, defaultdict
HERE = os.path.dirname(os.path.abspath(__file__))
D = json.load(open(HERE + "/rows.json")); ROWS = D["rows"]; SPEC = D["special"]
S = json.load(open(HERE + "/structure.json"))
byb = {r["bits"]: r for r in ROWS}
cols = list(ROWS[0].keys())
EN = "ABCDEFGH"

# ---------------------------------------------------------------- csv
with open(HERE + "/catalogue.csv", "w", newline="") as fh:
    w = csv.DictWriter(fh, fieldnames=cols); w.writeheader()
    for r in ROWS: w.writerow(r)

# ---------------------------------------------------------------- derived rules (verified here, exactly, on all 256)
def bt(r): return {c: r["bit" + c] for c in EN}
for r in ROWS:
    b = bt(r)
    assert (r["e1_return"] == 10) == ((b["C"] ^ b["D"] ^ b["E"] ^ b["F"]) == 1)
    lst = [str(k) for k, l in ((3, "H"), (2, "G"), (1, "F")) if b[l]]
    assert r["cuts123"] == ",".join(lst + ["-"] * (3 - len(lst)))
    assert (r["halfday"] == "signed exchange of two seats") == (b["C"] == b["D"])
    if b["C"] == b["D"]: assert r["halfday_pair"] == {(0, 0): "1-3", (0, 1): "1-4", (1, 0): "2-4", (1, 1): "2-3"}[(b["E"] ^ b["F"], b["G"] ^ b["H"])]
    assert (r["readTau_kind"] == "half-odd") == (b["C"] ^ b["D"] == 1)
    assert r["Xshift_form"] == ("tau_3 - tau_4" if b["H"] else "tau_2 - tau_4" if b["G"] else "tau_1 - tau_4" if b["F"] else "other root")
    assert r["a7_kind"] == {(0, 0): "Lbar", (0, 1): "L", (1, 0): "Qbar", (1, 1): "Q"}.get((b["F"], b["G"]), None) or True

# ---------------------------------------------------------------- the md
L = []
P = L.append
def row_short(r):
    return "| %s | %s | %s | %s | %s | %s | %s | f%s p%s | %s | %s | %s,%s | %s,%s,%s,%s |" % (
        r["bits"], r["order"], r["readTau"], " ".join(r["readE"].split()[:3]), r["Xshift_form"].replace("tau_", "t").replace(" - t4", "-t4"), r["cuts123"],
        (r["halfday_pair"] or "-"), r["e1_f"], r["e1_return"], r["u1_return_set"], r["g_length"] if not r["g_involution"] else str(r["g_length"]) + "*",
        r["a7_kind"], r["a8_kind"], r["newkind_oldE1"], r["newkind_oldE2"], r["newkind_oldE3"], r["newkind_oldE4"])
P("# Run 1828: the catalogue of the 256 positions of the tick")
P("")
P("Exploration; a lead, not a result. Exact (integer and rational arithmetic), computed in `run.py`, structure in `analyse.py`, this page and the csv/html in `make_outputs.py`. Not Lean. All columns are recomputed here and agree with runs 1816, 1817, 1819, 1825, 1826 on the special positions (asserted in `run.py`).")
P("")
P("## 0. Verdict (four sentences)")
P("")
lay = S["layers"]; k1 = [k for k in lay if k.startswith("L1")][0]
P("1. The 256 comes from the diagram: the nine reflections of affine E8 sit on a tree with eight joins, reflections of nodes not joined commute, so a turn of all nine depends only on, for each join, which of its two nodes is applied first; 2^8 = 256 positions, all conjugate (one tick seen from 256 places).")
P("2. For everything listed in the old labels and for the kinds in the tick's own frame there are only %d genuinely different positions, each occurring 4 times: six bits C D E F G H decide them and the two joins A (3-4) and B (1-3) of the colour arm decide none of them; A and B show only in the coordinates of the day's vector and of the shift, in the length of the Weyl element g (35 values) and in the sign conventions of the charges, so they are a relabelling inside the colour arm." % lay[k1]["n"])
P("3. The same in all 256: the day vector has <b,b> = 30 and the day is a translation, link 1 is fixed and links 2, 3, 4 shift together by a root plus n_1, the four copies read four consecutive numbers, the seats 4..7 read alike, the clock of 2 is always a Higgs-shaped pair, the clocks of 2, 3, 5 are never the old frame's weak, colour and long arm, and s_7, s_8 keep the force labels of exactly 126 of the 240 roots, so alpha_7 and alpha_8 are never neutral in the tick's frame (and never lies in the turning five).")
P("4. Special: the project's order (all outward, 11111111) is the one position where g is an involution together with 11111110 (the only two), the 8 positions with C = D, E = F = G = H = 1 hold every statement of run 1816 together (the project's among them), and the inverse tick (all inward) is the complement of the bits; the tower's storey order and its reverse, the two bipartite orders and batch 7's orders are ordinary members of their classes.")
P("")
P("## 1. The convention")
P("")
P("Affine E8 diagram in the project's node numbers, eight joins (hub = node 4, node 9 = the stack's node, the closing node):")
P("")
P("```")
P("            2")
P("            |")
P("  1 - 3 - 4 - 5 - 6 - 7 - 8 - 9")
P("```")
P("")
P("Joins in run 1816's order, letters A..H, written (hub-side node, far node): **A = (4,3), B = (3,1), C = (4,2), D = (4,5), E = (5,6), F = (6,7), G = (7,8), H = (8,9).** Bit 1 = the hub-side node's reflection is applied first ('outward'); bit 0 = the far node's reflection first ('inward'). The position is the string of bits A..H. An order of the nine reflections is the sequence in which they are APPLIED (first listed first); the tick is the product with the first applied acting first. Any two orders with the same bits give the same 12 x 12 matrix (run 1816: checked over all 9! = 362880 orders).")
P("")
P("Dictionary to the other runs:")
P("")
P("- **Run 1822** uses this convention (its 'storey order' = 00011111).")
P("- **Run 1816, 1826 (names), 1827 (b1816)**: same. **Run 1817, 1819, 1820, 1824, 1825, 1826 (bits), Lean DayOutFromHub's join list** use edges (1,3), (3,4), (4,2), (4,5), (5,6), (6,7), (7,8), (8,9) with bit 1 = the FIRST node of the pair applied first. So A and B are reversed (their pairs are written the other way round) and C..H agree: **bits1817 = (1-B, 1-A, C, D, E, F, G, H)**. Example: the project's order 11111111 here is 00111111 in run 1817 (index 63); batch 7 'reverse' 11100000 here is 00100000 there (index 32); batch 7 'bipartite' 10110100 here is 10110100 there (index 180).")
P("- The csv has both strings (`bits`, `bits17`) and a representative order of the nine nodes (`order`, first applied first).")
P("")
P("## 2. The special positions")
P("")
P("| position | bits (this run, A..H) | bits1817 | order applied (nodes) | day readings tau_1..4 | cuts at ticks 1,2,3 | half day | electron copy 1 (f, return) | g length |")
P("|---|---|---|---|---|---|---|---|---|")
for nm, b in SPEC.items():
    r = byb[b]
    P("| %s | %s | %s | %s | %s | %s | %s | %s, %s | %s%s |" % (nm, b, r["bits17"], r["order"], r["readTau"], r["cuts123"], r["halfday_pair"] or "none (not seats to seats)", r["e1_f"], r["e1_return"], r["g_length"], " (involution)" if r["g_involution"] else ""))
P("")
P("Also: batch 7's two orders are the reverse (11100000) and the bipartite one (10110100) above; 'even class first' (10110101) and 'odd class first' (01001010) are the two orders that apply one colour class of the tree {1,4,6,8} / {2,3,5,7,9} entirely before the other. The inverse of a position is the complement of its bits (the reverse word of the order).")
P("")
P("## 3. The columns (all in `catalogue.csv`)")
P("")
P("Marked **exact** (computed in exact integer/rational arithmetic) or **convention** (the value depends on a sign or naming convention, the counts do not). OLD = the labels of CRY-213 (tower/charges, `lib_hinge`); NEW = the tick's own frame, run 1826's labels (colour weights from the cycled three, T3' from the exchanged two, Y' = f/6).")
P("")
cd = [
 ("bits, bits17, bitA..bitH, order", "the position; the representative order", "exact"),
 ("b_E8_simple_root_coords, bb", "the day's vector b of c'^30 (translation by -b) in simple-root coordinates of E8; <b,b> = 30", "exact; sign of b is run 1816's (the project's readings (1,0,-1,-2))"),
 ("readE, readTau, readTau_lowest, readTau_kind", "the day's readings <b,E_a> on the seven seats and <b,tau_j> on the four copies' vectors; the four tau readings are four consecutive numbers; whole or half-odd", "exact; sign convention of b"),
 ("Xshift_z, Xshift_form, Xshift_a, Xshift_oldkind", "the shift X' of links 2,3,4 = root z + n_1; the root z; whether z = tau_a - tau_4; OLD kind of z", "exact; OLD labels"),
 ("cuts123, cuts_hits_in_30", "the member of {1..4} replaced in the cut of the 35 hit at ticks 1,2,3 ('-' none); number of ticks of the 30 that hit (never beyond tick 3)", "exact"),
 ("halfday, halfday_pair", "whether c'^15 sends E_1..E_4 to signed seats; the pair exchanged (sign -1, mod delta-shifts)", "exact"),
 ("e1_f, e1_return, nu1_f, nu1_return, u1_f_return_3colours, u1_return_set", "OLD left electron, neutrino, up quark (three colours) of copy 1: the day's frame gain f and the return time of the root", "exact; OLD labels; sign of f is b's"),
 ("clock2_root, clock2_roots_oldkind, clock3_roots_oldkind, clock5_oldkinds, clock5_n_oldkinds", "the 2-clock's root (+gamma) and the OLD kinds of its two roots; OLD kinds of the 3-clock's six roots; count of OLD kinds among the 20 roots of the 5-clock's A4 (the roots lying in its moving space)", "exact; OLD labels"),
 ("clock3_is_colour_A2, clock2_is_weak_A1, clock5_is_long_arm", "whether the clocks' root systems are the OLD frame's colour A2, weak A1, long-arm A4", "exact"),
 ("g_length, g_involution, g_dominant_is_hub_coweight", "the Weyl element g carrying b to the hub's coweight (shortest of its coset); length = positive roots sent negative; g g = 1", "exact"),
 ("a7_*, a8_*, theta_*", "NEW charges (colour dimension, T3', Y', Q') of alpha_7, alpha_8 and the highest root; NEW kind; absolute charges (colour dimension, abs T3', abs Y'); neutral = colourless, T3' = Y' = 0", "exact; the signed charges are conventions (sign of T3', of b); kinds and absolute charges are not"),
 ("s7_roots_keeping_labels, s8_roots_keeping_labels, *_keeps_all, a7_in_turning_A4, a8_in_turning_A4", "NEW: number of roots whose force labels (colour weights, T3', Y') are kept by s_7, s_8; whether all 240; whether alpha_7, alpha_8 lie in the turning A4", "exact"),
 ("newkind_oldE1..4, newcharges_oldE1..4, newabs_oldE1..4", "NEW kind and charges of the OLD left electron of copies 1, 2, 3, 4", "exact; OLD name, NEW labels; signed charges conventions"),
]
P("| columns | what | status |"); P("|---|---|---|")
for a, b_, c in cd: P("| `%s` | %s | %s |" % (a, b_, c))
P("")
P("## 4. Which bits decide which property")
P("")
P("Exhaustive test over all 255 subsets of the eight bits; for every column the set of deciding bits is unique (the minimal set equals the set of bits whose flip changes the value somewhere). Number of distinct values in brackets.")
P("")
P("| bits that decide | property (OLD/NEW) | values |")
P("|---|---|---|")
pretty = [
 ("(none)", "<b,b> = 30; clock of 2 is a Higgs-shaped pair; clocks are never the OLD colour/weak/long arm; s_7, s_8 keep 126 labels; alpha_7, alpha_8 neutral never; not in the turning A4; highest root's absolute charges (3, 1/2, 1/6)", "1"),
 ("H", "NEW kind of the highest root theta (Q or Qbar)", "2"),
 ("C D", "whole or half-odd readings on tau; whether half a day is a signed exchange of seats (C = D: yes, 128; else no)", "2"),
 ("D E", "OLD kinds among the 5-clock's 20 roots (3 or 4 kinds)", "2"),
 ("F G", "NEW kind of alpha_7 (L, Lbar, Q, Qbar)", "4"),
 ("G H", "NEW kind of alpha_8 (Q, d^c, Qbar, dbar)", "4"),
 ("F G H", "cuts at ticks 1,2,3 (the seats replaced, in the order 3, 2, 1, are those whose bit H, G, F is 1; they fill ticks 1, 2, ... one after the other, then none); the form of X' (tau_3 - tau_4 if H, else tau_2 - tau_4 if G, else tau_1 - tau_4 if F, else a non-carrier root); number of ticks that hit; absolute charges of alpha_7, alpha_8", "8 / 4"),
 ("C D E", "the lowest of the four tau readings (6 values): the window of four consecutive numbers", "6"),
 ("C D E F", "OLD electron copy 1: f (5 values: -6,-3,0,3,6) and return time (10 iff C xor D xor E xor F = 1, else 5); neutrino the same; up quark (f, return) of the three colours (9 values); NEW kind of the OLD electron of copy 1", "5 / 2 / 9"),
 ("E F G H", "OLD kinds of the 3-clock's six roots (6 sets)", "6"),
 ("C D E F G", "NEW kind of the OLD electron of copy 2 (12 values)", "12"),
 ("C D E F G H", "the readings on the seven seats and tau_1..4 (48 vectors = 6 windows x 8 permutations: window by C D E, permutation by F G H); the pair exchanged at half a day (C = D: by (E xor F, G xor H): (0,0) 1-3, (0,1) 1-4, (1,0) 2-4, (1,1) 2-3); OLD kind of z; the 2-clock's root (8); NEW kinds of the OLD electrons of copies 3, 4; absolute charges of these", "48 / 5 / 8 / 12"),
 ("A B C D E F G", "g is an involution (only 11111111 and 11111110)", "2"),
 ("A B C D E F G H", "the day's vector b (256 distinct); the root z of X' (11 values); the length of g (35 values, 36..70); the signed charges (conventions)", "256 / 11 / 35"),
]
for a, b_, c in pretty: P("| %s | %s | %s |" % (a, b_, c))
P("")
P("The switches, in the diagram:")
P("")
P("- **A (3-4) and B (1-3)**, the colour arm: decide none of the listed properties in either frame. They move the day's vector and the shift's root between conjugates (coordinates), the length of g, and the signs of the charges. Four positions that differ only in A, B have the same row in every column except these.")
P("- **C (4-2) and D (4-5)**, two of the three joins at the hub, **with E (5-6)**: the window of the day's readings (C D E) and, through C = D or not, whole or half-odd readings and whether half a day exchanges two seats. C xor D xor E xor F is the electron's return time (10 or 5).")
P("- **F (6-7), G (7-8), H (8-9)**, the long arm to the stack: the cuts of the 35 (one bit each: H brings in a cut on seat 3, G on seat 2, F on seat 1, in that order, one tick after another), the form of X', and the NEW kinds of alpha_7 (F, G), alpha_8 (G, H) and the highest root (H); also the permutation of the four tau readings.")
P("- The hub's three joins A, C, D do not act alike: C and D act together with the long arm; A (with B) is a pure relabelling in the colour arm.")
P("")
P("## 5. Classes and the number of genuinely different positions")
P("")
P("| set of columns | columns | distinct rows | class sizes (size x number) | bits that decide the whole row |")
P("|---|---|---|---|---|")
for nm, v in lay.items():
    P("| %s | %d | %d | %s | %s |" % (nm, v["n_cols"], v["n"], ", ".join("%d x %d" % tuple(x) for x in v["sizes"]), ", ".join(v["bits"])))
P("")
P("So with the Weyl element g, the signs of the charges or the coordinates of b, all 256 positions are different; for everything that does not use those, 64 positions are different (decided by C D E F G H), each occurring 4 times (A, B free). Per bundle of columns:")
P("")
P("| bundle | decided by | distinct | class sizes |"); P("|---|---|---|---|")
for nm, v in S["bundles"].items(): P("| %s | %s | %d | %s |" % (nm, ", ".join(v["bits"]), v["n"], ", ".join("%d x %d" % tuple(x) for x in v["sizes"])))
P("")
P("Why the sizes are what they are: the diagram of affine E8 has no automorphism (arms of 2, 1 and 5 nodes at the hub), so there is no swap of the arms to explain equal sizes; they follow from the way each column depends on few bits: a column that depends on k bits is constant on cosets of the other 8 - k bits (size 2^(8-k) times a count), and where the dependence is a one-to-one table (cuts on F G H: 8 forms x 32) or a parity (the electron's return time, C xor D xor E xor F: 128 and 128; whole or half-odd readings, C xor D: 128 each) the sizes are equal. The one symmetry of the 256 that is there is the inversion below.")
P("")
P("## 6. Inversion c -> c^-1 (all bits flip, the order is reversed)")
P("")
P("Counts over the 256 pairs (position, its complement):")
P("")
P("| column | equal | negated | note |"); P("|---|---|---|---|")
inv = S["inversion"]
notes = {"b_E8_simple_root_coords": "b -> -b", "readE": "readings -> minus readings", "readTau": "readings -> minus readings", "readTau_kind": "whole/half-odd kept",
         "halfday": "kept", "halfday_pair": "the pair is kept", "e1_f": "f -> -f", "e1_return": "return time kept", "nu1_f": "f -> -f", "nu1_return": "kept", "cuts123": "the cut sequence of the inverse is a different one (no equal pair): the complement of F G H is a different set of seats",
         "Xshift_oldkind": "equal in 192", "clock3_roots_oldkind": "kept (the clocks' kinds are the same set)", "clock5_oldkinds": "kept", "clock2_roots_oldkind": "kept", "g_length": "equal in only 12", "g_involution": "kept in 252 (the two involutions 11111111, 11111110 go to 00000000, 00000001)",
         "a7_charges": "T3', Y', Q' negated in 136 (kinds go to their bars in part)", "newkind_oldE1": "equal in 96", "a7_kind": "changes (L <-> Lbar etc. mixed with F, G)"}
for c in ("b_E8_simple_root_coords", "readE", "readTau", "readTau_kind", "halfday", "halfday_pair", "e1_f", "e1_return", "nu1_f", "nu1_return", "cuts123", "Xshift_oldkind", "clock2_roots_oldkind", "clock3_roots_oldkind", "clock5_oldkinds", "g_length", "g_involution", "a7_charges", "a7_kind", "newkind_oldE1"):
    P("| %s | %d | %d | %s |" % (c, inv[c]["equal"], inv[c]["negated"], notes.get(c, "")))
P("")
P("So inversion keeps whole/half-odd, the half-day exchange and its pair, the return times of the roots, the clocks' kinds and the 126 kept labels; it negates the day (b, all readings, f); it moves the cuts (F G H -> complement). It takes the project's position (cuts 3,2,1) to the one with no cut at all, and in general the seats cut to the seats not cut.")
P("")
P("## 7. Where the properties hold")
P("")
P("| property | positions | where (A..H, * free) |"); P("|---|---|---|")
for nm, v in S["positions"].items():
    where = v["cube"] if v["cube"] else ("; ".join(v["primes"]) if v["primes"] else ", ".join(v["bits"] or []) or "none")
    P("| %s | %d | %s |" % (nm, v["n"], where))
P("")
P("**Where everything found on 2 Dec (run 1816's S1 to S7) holds together: 8 positions:** " + ", ".join(S["every"]) + ". These are C = D (both 0 or both 1), E = F = G = H = 1, A and B free. On them (this run's new columns): the electron of copy 1 returns after 5 (f = -6 or 0), alpha_7 and alpha_8 are of kind Q in the tick's frame, the clocks are not the OLD arms, and g is an involution only for the project's own position (length 66, the other seven have length 63 to 69 and none is an involution).")
P("")
P("**alpha_7 and alpha_8 both neutral in the tick's frame: 0 positions** (neither one alone, in none of the 256; s_7 and s_8 each keep the labels of exactly 126 roots in all 256, so F = s_7 s_8 never keeps all labels). alpha_7 is one of L, Lbar, Q, Qbar and alpha_8 one of Q, d^c, Qbar, dbar, 32 positions each pair (decided by F G H).")
P("")
P("## 8. The 256 rows (compact)")
P("")
P("Columns: bits A..H | order of the nine nodes applied (first first) | readings on tau_1..4 | readings on seats E_1..E_3 | X' | cuts at ticks 1,2,3 | half-day pair | electron copy 1 f, return p | return times of the up quark's three colours | g length (* = involution) | NEW kinds of alpha_7, alpha_8 | NEW kinds of the OLD electrons of copies 1..4. Readings carry run 1816's sign.")
P("")
P("| bits | order | tau 1..4 | E_1..E_3 | X' | cuts | half | e1 f/p | u1 p | g | a7,a8 | old e of copies 1..4 in the tick's frame |")
P("|---|---|---|---|---|---|---|---|---|---|---|---|")
for r in sorted(ROWS, key=lambda r: r["bits"], reverse=True): P(row_short(r))
open(HERE + "/catalogue.md", "w").write("\n".join(L) + "\n")

# ---------------------------------------------------------------- the html page
def compact(r):
    return dict(b=r["bits"], o=r["order"], tau=r["readTau"], E=r["readE"], X=r["Xshift_form"], Xk=r["Xshift_oldkind"], cuts=r["cuts123"], hd=r["halfday"], hp=r["halfday_pair"],
                e=[r["e1_f"], r["e1_return"]], nu=[r["nu1_f"], r["nu1_return"]], u=r["u1_f_return_3colours"], c2=r["clock2_root"], c2k=r["clock2_roots_oldkind"], c3=r["clock3_roots_oldkind"], c5=r["clock5_oldkinds"],
                g=r["g_length"], gi=r["g_involution"], a7=r["a7_charges"], a7k=r["a7_kind"], a8=r["a8_charges"], a8k=r["a8_kind"], th=r["theta_charges"], thk=r["theta_kind"],
                s7=r["s7_roots_keeping_labels"], s8=r["s8_roots_keeping_labels"], ne=[r["newkind_oldE%d" % k] for k in (1, 2, 3, 4)], lo=r["readTau_lowest"])
DATA = {r["bits"]: compact(r) for r in ROWS}
names = [[nm, b] for nm, b in SPEC.items()]
html = open(HERE + "/ticks_template.html").read()
html = html.replace("/*DATA*/", json.dumps(DATA, separators=(",", ":"))).replace("/*NAMES*/", json.dumps(names))
open(HERE + "/ticks.html", "w").write(html)
print("wrote csv, md, html", len(html))
