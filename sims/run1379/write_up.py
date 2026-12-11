"""Writes notes/storeys/lines-by-address.md and .json from sims/run1379/results.json (run 1379)."""
import json, os
from collections import Counter
root = os.path.dirname(os.path.dirname(os.path.dirname(os.path.abspath(__file__))))
R = json.load(open(os.path.join(root, "sims/run1379/results.json")))
J = R["leftover_sets_join"]
SH = R["shapes"]
L = []
w = L.append

WORDS = {
 0: ("two roots with four slots each (each leaves out one slot, different slots a and b) and one root with the two slots {a, b}; every slot is held by exactly two of the three. On the room's five the three place-sets do not overlap and cover all five places: a pair, a pair and a single place.",
     "The root with two slots sits on one place; each four-slot root sits on a pair of places."),
 1: ("a root with four slots, and two roots with three slots; every slot is held by exactly two of the three (4 + 3 + 3 = 10). On the room's five: a pair of places and two sets of four places (2 + 4 + 4 = 10), every place held by exactly two.",
     "The mirror kind of shape 1: forces' side twice-covered, room's side twice-covered."),
 2: ("one root that is a pure slot-to-slot step (e_a minus e_b, no place at all) with a root holding three slots and a root holding two slots, the indicators of the two sets adding to the all-slots vector minus the step (3 + 2 = 5). On the room's five: no place for the step, a single place p and the four other places.",
     "A forces' own root acting between a pair of things at a place and its complement."),
 3: ("on the forces' five: a root with four slots, a root with no slot and a root with one slot (4 + 0 + 1 = 5); on the room's five: a pair of places, a pure place-to-place step (e_p minus e_q, no slot) and a root on three places (2 + 0 + 3 = 5).",
     "A room's own root (place step, no slot) with a four-slot root on a pair of places and a one-slot root on three places."),
 4: ("a pure slot-to-slot step, a root with four slots on a pair of places and a root with one slot on three places (forces: 0 + 4 + 1 = 5; room: 0 + 2 + 3 = 5).",
     "Same sorts of things as shape 4 but the pure step is on the forces' side."),
 5: ("a pure place-to-place step, a root with three slots on four places and a root with two slots on one place (forces: 3 + 0 + 2 = 5; room: 4 + 0 + 1 = 5).",
     "Same sorts as shape 3 with the room's pure step in the line with a copy-shaped ten and a copy-shaped five."),
 6: ("three pure slot-to-slot steps around a triangle of three slots (a-b, b-c, c-a); no place anywhere. One for each triple of the five slots: 10.",
     "The forces' own triangles."),
 7: ("three pure place-to-place steps around a triangle of three places; no slot anywhere. One for each triple of the five places: 10.",
     "The room's own triangles."),
}
SWAP = {0: 1, 1: 0, 2: 3, 3: 2, 4: 5, 5: 4, 6: 7, 7: 6}

w("# The 1120 lines by the two addresses; what the leftover sets join; the second forty's lines; the Higgs-shaped pairs and the clocks")
w("")
w("Run 1379, 28 Nov 2026. Exact (integers, fractions), one round, no Lean. Raw: `sims/run1379/results.json`; code `sims/run1379/run.py`; notes `sims/run1379/lab_notes.md`. Labels from `tower/standard_model.py`. The 1120 lines and their kinds (carrier / matter / other) are built as in run 1370 (copied line code; checked: my coarse kinds equal run 1370's table, 40 / 320 / 120 / 576 / 64). Names are ASSUMED as the atlas gives them (colour = slots 0, 1, 2 of the forces' five; weak = slots 3, 4, slot 3 the charged one; room places numbered by arrival, 0 at slab 5, 1 to 3 the three copies, 4 the fourth copy; the sixteen's member names; mirror = a copy turned over, written ~). Everything else is a computed fact about E8.")
w("")
w("Words used. A *slot-set* of a root is the set of the forces' five slots it holds; a *place-set* is the same on the room's five places. A root holds either a set (of 1 to 4), or is a *pure step* e_a minus e_b (the 20 roots with no set), or the 20 on the other five. In 5 x the traceless coordinates a k-set is its indicator minus k/5; a step is +1 at a, -1 at b. *Shape of a line* = the three roots' (slot-set, place-set) pairs up to any renumbering of the five slots and (separately) of the five places (this is a symmetry of E8: the two A4 Weyl groups) and up to negating the whole line. **Computed.**")
w("")
w("## 1. Hunt 3: the 1120 lines by the two addresses")
w("")
w("**Answer: 8 shapes, adding to 1120 (300 + 300 + 150 + 150 + 100 + 100 + 10 + 10). The addresses of the three roots of every line add to nought on both fives (computed on all 1120).** In plain words the fixed way: count a k-set as the indicator of its slots and a step as plus one at its start and minus one at its end; for every line the three roots' vectors add to the same whole number of copies of the all-five vector (twice, once or nought), on the forces' five and on the room's five.")
w("")
w("| # | lines | the three roots (cells) | forces' five | room's five | by what the members are (run 1370 kinds) |")
w("|---|---|---|---|---|---|")
for s in SH:
    i = s["id"]
    f, r = WORDS[i][0].split(" On the room's five: ") if " On the room's five: " in WORDS[i][0] else (WORDS[i][0], "")
    if i >= 3 and i <= 5:
        f, r = WORDS[i][0].split("; on the room's five: ") if "; on the room's five: " in WORDS[i][0] else WORDS[i][0].split(" (forces: ")[0], ""
    kinds = "; ".join("%s %d" % (k, n) for k, n in sorted(s["by_kind_of_member"].items(), key=lambda kv: -kv[1]))
    w("| %d | %d | %s | sizes %s | sizes %s | %s |" % (i + 1, s["lines"], " + ".join(s["cell_triple"]), s["forces_set_sizes_this_reading"], s["room_set_sizes_this_reading"], kinds.replace("carrier-or-storey<=5", "storey<=5 root")))
w("")
w("The shapes in plain words (a root with k slots on m places is a set-root; a step is a pure e_a minus e_b):")
w("")
for i in range(8):
    w("%d. **%d lines.** Forces/room: %s" % (i + 1, SH[i]["lines"], WORDS[i][0]))
w("")
w("The reading used for each shape picks one of the line's two signed readings; the other reading has every k replaced by 5 - k (sets complemented). Within one line the cells are: (10,5) = 2 slots on 1 place, (5bar,10) = 4 slots on 2 places, (10bar,5bar) = 3 slots on 4 places, (5,10bar) = 1 slot on 3 places, (24,1) = step on the forces' five, (1,24) = step on the room's five (run 1371's cells).")
w("")
w("**Is the table the same read from the two sides?** Computed three ways:")
w("")
w("- The forces' side alone (shape of the three slot-sets up to slot renumbering): 8 shapes. The room's side alone: 8 shapes. The two tables are equal literally (same keys, same counts), and also with every set complemented. So each side alone already tells all 8 apart: the forces' pattern fixes the room's pattern.")
w("- Joint table, roles swapped: new forces' pattern := the room's pattern with every set complemented (minus sign), new room's pattern := the forces' pattern. The table maps onto itself: shape 1 <-> 2 (300, 300), shape 3 <-> 4 (150, 150), shape 5 <-> 6 (100, 100), shape 7 <-> 8 (10, 10). **Exact, with the complement on exactly one of the two sides** (either side: both variants hold). Without the complement the swapped table is NOT the table (it fails). The complement is forced: the cells are (k, 3k mod 5) and (kr, 5 - kf) is the only reading of the swap that lands on cells.")
w("- The exchange itself as a permutation of the 240 roots: I trade the two addresses (new forces' address = signed permutation of the old room address, new room's = signed permutation of the old forces') and test every one of 120 x 120 x 4 choices: **28800 are permutations of the 240 roots (run 1371's count), all with one of the two sides negated (14400 each way)**; they are isometries and send lines to lines (checked for one on all 1120 lines). 72 of them (3! x 3! x 2) also match the atlas's class map exactly (slot 4 <-> place 0, slot 3 <-> place 4, colour slots <-> places 1, 2, 3, either order of each three) and each carries storey 5 onto the second forty.")
w("- Refined by the atlas's names (slot class: colour / slot 3 / slot 4; place class: place 0 / copies 1, 2, 3 / place 4; a set counted by its numbers in each class): 144 named shapes. The refined table is invariant under the exchange of classes (colour <-> copies' places, slot 3 <-> place 4, slot 4 <-> place 0) with one side complemented (both variants hold), and not without the complement. So the mirror of atlas 2.4 holds for the lines as a whole table: **not broken** as a guide. (It is a statement about an exchange that exists; the choice among the 72 and among the 28800 is not forced.)")
w("")
w("## 2. Hunt 6: what the leftover sets join")
w("")
w("Each root lies on 28 lines; a root and its opposite lie on the same 28 geometric lines, counted once here per pair {r, -r} (a line is read with its matter members unmirrored if it has any, else with the lower-numbered of r, -r). Descriptors: `u@q` a member of the copy at place q (the colours are not told apart here); `u~` the turned-over member (a mirror copy's root); for a Higgs-shaped or triplet root the pair of places is written j, k (its own two places) and other places q1, q2, ...; for a root of slab 5 (own place 0) or the nu^c of copy k (own places 0 and k: j = place 0) the tags are relative to the set's own places. The full tables (every address pair, with the root's own sign) are in the json; here the pooled ones, same place number = same q.")
w("")
for name, d in J.items():
    w("### " + name)
    w("")
    w("%d roots in %d opposite pairs; %d lines through the pairs (28 each). By the kinds of the other two roots: %s." % (d["roots_in_set"], d["pairs_of_opposite_roots"], d["lines_through_a_pair_of_the_set"], "; ".join("%s %d" % (k.replace("carrier-or-storey<=5", "storey<=5 root"), n) for k, n in d["by_kind_of_the_other_two"].items())))
    w("")
    mat = [x for x in d["by_address_pooled"] if all("@copy" in a for a in x["joins"])]
    oth = [x for x in d["by_address_pooled"] if not all("@copy" in a for a in x["joins"])]
    if mat:
        w("A root of this set joins (matter members, pooled over the roots of the set and over the colours):")
        w("")
        w("| joins | | lines |")
        w("|---|---|---|")
        for x in mat:
            w("| %s | %s | %d |" % (x["joins"][0], x["joins"][1], x["count"]))
        w("")
    w("%d further address pairs with non-matter members (full list in the json); the largest groups:" % len(oth))
    w("")
    grp = Counter()
    for x in oth:
        k0 = x["joins"][0].split("[")[0]; k1 = x["joins"][1].split("[")[0]
        grp[tuple(sorted((k0, k1)))] += x["count"]
    for k, n in sorted(grp.items(), key=lambda kv: -kv[1]):
        w("- %s + %s: %d lines" % (k[0], k[1], n))
    w("")

PLAIN6 = """**In plain words, set by set.**

- **Slab 4's twelve** (a pure step from a colour slot to a weak slot or back; no place): 96 of its 168 lines join two things *of one and the same copy* (same place q): a member with the turned-over member of another name (u^c with turned-over d, u^c with turned-over u, d with turned-over e^c, turned-over d^c with e, or nu, turned-over e^c with u). 36 join a Higgs-shaped root on a pair of places {j,k} to the colour triplet root on the *same* pair {j,k}. 18 join a colour/weak carrier (a forces' step among colour slots or between the weak slots) with another slab 4 root, and 18 join two slab 5 roots at place 0.
- **Slab 5's twenty** (all at place 0, none carries a copy's name): 160 lines join two things of one copy q (a member with the turned-over member of another name: d^c with turned-over d or u, e with turned-over d, nu with turned-over u or u^c, and so on); 36 join a Higgs-shaped root on {q1,q2} with a triplet root on the *complementary* pair {q3,q4} (place 0 is the fifth place; the three sets cover all five places once); 18 join two triplet roots on complementary pairs; 6 join two Higgs-shaped roots on complementary pairs; the remaining 60 join a slab 5 root to a colour/weak carrier (24) or to a slab 4 root (36).
- **The 36 colour-triplet roots** (one colour slot alone or left out, on a pair of places {j,k}): 288 of 504 lines join matter: on the pair's own copies d at j with u at k (and with j, k swapped), d^c at j with nu^c at k, e^c at j with u^c at k; on two copies q1, q2 outside the pair d^c with u^c, d with nu, e with u. The rest: triplet + copy-to-copy carrier (72), triplet + a colour/weak carrier or slab 5 root (72), triplet's own Higgs-shaped root + slab 4 or slab 5 (72).
- **The 24 Higgs-shaped roots** (a weak slot left out or alone, on a pair of places {j,k}): 192 of 336 lines join two matter roots, always a weak-a-half member to a weak-nought member of *different* copies (never inside one copy); 96 of the 192 join the pair's own two copies j and k (u or d at j with u^c at k, e or nu at j with nu^c at k, either way round), and 96 join the *complementary* two copies (d with d^c, d^c with u, e with e^c, e^c with nu; for the pair {1,2} these are copies 3 and 4). 72 join a slab 4 or slab 5 root to a triplet root; 48 join a Higgs-shaped root to another Higgs-shaped root through a copy-to-copy carrier; 24 join a Higgs-shaped root to a root of storey 5 (12 with the weak step w3 - w4, 12 with a slab 5 root).
- **The 12 copy-to-copy carriers** (pure place-to-place steps, e_j minus e_k, no slot): 96 of 168 lines join the *same member* of copy j and the turned-over member of copy k (u@j with u~@k and so on: 9 lines for each of the eight quark rows (u, d, u^c, d^c, either way round), 3 for each of the eight lepton rows); 36 join two triplet roots, 24 join two Higgs-shaped roots, 12 join two other carriers (the triangles of three places).
- **The 8 neutrino conjugates** (nu^c of the four copies and of their mirrors; places 0 and k, j = place 0): 112 lines: 40 join a forces' own or slab 5 root with a member of copy k (d, e^c, u, u^c with the slab 5 roots at place 0); 36 join d^c at the same copy with a triplet on {0,k}-pair; 24 join a Higgs-shaped root with e or nu of another copy q; 12 join a copy-to-copy carrier with nu^c of another copy.
"""
for ln in PLAIN6.split("\n"): w(ln)
w("")
# hunt 9
w("## 3. Hunt 9: the second forty's own lines")
w("")
w("The second forty = the 40 roots with no colour and no charge (colourless, electric charge nought; computed from the labels: 40). It consists of: nu (8: four copies and their four mirrors), nu^c (8), the 12 neutral Higgs-shaped roots (weak slot left out: 'Higgs0'), and the 12 copy-to-copy carriers. It shares no root with storey 5 (checked).")
w("")
w("- **Lines wholly inside the second forty: %d. Inside storey 5: %d** (computed both). Each root of either forty lies on exactly 6 inner lines (12 other roots met, as the atlas says). Of the 1120 lines: 640 have no root in the second forty, 440 have exactly one root (up to sign), none has exactly two, 40 have three (same for storey 5). All 72 class-matching exchanges carry storey 5 onto the second forty." % (R["lines_wholly_inside_the_second_forty"], R["lines_wholly_inside_storey5"]))
w("- By kind (the second forty's inner lines): %s." % "; ".join("%s: %d" % (k, n) for k, n in R["second_forty_inner_lines_by_kind"].items()))
w("")
w("What its roots join, by address (all 40 lines; j, k, l, m places 1 to 4; `carrier[a->b]` the step from place a to place b; nu~ a turned-over member):")
w("")
w("- **4 lines: carrier + carrier + carrier**: the four triangles of three of the four copy places (carrier[a->b], carrier[b->c], carrier[c->a]).")
w("- **12 lines: a neutral Higgs-shaped root on {j,k} (weak slot 4 alone) + a carrier from k to l + a neutral Higgs-shaped root on {j,l} (all but slot 4)**: the carrier moves the Higgs-shaped pair from {j,k} to {j,l}; 12 of these, 9 of them involving the fourth place.")
w("- **12 lines: a neutral Higgs-shaped root on {j,k} + nu^c of copy j + nu of copy k**: for each of the six pairs of places both ways round (nu^c of j with nu of k, and nu^c of k with nu of j); three of the six pairs include the fourth copy.")
w("- **6 lines: a carrier[a->b] + the turned-over nu of copy a + nu of copy b** (six ordered pairs a > b; three with the fourth copy), and **6 lines of the same kind with nu^c**.")
w("")
w("So the chargeless colourless roots, as carriers, do two things: (i) the 12 copy-to-copy carriers carry nu (and nu^c, and a Higgs0 pair) from one copy's place to another's, as the triangle of places; (ii) a neutral Higgs-shaped root on {j,k} is exactly the root that joins nu^c of copy j to nu of copy k (and nu^c of k to nu of j): the neutral part of the 'lepton pair between two copies'. Storey 5 does the same sort of thing on the forces' five (40 lines; the exchange maps one onto the other). The full list of the 40 with both addresses is in the json (`second_forty_inner_lines_by_address`).")
w("")
# higgs and clocks
H = R["higgs_pairs_vs_storey_clocks"]
w("## 4. The Higgs-shaped pairs and the clocks (our picture: \"it synchronizes clocks\"; tried, not concluded)")
w("")
w("Storey clocks (the turn of nodes 1..n, node 1 first; orders computed, equal to 2, 2, 6, 5, 8, 12, 18, 30). The turn of 24 (nodes 1 to 5, 7, 8) has order 24. The day of thirty moves a root by `pairing with beta = (-7,-9,-12,-15,-10,-6,-3,-1)` frames (run 1374's arrow).")
w("")
w("| pair {j,k} | copy j arrives at slab (clock) | copy k arrives at slab (clock) | both present from | the pair's four roots sit at slab (clock) | lcm of the two copies' clocks |")
w("|---|---|---|---|---|---|")
for k, v in H.items():
    w("| %s | %d (%d) | %d (%d) | %d | %s (%s) | %d |" % (k, v["copy_j_arrives_at_slab"], v["clock_of_copy_j(order of that storey's turn)"], v["copy_k_arrives_at_slab"], v["clock_of_copy_k"], v["storey_where_both_present"], v["the_pairs_four_roots_sit_at_slabs"][0], v["clock_of_the_pairs_storey"][0], v["lcm_of_the_two_copies_clocks"]))
w("")
w("- Copies arrive at slabs 6, 7, 8, 8 (places 1, 2, 3, 4). **For five of the six pairs the pair's own roots sit exactly at the storey where both copies are present** (slab 7 for {1,2}, slab 8 for {1,3}, {1,4}, {2,3}, {2,4}). **{3,4} is the exception: both copies arrive at slab 8 but its four roots sit at slab 7**, one storey before. The clock of the pair's storey is the clock of the later copy for five pairs (18 or 30); the lcm of the two copies' own clocks is 36, 60, 60, 90, 90, 30 (not 30 or the day).")
w("- Frames the day gives the members: day(member of copy p) = base(name, colour) + p exactly, in all four copies (computed for all 128): the copies are an even ladder, one frame per place; the base depends on the member's name and colour only (e.g. e -4, nu -7, e^c 1, nu^c 0; the three colours of a quark in steps of 2: d 0, 2, -2). So e minus nu is 3 in every copy.")
w("- Frames of the Higgs-shaped roots: the day gives the 24 the values -4 to +4 (1, 2, 3, 4, 4, 4, 3, 2, 1); the four roots of the pair {1,2}: -4, -1, 1, 4; {1,3}: -3, 0, 0, 3; {1,4}, {2,3}, {2,4}: -2, -1, 1, 2; {3,4}: -3, 0, 0, 3. On each line the two other roots' frames add to minus the Higgs root's frame (checked on all 336 lines).")
w("")
mm = R["matter_matter_lines_through_H"]
w("**The table asked for: the day's frame difference across the %d matter + matter lines through a Higgs-shaped root** (member at the lower copy minus member at the higher copy; 96 lines join the pair's own copies, 96 the complementary copies):" % mm)
w("")
w("- Over all 192: the difference takes 19 values from -11 to 7; **0 on 8 lines only** (4 own-copy, 4 complementary). So the two joined things are NOT moved by the same number of frames; the difference is not a fixed amount either, over all lines.")
w("- It is a fixed amount once the places and names are told: **difference = (place j - place k) + c(names, colours)**, with c fixed by the two members' names and colours alone (verified for all lines through unmirrored members: determined). For the leptons (no colour) c is one number: e|e^c -5, e|nu^c -4, nu|e^c -8, nu|nu^c -7, and with the roles reversed 5, 4 ... (e^c|e 5, e^c|nu 8, nu^c|e 4, nu^c|nu 7). Quarks: three values 4 apart (the three colours steps of 2 each), e.g. d|d^c -1, 3, 7; d|u^c 0, 4, 8; u|u^c -3, 1, 5.")
w("- So a line through a Higgs-shaped root joins two things whose day-frames differ by the places' ladder difference plus a fixed amount of the names. The day moves the two copies' members apart by the same ladder it puts the copies on (the day is not what makes the two 'agree').")
w("- Own-pair lines (members at copies j and k of the Higgs pair) carry the name pairs d|u^c, u|u^c, u^c|d, u^c|u, e|nu^c, nu|nu^c, nu^c|e, nu^c|nu: a weak-a-half member at one place and a weak-nought member at the other. The complementary-pair lines carry the other eight name pairs (d|d^c, d^c|u, u|d^c, e|e^c, e^c|nu, ...). Both halves have the same frame-difference distribution (-11 to 7).")
w("")
w("**The turn of 24 on the two joined members** (computed for all 192 lines):")
w("")
w("- Eight steps carry the Higgs pair's places round in two rings of three: {1,2} -> {2,3} -> {1,3} -> {1,2} and {1,4} -> {2,4} -> {3,4} -> {1,4}, and move each member's copy by the same ring (copy 1 -> 2 -> 3 -> 1; copy 4 stays): so the pair of joined copies moves with the pair of places, in step.")
w("- The two members have the same cycle length under the turn on exactly half of the lines (96 equal, 96 different), the difference being the 8-cycle of a member of copy 4 against the 24-cycle of a member of copies 1 to 3 (the Higgs-shaped roots themselves have cycles of 24 (12) and 6 (12)).")
w("- Three steps change the names: the pair (d, d^c) goes to (d^c, u^c) 12 times or (nu, d) 6 times, and so on (full table in `after_3_steps_the_names_of_the_two_members`): they do not keep the pair's names.")
w("- The frame difference is changed by the eight-step turn on 160 of the 192 lines (by -2, 1, 3), kept on 32: the day and the turn of 24 do not commute on the pair's frame difference.")
w("")
w("Reading it as 'synchronizing' is our picture, tried here: the pair's own roots sit at the storey where both copies are present (5 of 6 pairs; not {3,4}); the day's step between the two joined members is the ladder step plus a name-fixed amount, never equal except on 8 of 192 lines. No clock count here gives 'equal': tried the storey clocks, the lcm of two clocks, the turn periods and the day's frames; not tried: the clock of the hub, the other direction of the day, the turn of 30 on the lines, the time a mark takes to cross.")
w("")
w("## 5. Predictions, failed ones, what was not tried")
w("")
w("1. Shapes under 40 and a fixed additive rule: right (8; sums to a whole number of all-five vectors).")
w("2. Symmetric once one side is complemented, not literally: right.")
w("3. Lines inside the second forty (guess 80 or fewer): 40, the same as storey 5: right, as the guess said 'or fewer', but the guess of about 80 was too high.")
w("4. Higgs frame differences not constant and under 10 values: **failed on the count**: 19 values (-11 to 7); not constant is right. Day moves them by the ladder plus a name-fixed amount.")
w("5. Slab 4's twelve join colour to slot 3 or 4: yes for the twelve themselves; their lines are mostly (96 of 168) inside one copy, not between forces' slots only. Slab 5's twenty join pairs inside the forces' five: **wrong**; they sit at place 0 and join members of one copy (160 of 280) and complementary pairs of places. The triplet roots join a Higgs-shaped root to slab 4 or 5: only 72 of 504 lines; most of their lines (288) join matter.")
w("6. Unpredicted: the Higgs pair {3,4} sits at slab 7 although both copies arrive at slab 8; a Higgs-shaped pair joins both its own two copies and the complementary two copies, half each.")
w("")
w("Not tried: other exchanges than address-swapping signed permutations (those are all 28800 found by run 1371); the second forty's lines by the other 72-fold choices; the clock of the hub; any mass or weight.")
open(os.path.join(root, "notes/storeys/lines-by-address.md"), "w").write("\n".join(L) + "\n")

# the hand-back json
out = {
 "run": 1379,
 "searched": "registry find (lines address; 1120 lines kinds; carrier joins copies Higgs; higgs clocks) and seen.py (second forty; synchronizes clocks; room forces five lines; meetings-as-vertices): CRY-212 (the lines by kind, run 1370's code, copied), CRY-221, CRY-227, CRY-226 found; no record sorts the lines by the two addresses, counts the lines inside the second forty, or tables the day's frame difference across lines through a Higgs-shaped root.",
 "namings_used": ["colour = slots 0,1,2 of the forces' five, weak = slots 3,4, slot 3 carries charge", "room places numbered by arrival (0 at slab 5, 1,2,3 the three copies, 4 the fourth copy)", "the sixteen's member names (tower/standard_model.py, from tower/sixteen.LONG)", "mirror = a copy turned over, ~", "second forty = colourless, charge nought, 40 roots (atlas 2.3 label)", "the day of thirty = pairing with beta (run 1374); the turn of 24 = mirrors of nodes 1,2,3,4,5,7,8 (run 1372)"],
 "predictions": ["under 40 shapes, addresses add to nought", "symmetric up to complementing one side, not literally", "second forty has 80 or fewer inner lines, equal to storey 5's", "Higgs frame differences not constant, under 10 values", "slab 4 joins colour to weak slots; slab 5 inside the forces' five; triplets join Higgs to slab 4/5"],
 "results": [
  {"question": "3: the 1120 lines by the two addresses", "answer_in_plain_words": "8 shapes up to renumbering the five slots and the five places: 300 (forces twice-covered, room once) + 300 (both twice-covered) + 150 + 150 + 100 + 100 + 10 (three forces' steps round a triangle) + 10 (three room's steps round a triangle). The addresses of the three roots add to nought on both fives; set sizes add to a multiple of 5.", "counts": {"shapes": [s["lines"] for s in SH], "total": 1120}, "status": "computed"},
  {"question": "3: same from the two sides?", "answer_in_plain_words": "Forces' side alone and room's side alone give the same 8-shape table literally. The joint table is exactly symmetric under swapping the two fives with every set complemented on one side (shape pairs 1-2, 3-4, 5-6, 7-8, counts equal); not symmetric without the complement. 28800 address-swapping root permutations exist (run 1371's count); 72 also match the atlas's class map; the named table (144 shapes) is symmetric under it too. Atlas 2.4 not broken.", "counts": {"exchanges": 28800, "class_matching": 72, "refined_named_shapes": 144}, "status": "computed"},
  {"question": "6: what the leftover sets join", "answer_in_plain_words": "See the md section 2 and the json 'leftover_sets_join' (every address pair with counts). Summary: slab 4's twelve and slab 5's twenty join members of one copy (96 of 168, 160 of 280); a triplet or Higgs-shaped root on a pair of places joins matter of the pair's own copies and of the complementary copies; copy-to-copy carriers join one member of copy j to the turned-over same member of copy k (96 of 168); the nu^c of copy k joins a Higgs-shaped root with e or nu of another copy.", "counts": {k: d["lines_through_a_pair_of_the_set"] for k, d in J.items()}, "status": "computed"},
  {"question": "9: the second forty's own lines", "answer_in_plain_words": "40 lines wholly inside, same as storey 5 (40); each root on 6 of them: 4 carrier triangles, 12 two neutral Higgs-shaped roots with a carrier, 12 neutral Higgs-shaped root with nu^c of one copy and nu of another, 6 carrier with nu and turned-over nu, 6 the same for nu^c.", "counts": R["second_forty_inner_lines_by_kind"], "status": "computed"},
  {"question": "Higgs-shaped pairs and the clocks", "answer_in_plain_words": "Copies arrive at slabs 6,7,8,8. The pair's own roots sit at the storey where both copies are present for 5 of 6 pairs; {3,4} sits at slab 7, a storey earlier. The day gives member frames = base(name,colour) + place (all four copies). Across the 192 matter+matter lines through a Higgs-shaped root the frame difference is (place j - place k) + a fixed amount of the names and colours; 19 values, zero on only 8 lines. The turn of 24 carries the joined copies round in step (ring of three, copy 4 fixed); the two members have equal turn periods on half the lines; three steps change both names; the frame difference is not kept by 8 steps on 160 of 192.", "counts": {"lines": 192, "difference_values": 19, "difference_zero": 8}, "status": "computed (reading as 'synchronizing' is our picture, tried)"}],
 "failed_predictions": ["Higgs frame differences under 10 values: 19", "slab 5's twenty join pairs inside the forces' five: no, they sit at place 0 and join members of one copy and complementary pairs of places", "second forty inner lines about 80: 40"],
 "not_tried": ["exchanges outside address-swapping signed permutations", "the hub's clock, the turn of 30 and other directions of the day on the lines through Higgs-shaped roots", "any weights or mass"],
 "new_shapes": ["The 1120 lines are only 8 shapes up to S5 x S5 and each side alone already tells them apart.", "The lines come in 4 pairs of shapes that the two-fives exchange swaps, with equal counts; the exchange always complements the sets on exactly one side.", "A Higgs-shaped pair on {j,k} joins both its own two copies and the complementary two copies, 96 + 96 lines.", "The Higgs-shaped pair {3,4} sits one storey (7) below where both copies are present (8).", "Day frame of a member of copy p = base(name, colour) + p exactly: the copies are an even ladder under the day.", "The second forty has 40 inner lines, like storey 5; its neutral Higgs-shaped roots join nu^c of one copy to nu of another.", "A copy-to-copy carrier joins the same member of copy j to the turned-over member of copy k."],
 "plain_summary": ["1. The 1120 lines sort into just 8 shapes by the two addresses: 300, 300, 150, 150, 100, 100, 10, 10.", "2. On both fives the three roots of a line add to nought; their set-sizes add up to a whole number of all-five vectors.", "3. The forces' side alone and the room's side alone give the same table; the joint table is exactly symmetric under the two fives' exchange with sets complemented on one side.", "4. That holds also with the colour/weak and place-0/copies names (144 shapes): the atlas mirror 2.4 is not broken by the lines.", "5. Slab 4's twelve and slab 5's twenty mostly join members of one copy; triplet and Higgs-shaped roots join matter of their own pair of copies and of the complementary pair.", "6. Copy-to-copy carriers join the same member of two copies (one turned over); nu^c of copy k and a Higgs-shaped root join e or nu of another copy.", "7. The second forty holds 40 lines of its own (storey 5 also 40): triangles of carriers, and neutral Higgs-shaped root with nu^c of one copy and nu of another.", "8. Higgs pairs sit at the storey where both copies are present for 5 of 6 pairs; {3,4} sits one storey lower.", "9. The day puts the copies on an even ladder (frame = base + place); across lines through a Higgs-shaped root the frame difference is ladder step plus a name-fixed amount, zero on only 8 of 192.", "10. Failed: the number of difference values (19, not under 10), slab 5's joins, the guess of 80 inner lines (40)."]
}
json.dump(out, open(os.path.join(root, "notes/storeys/lines-by-address.json"), "w"), indent=1, ensure_ascii=False)
