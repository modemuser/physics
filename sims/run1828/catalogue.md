# Run 1828: the catalogue of the 256 positions of the tick

Exploration; a lead, not a result. Exact (integer and rational arithmetic), computed in `run.py`, structure in `analyse.py`, this page and the csv/html in `make_outputs.py`. Not Lean. All columns are recomputed here and agree with runs 1816, 1817, 1819, 1825, 1826 on the special positions (asserted in `run.py`).

## 0. Verdict (four sentences)

1. The 256 comes from the diagram: the nine reflections of affine E8 sit on a tree with eight joins, reflections of nodes not joined commute, so a turn of all nine depends only on, for each join, which of its two nodes is applied first; 2^8 = 256 positions, all conjugate (one tick seen from 256 places).
2. For everything listed in the old labels and for the kinds in the tick's own frame there are only 64 genuinely different positions, each occurring 4 times: six bits C D E F G H decide them and the two joins A (3-4) and B (1-3) of the colour arm decide none of them; A and B show only in the coordinates of the day's vector and of the shift, in the length of the Weyl element g (35 values) and in the sign conventions of the charges, so they are a relabelling inside the colour arm.
3. The same in all 256: the day vector has <b,b> = 30 and the day is a translation, link 1 is fixed and links 2, 3, 4 shift together by a root plus n_1, the four copies read four consecutive numbers, the seats 4..7 read alike, the clock of 2 is always a Higgs-shaped pair, the clocks of 2, 3, 5 are never the old frame's weak, colour and long arm, and s_7, s_8 keep the force labels of exactly 126 of the 240 roots, so alpha_7 and alpha_8 are never neutral in the tick's frame (and never lies in the turning five).
4. Special: the project's order (all outward, 11111111) is the one position where g is an involution together with 11111110 (the only two), the 8 positions with C = D, E = F = G = H = 1 hold every statement of run 1816 together (the project's among them), and the inverse tick (all inward) is the complement of the bits; the tower's storey order and its reverse, the two bipartite orders and batch 7's orders are ordinary members of their classes.

## 1. The convention

Affine E8 diagram in the project's node numbers, eight joins (hub = node 4, node 9 = the stack's node, the closing node):

```
            2
            |
  1 - 3 - 4 - 5 - 6 - 7 - 8 - 9
```

Joins in run 1816's order, letters A..H, written (hub-side node, far node): **A = (4,3), B = (3,1), C = (4,2), D = (4,5), E = (5,6), F = (6,7), G = (7,8), H = (8,9).** Bit 1 = the hub-side node's reflection is applied first ('outward'); bit 0 = the far node's reflection first ('inward'). The position is the string of bits A..H. An order of the nine reflections is the sequence in which they are APPLIED (first listed first); the tick is the product with the first applied acting first. Any two orders with the same bits give the same 12 x 12 matrix (run 1816: checked over all 9! = 362880 orders).

Dictionary to the other runs:

- **Run 1822** uses this convention (its 'storey order' = 00011111).
- **Run 1816, 1826 (names), 1827 (b1816)**: same. **Run 1817, 1819, 1820, 1824, 1825, 1826 (bits), Lean DayOutFromHub's join list** use edges (1,3), (3,4), (4,2), (4,5), (5,6), (6,7), (7,8), (8,9) with bit 1 = the FIRST node of the pair applied first. So A and B are reversed (their pairs are written the other way round) and C..H agree: **bits1817 = (1-B, 1-A, C, D, E, F, G, H)**. Example: the project's order 11111111 here is 00111111 in run 1817 (index 63); batch 7 'reverse' 11100000 here is 00100000 there (index 32); batch 7 'bipartite' 10110100 here is 10110100 there (index 180).
- The csv has both strings (`bits`, `bits17`) and a representative order of the nine nodes (`order`, first applied first).

## 2. The special positions

| position | bits (this run, A..H) | bits1817 | order applied (nodes) | day readings tau_1..4 | cuts at ticks 1,2,3 | half day | electron copy 1 (f, return) | g length |
|---|---|---|---|---|---|---|---|---|
| all outward (project's order, Lean DayOutFromHub: 4,2,3,5,1,6,7,8,9) | 11111111 | 00111111 | 423156789 | 1 0 -1 -2 | 3,2,1 | 1-3 | -6, 5 | 66 (involution) |
| all inward (inverse of the project's order) | 00000000 | 11000000 | 123987654 | -1 0 1 2 | -,-,- | 1-3 | 6, 5 | 40 |
| storey order (nodes 1..9 in turn) | 00011111 | 11011111 | 123456789 | 5/2 3/2 1/2 -1/2 | 3,2,1 | none (not seats to seats) | -3, 10 | 70 |
| reverse storey order (9..1; batch 7 'reverse') | 11100000 | 00100000 | 987654231 | -5/2 -3/2 -1/2 1/2 | -,-,- | none (not seats to seats) | 3, 10 | 36 |
| bipartite, batch 7 (9,1,4,6,8,2,3,5,7) | 10110100 | 10110100 | 142365987 | 2 -1 0 1 | 1,-,- | 2-4 | -3, 10 | 47 |
| bipartite, even class first (1,4,6,8 then 2,3,5,7,9) | 10110101 | 10110101 | 142365879 | 2 -1 1 0 | 3,1,- | 2-3 | -3, 10 | 55 |
| bipartite, odd class first (2,3,5,7,9 then 1,4,6,8) | 01001010 | 01001010 | 231547698 | -2 1 -1 0 | 2,-,- | 2-3 | 3, 10 | 51 |

Also: batch 7's two orders are the reverse (11100000) and the bipartite one (10110100) above; 'even class first' (10110101) and 'odd class first' (01001010) are the two orders that apply one colour class of the tree {1,4,6,8} / {2,3,5,7,9} entirely before the other. The inverse of a position is the complement of its bits (the reverse word of the order).

## 3. The columns (all in `catalogue.csv`)

Marked **exact** (computed in exact integer/rational arithmetic) or **convention** (the value depends on a sign or naming convention, the counts do not). OLD = the labels of CRY-213 (tower/charges, `lib_hinge`); NEW = the tick's own frame, run 1826's labels (colour weights from the cycled three, T3' from the exchanged two, Y' = f/6).

| columns | what | status |
|---|---|---|
| `bits, bits17, bitA..bitH, order` | the position; the representative order | exact |
| `b_E8_simple_root_coords, bb` | the day's vector b of c'^30 (translation by -b) in simple-root coordinates of E8; <b,b> = 30 | exact; sign of b is run 1816's (the project's readings (1,0,-1,-2)) |
| `readE, readTau, readTau_lowest, readTau_kind` | the day's readings <b,E_a> on the seven seats and <b,tau_j> on the four copies' vectors; the four tau readings are four consecutive numbers; whole or half-odd | exact; sign convention of b |
| `Xshift_z, Xshift_form, Xshift_a, Xshift_oldkind` | the shift X' of links 2,3,4 = root z + n_1; the root z; whether z = tau_a - tau_4; OLD kind of z | exact; OLD labels |
| `cuts123, cuts_hits_in_30` | the member of {1..4} replaced in the cut of the 35 hit at ticks 1,2,3 ('-' none); number of ticks of the 30 that hit (never beyond tick 3) | exact |
| `halfday, halfday_pair` | whether c'^15 sends E_1..E_4 to signed seats; the pair exchanged (sign -1, mod delta-shifts) | exact |
| `e1_f, e1_return, nu1_f, nu1_return, u1_f_return_3colours, u1_return_set` | OLD left electron, neutrino, up quark (three colours) of copy 1: the day's frame gain f and the return time of the root | exact; OLD labels; sign of f is b's |
| `clock2_root, clock2_roots_oldkind, clock3_roots_oldkind, clock5_oldkinds, clock5_n_oldkinds` | the 2-clock's root (+gamma) and the OLD kinds of its two roots; OLD kinds of the 3-clock's six roots; count of OLD kinds among the 20 roots of the 5-clock's A4 (the roots lying in its moving space) | exact; OLD labels |
| `clock3_is_colour_A2, clock2_is_weak_A1, clock5_is_long_arm` | whether the clocks' root systems are the OLD frame's colour A2, weak A1, long-arm A4 | exact |
| `g_length, g_involution, g_dominant_is_hub_coweight` | the Weyl element g carrying b to the hub's coweight (shortest of its coset); length = positive roots sent negative; g g = 1 | exact |
| `a7_*, a8_*, theta_*` | NEW charges (colour dimension, T3', Y', Q') of alpha_7, alpha_8 and the highest root; NEW kind; absolute charges (colour dimension, abs T3', abs Y'); neutral = colourless, T3' = Y' = 0 | exact; the signed charges are conventions (sign of T3', of b); kinds and absolute charges are not |
| `s7_roots_keeping_labels, s8_roots_keeping_labels, *_keeps_all, a7_in_turning_A4, a8_in_turning_A4` | NEW: number of roots whose force labels (colour weights, T3', Y') are kept by s_7, s_8; whether all 240; whether alpha_7, alpha_8 lie in the turning A4 | exact |
| `newkind_oldE1..4, newcharges_oldE1..4, newabs_oldE1..4` | NEW kind and charges of the OLD left electron of copies 1, 2, 3, 4 | exact; OLD name, NEW labels; signed charges conventions |

## 4. Which bits decide which property

Exhaustive test over all 255 subsets of the eight bits; for every column the set of deciding bits is unique (the minimal set equals the set of bits whose flip changes the value somewhere). Number of distinct values in brackets.

| bits that decide | property (OLD/NEW) | values |
|---|---|---|
| (none) | <b,b> = 30; clock of 2 is a Higgs-shaped pair; clocks are never the OLD colour/weak/long arm; s_7, s_8 keep 126 labels; alpha_7, alpha_8 neutral never; not in the turning A4; highest root's absolute charges (3, 1/2, 1/6) | 1 |
| H | NEW kind of the highest root theta (Q or Qbar) | 2 |
| C D | whole or half-odd readings on tau; whether half a day is a signed exchange of seats (C = D: yes, 128; else no) | 2 |
| D E | OLD kinds among the 5-clock's 20 roots (3 or 4 kinds) | 2 |
| F G | NEW kind of alpha_7 (L, Lbar, Q, Qbar) | 4 |
| G H | NEW kind of alpha_8 (Q, d^c, Qbar, dbar) | 4 |
| F G H | cuts at ticks 1,2,3 (the seats replaced, in the order 3, 2, 1, are those whose bit H, G, F is 1; they fill ticks 1, 2, ... one after the other, then none); the form of X' (tau_3 - tau_4 if H, else tau_2 - tau_4 if G, else tau_1 - tau_4 if F, else a non-carrier root); number of ticks that hit; absolute charges of alpha_7, alpha_8 | 8 / 4 |
| C D E | the lowest of the four tau readings (6 values): the window of four consecutive numbers | 6 |
| C D E F | OLD electron copy 1: f (5 values: -6,-3,0,3,6) and return time (10 iff C xor D xor E xor F = 1, else 5); neutrino the same; up quark (f, return) of the three colours (9 values); NEW kind of the OLD electron of copy 1 | 5 / 2 / 9 |
| E F G H | OLD kinds of the 3-clock's six roots (6 sets) | 6 |
| C D E F G | NEW kind of the OLD electron of copy 2 (12 values) | 12 |
| C D E F G H | the readings on the seven seats and tau_1..4 (48 vectors = 6 windows x 8 permutations: window by C D E, permutation by F G H); the pair exchanged at half a day (C = D: by (E xor F, G xor H): (0,0) 1-3, (0,1) 1-4, (1,0) 2-4, (1,1) 2-3); OLD kind of z; the 2-clock's root (8); NEW kinds of the OLD electrons of copies 3, 4; absolute charges of these | 48 / 5 / 8 / 12 |
| A B C D E F G | g is an involution (only 11111111 and 11111110) | 2 |
| A B C D E F G H | the day's vector b (256 distinct); the root z of X' (11 values); the length of g (35 values, 36..70); the signed charges (conventions) | 256 / 11 / 35 |

The switches, in the diagram:

- **A (3-4) and B (1-3)**, the colour arm: decide none of the listed properties in either frame. They move the day's vector and the shift's root between conjugates (coordinates), the length of g, and the signs of the charges. Four positions that differ only in A, B have the same row in every column except these.
- **C (4-2) and D (4-5)**, two of the three joins at the hub, **with E (5-6)**: the window of the day's readings (C D E) and, through C = D or not, whole or half-odd readings and whether half a day exchanges two seats. C xor D xor E xor F is the electron's return time (10 or 5).
- **F (6-7), G (7-8), H (8-9)**, the long arm to the stack: the cuts of the 35 (one bit each: H brings in a cut on seat 3, G on seat 2, F on seat 1, in that order, one tick after another), the form of X', and the NEW kinds of alpha_7 (F, G), alpha_8 (G, H) and the highest root (H); also the permutation of the four tau readings.
- The hub's three joins A, C, D do not act alike: C and D act together with the long arm; A (with B) is a pure relabelling in the colour arm.

## 5. Classes and the number of genuinely different positions

| set of columns | columns | distinct rows | class sizes (size x number) | bits that decide the whole row |
|---|---|---|---|---|
| L1 convention-free (readings, X' kind, cuts, half day, copy-1 e/nu/u f and return, clocks' kinds, tick-frame kinds and absolute charges) | 34 | 64 | 4 x 64 | CDEFGH |
| L2 = L1 + the Weyl element g | 36 | 256 | 1 x 256 | ABCDEFGH |
| L3 = L2 + signed charges (conventions of T3' and Y') | 43 | 256 | 1 x 256 | ABCDEFGH |
| L4 = all columns incl. coordinates of b and X' | 62 | 256 | 1 x 256 | ABCDEFGH |

So with the Weyl element g, the signs of the charges or the coordinates of b, all 256 positions are different; for everything that does not use those, 64 positions are different (decided by C D E F G H), each occurring 4 times (A, B free). Per bundle of columns:

| bundle | decided by | distinct | class sizes |
|---|---|---|---|
| the day: readings on the seven seats and tau_1..4 | CDEFGH | 48 | 4 x 32, 8 x 16 |
| the shift of links 2,3,4 | CDEFGH | 7 | 4 x 2, 8 x 1, 16 x 1, 32 x 1, 64 x 1, 128 x 1 |
| the cuts at ticks 1,2,3 | FGH | 8 | 32 x 8 |
| half a day | CDEFGH | 5 | 32 x 4, 128 x 1 |
| electron, up quark, neutrino of copy 1 | CDEF | 12 | 16 x 8, 32 x 4 |
| the three clocks' roots (old-label kinds) | DEFGH | 12 | 16 x 8, 32 x 4 |
| clocks equal the arms (colour A2, weak A1, long arm) | (none) | 1 | 256 x 1 |
| the Weyl element g | ABCDEFGH | 37 | 1 x 5, 2 x 7, 3 x 2, 5 x 2, 7 x 2, 8 x 6, 9 x 2, 10 x 1, 11 x 1, 12 x 1, 13 x 4, 14 x 4 |
| alpha_7, alpha_8, highest root in the tick's frame (kinds and absolute charges) | FGH | 8 | 32 x 8 |
| alpha_7, alpha_8, highest root in the tick's frame (signed charges) | ABCDEFGH | 16 | 12 x 2, 13 x 2, 14 x 1, 16 x 6, 18 x 1, 19 x 2, 20 x 2 |
| alpha_7 kind | FG | 4 | 64 x 4 |
| alpha_8 kind | GH | 4 | 64 x 4 |
| highest root kind | H | 2 | 128 x 2 |
| s_7, s_8 and the force labels | (none) | 1 | 256 x 1 |
| old electrons of copies 1..4 in the tick's frame (kinds and absolute charges) | CDEFGH | 32 | 4 x 16, 12 x 16 |
| the 2-clock's root | CDEFGH | 8 | 32 x 8 |

Why the sizes are what they are: the diagram of affine E8 has no automorphism (arms of 2, 1 and 5 nodes at the hub), so there is no swap of the arms to explain equal sizes; they follow from the way each column depends on few bits: a column that depends on k bits is constant on cosets of the other 8 - k bits (size 2^(8-k) times a count), and where the dependence is a one-to-one table (cuts on F G H: 8 forms x 32) or a parity (the electron's return time, C xor D xor E xor F: 128 and 128; whole or half-odd readings, C xor D: 128 each) the sizes are equal. The one symmetry of the 256 that is there is the inversion below.

## 6. Inversion c -> c^-1 (all bits flip, the order is reversed)

Counts over the 256 pairs (position, its complement):

| column | equal | negated | note |
|---|---|---|---|
| b_E8_simple_root_coords | 0 | 256 | b -> -b |
| readE | 0 | 256 | readings -> minus readings |
| readTau | 0 | 256 | readings -> minus readings |
| readTau_kind | 256 | 0 | whole/half-odd kept |
| halfday | 256 | 0 | kept |
| halfday_pair | 256 | 0 | the pair is kept |
| e1_f | 96 | 256 | f -> -f |
| e1_return | 256 | 0 | return time kept |
| nu1_f | 96 | 256 | f -> -f |
| nu1_return | 256 | 0 | kept |
| cuts123 | 0 | 0 | the cut sequence of the inverse is a different one (no equal pair): the complement of F G H is a different set of seats |
| Xshift_oldkind | 192 | 0 | equal in 192 |
| clock2_roots_oldkind | 256 | 0 | kept |
| clock3_roots_oldkind | 256 | 0 | kept (the clocks' kinds are the same set) |
| clock5_oldkinds | 256 | 0 | kept |
| g_length | 12 | 0 | equal in only 12 |
| g_involution | 252 | 0 | kept in 252 (the two involutions 11111111, 11111110 go to 00000000, 00000001) |
| a7_charges | 0 | 0 | T3', Y', Q' negated in 136 (kinds go to their bars in part) |
| a7_kind | 0 | 0 | changes (L <-> Lbar etc. mixed with F, G) |
| newkind_oldE1 | 96 | 0 | equal in 96 |

So inversion keeps whole/half-odd, the half-day exchange and its pair, the return times of the roots, the clocks' kinds and the 126 kept labels; it negates the day (b, all readings, f); it moves the cuts (F G H -> complement). It takes the project's position (cuts 3,2,1) to the one with no cut at all, and in general the seats cut to the seats not cut.

## 7. Where the properties hold

| property | positions | where (A..H, * free) |
|---|---|---|
| X' = tau_3 - tau_4 + n_1 (S1) | 128 | *******1 |
| cuts 3,2,1 at ticks 1,2,3 (S2) | 32 | *****111 |
| half day = signed exchange of seats 1 and 3 (S3, E_2 and E_4 fixed) | 32 | **000000; **000011; **001100; **001111; **110000; **110011; **111100; **111111 |
| readings on seats exactly (1,0,-1,-2,-2,-2,-2) (S4) | 8 | 11111111, 11001111, 10111111, 10001111, 01111111, 01001111, 00111111, 00001111 |
| electron of copy 1 returns after 10 | 128 | **0001**; **0010**; **0100**; **0111**; **1000**; **1011**; **1101**; **1110** |
| electron of copy 1 returns after 5 | 128 | **0000**; **0011**; **0101**; **0110**; **1001**; **1010**; **1100**; **1111** |
| clock of 3 = the colour A2 (old frame) | 0 | none |
| clock of 2 = the weak A1 (old frame) | 0 | none |
| clock of 5 = the long arm (old frame) | 0 | none |
| g an involution | 2 | 1111111* |
| alpha_7 and alpha_8 both neutral (tick's frame) | 0 | none |
| alpha_7 neutral (tick's frame) | 0 | none |
| alpha_8 neutral (tick's frame) | 0 | none |
| s_7 keeps all force labels | 0 | none |
| s_8 keeps all force labels | 0 | none |
| alpha_7 or alpha_8 in the turning A4 | 0 | none |
| alpha_7 of kind Q (3,2,Y'=1/6) and alpha_8 of kind Q | 32 | *****111 |

**Where everything found on 2 Dec (run 1816's S1 to S7) holds together: 8 positions:** 00001111, 00111111, 01001111, 01111111, 10001111, 10111111, 11001111, 11111111. These are C = D (both 0 or both 1), E = F = G = H = 1, A and B free. On them (this run's new columns): the electron of copy 1 returns after 5 (f = -6 or 0), alpha_7 and alpha_8 are of kind Q in the tick's frame, the clocks are not the OLD arms, and g is an involution only for the project's own position (length 66, the other seven have length 63 to 69 and none is an involution).

**alpha_7 and alpha_8 both neutral in the tick's frame: 0 positions** (neither one alone, in none of the 256; s_7 and s_8 each keep the labels of exactly 126 roots in all 256, so F = s_7 s_8 never keeps all labels). alpha_7 is one of L, Lbar, Q, Qbar and alpha_8 one of Q, d^c, Qbar, dbar, 32 positions each pair (decided by F G H).

## 8. The 256 rows (compact)

Columns: bits A..H | order of the nine nodes applied (first first) | readings on tau_1..4 | readings on seats E_1..E_3 | X' | cuts at ticks 1,2,3 | half-day pair | electron copy 1 f, return p | return times of the up quark's three colours | g length (* = involution) | NEW kinds of alpha_7, alpha_8 | NEW kinds of the OLD electrons of copies 1..4. Readings carry run 1816's sign.

| bits | order | tau 1..4 | E_1..E_3 | X' | cuts | half | e1 f/p | u1 p | g | a7,a8 | old e of copies 1..4 in the tick's frame |
|---|---|---|---|---|---|---|---|---|---|---|---|
| 11111111 | 423156789 | 1 0 -1 -2 | 1 0 -1 | t3-t4 | 3,2,1 | 1-3 | f-6 p5 | 10+30 | 66* | Q,Q | ebar,X,u^c,L |
| 11111110 | 423156798 | 1 0 -2 -1 | 1 0 -2 | t2-t4 | 2,1,- | 1-4 | f-6 p5 | 10+30 | 58* | Q,d^c | ebar,X,L,u^c |
| 11111101 | 423156879 | 1 -2 0 -1 | 1 -2 0 | t3-t4 | 3,1,- | 1-4 | f-6 p5 | 10+30 | 59 | Lbar,dbar | ebar,L,X,u^c |
| 11111100 | 423156987 | 1 -2 -1 0 | 1 -2 -1 | t1-t4 | 1,-,- | 1-3 | f-6 p5 | 10+30 | 51 | Lbar,Qbar | ebar,L,u^c,X |
| 11111011 | 423157689 | -2 1 0 -1 | -2 1 0 | t3-t4 | 3,2,- | 2-4 | f-3 p10 | 5+15 | 60 | L,Q | L,ebar,X,u^c |
| 11111010 | 423157698 | -2 1 -1 0 | -2 1 -1 | t2-t4 | 2,-,- | 2-3 | f-3 p10 | 5+15 | 52 | L,d^c | L,ebar,u^c,X |
| 11111001 | 423158769 | -2 -1 1 0 | -2 -1 1 | t3-t4 | 3,-,- | 2-3 | f-3 p10 | 5+15 | 53 | Qbar,dbar | L,u^c,ebar,X |
| 11111000 | 423159876 | -2 -1 0 1 | -2 -1 0 | other root | -,-,- | 2-4 | f-3 p10 | 5+15 | 45 | Qbar,Qbar | L,u^c,X,ebar |
| 11110111 | 423165789 | 2 1 0 -1 | 2 1 0 | t3-t4 | 3,2,1 | 2-4 | f-3 p10 | 5+15 | 61 | Q,Q | L,dbar,Qbar,nu^c/singlet |
| 11110110 | 423165798 | 2 1 -1 0 | 2 1 -1 | t2-t4 | 2,1,- | 2-3 | f-3 p10 | 5+15 | 53 | Q,d^c | L,dbar,nu^c/singlet,Qbar |
| 11110101 | 423165879 | 2 -1 1 0 | 2 -1 1 | t3-t4 | 3,1,- | 2-3 | f-3 p10 | 5+15 | 54 | Lbar,dbar | L,nu^c/singlet,dbar,Qbar |
| 11110100 | 423165987 | 2 -1 0 1 | 2 -1 0 | t1-t4 | 1,-,- | 2-4 | f-3 p10 | 5+15 | 46 | Lbar,Qbar | L,nu^c/singlet,Qbar,dbar |
| 11110011 | 423176589 | -1 2 1 0 | -1 2 1 | t3-t4 | 3,2,- | 1-3 | f0 p5 | 6+10+30 | 55 | L,Q | nu^c/singlet,L,dbar,Qbar |
| 11110010 | 423176598 | -1 2 0 1 | -1 2 0 | t2-t4 | 2,-,- | 1-4 | f0 p5 | 6+10+30 | 47 | L,d^c | nu^c/singlet,L,Qbar,dbar |
| 11110001 | 423187659 | -1 0 2 1 | -1 0 2 | t3-t4 | 3,-,- | 1-4 | f0 p5 | 6+10+30 | 48 | Qbar,dbar | nu^c/singlet,Qbar,L,dbar |
| 11110000 | 423198765 | -1 0 1 2 | -1 0 1 | other root | -,-,- | 1-3 | f0 p5 | 6+10+30 | 40 | Qbar,Qbar | nu^c/singlet,Qbar,dbar,L |
| 11101111 | 542316789 | -1/2 -3/2 -5/2 -7/2 | -1/2 -3/2 -5/2 | t3-t4 | 3,2,1 | - | f-3 p10 | 5+15 | 62 | Q,Q | L,dbar,Qbar,nu^c/singlet |
| 11101110 | 542316798 | -1/2 -3/2 -7/2 -5/2 | -1/2 -3/2 -7/2 | t2-t4 | 2,1,- | - | f-3 p10 | 5+15 | 54 | Q,d^c | L,dbar,nu^c/singlet,Qbar |
| 11101101 | 542316879 | -1/2 -7/2 -3/2 -5/2 | -1/2 -7/2 -3/2 | t3-t4 | 3,1,- | - | f-3 p10 | 5+15 | 55 | Lbar,dbar | L,nu^c/singlet,dbar,Qbar |
| 11101100 | 542316987 | -1/2 -7/2 -5/2 -3/2 | -1/2 -7/2 -5/2 | t1-t4 | 1,-,- | - | f-3 p10 | 5+15 | 47 | Lbar,Qbar | L,nu^c/singlet,Qbar,dbar |
| 11101011 | 542317689 | -7/2 -1/2 -3/2 -5/2 | -7/2 -1/2 -3/2 | t3-t4 | 3,2,- | - | f0 p5 | 6+10+30 | 56 | L,Q | nu^c/singlet,L,dbar,Qbar |
| 11101010 | 542317698 | -7/2 -1/2 -5/2 -3/2 | -7/2 -1/2 -5/2 | t2-t4 | 2,-,- | - | f0 p5 | 6+10+30 | 48 | L,d^c | nu^c/singlet,L,Qbar,dbar |
| 11101001 | 542318769 | -7/2 -5/2 -1/2 -3/2 | -7/2 -5/2 -1/2 | t3-t4 | 3,-,- | - | f0 p5 | 6+10+30 | 49 | Qbar,dbar | nu^c/singlet,Qbar,L,dbar |
| 11101000 | 542319876 | -7/2 -5/2 -3/2 -1/2 | -7/2 -5/2 -3/2 | other root | -,-,- | - | f0 p5 | 6+10+30 | 41 | Qbar,Qbar | nu^c/singlet,Qbar,dbar,L |
| 11100111 | 654231789 | 1/2 -1/2 -3/2 -5/2 | 1/2 -1/2 -3/2 | t3-t4 | 3,2,1 | - | f0 p5 | 10+30 | 57 | Q,Q | nu^c/singlet,Q,d^c,Lbar |
| 11100110 | 654231798 | 1/2 -1/2 -5/2 -3/2 | 1/2 -1/2 -5/2 | t2-t4 | 2,1,- | - | f0 p5 | 10+30 | 49 | Q,d^c | nu^c/singlet,Q,Lbar,d^c |
| 11100101 | 654231879 | 1/2 -5/2 -1/2 -3/2 | 1/2 -5/2 -1/2 | t3-t4 | 3,1,- | - | f0 p5 | 10+30 | 50 | Lbar,dbar | nu^c/singlet,Lbar,Q,d^c |
| 11100100 | 654231987 | 1/2 -5/2 -3/2 -1/2 | 1/2 -5/2 -3/2 | t1-t4 | 1,-,- | - | f0 p5 | 10+30 | 42 | Lbar,Qbar | nu^c/singlet,Lbar,d^c,Q |
| 11100011 | 765423189 | -5/2 1/2 -1/2 -3/2 | -5/2 1/2 -1/2 | t3-t4 | 3,2,- | - | f3 p10 | 5+15 | 51 | L,Q | Lbar,nu^c/singlet,Q,d^c |
| 11100010 | 765423198 | -5/2 1/2 -3/2 -1/2 | -5/2 1/2 -3/2 | t2-t4 | 2,-,- | - | f3 p10 | 5+15 | 43 | L,d^c | Lbar,nu^c/singlet,d^c,Q |
| 11100001 | 876542319 | -5/2 -3/2 1/2 -1/2 | -5/2 -3/2 1/2 | t3-t4 | 3,-,- | - | f3 p10 | 5+15 | 44 | Qbar,dbar | Lbar,d^c,nu^c/singlet,Q |
| 11100000 | 987654231 | -5/2 -3/2 -1/2 1/2 | -5/2 -3/2 -1/2 | other root | -,-,- | - | f3 p10 | 5+15 | 36 | Qbar,Qbar | Lbar,d^c,Q,nu^c/singlet |
| 11011111 | 243156789 | 5/2 3/2 1/2 -1/2 | 5/2 3/2 1/2 | t3-t4 | 3,2,1 | - | f-3 p10 | 5+15 | 67 | Q,Q | L,dbar,Qbar,nu^c/singlet |
| 11011110 | 243156798 | 5/2 3/2 -1/2 1/2 | 5/2 3/2 -1/2 | t2-t4 | 2,1,- | - | f-3 p10 | 5+15 | 59 | Q,d^c | L,dbar,nu^c/singlet,Qbar |
| 11011101 | 243156879 | 5/2 -1/2 3/2 1/2 | 5/2 -1/2 3/2 | t3-t4 | 3,1,- | - | f-3 p10 | 5+15 | 60 | Lbar,dbar | L,nu^c/singlet,dbar,Qbar |
| 11011100 | 243156987 | 5/2 -1/2 1/2 3/2 | 5/2 -1/2 1/2 | t1-t4 | 1,-,- | - | f-3 p10 | 5+15 | 52 | Lbar,Qbar | L,nu^c/singlet,Qbar,dbar |
| 11011011 | 243157689 | -1/2 5/2 3/2 1/2 | -1/2 5/2 3/2 | t3-t4 | 3,2,- | - | f0 p5 | 10+30 | 61 | L,Q | nu^c/singlet,L,dbar,Qbar |
| 11011010 | 243157698 | -1/2 5/2 1/2 3/2 | -1/2 5/2 1/2 | t2-t4 | 2,-,- | - | f0 p5 | 10+30 | 53 | L,d^c | nu^c/singlet,L,Qbar,dbar |
| 11011001 | 243158769 | -1/2 1/2 5/2 3/2 | -1/2 1/2 5/2 | t3-t4 | 3,-,- | - | f0 p5 | 10+30 | 54 | Qbar,dbar | nu^c/singlet,Qbar,L,dbar |
| 11011000 | 243159876 | -1/2 1/2 3/2 5/2 | -1/2 1/2 3/2 | other root | -,-,- | - | f0 p5 | 10+30 | 46 | Qbar,Qbar | nu^c/singlet,Qbar,dbar,L |
| 11010111 | 243165789 | 7/2 5/2 3/2 1/2 | 7/2 5/2 3/2 | t3-t4 | 3,2,1 | - | f0 p5 | 6+10+30 | 62 | Q,Q | nu^c/singlet,Q,d^c,Lbar |
| 11010110 | 243165798 | 7/2 5/2 1/2 3/2 | 7/2 5/2 1/2 | t2-t4 | 2,1,- | - | f0 p5 | 6+10+30 | 54 | Q,d^c | nu^c/singlet,Q,Lbar,d^c |
| 11010101 | 243165879 | 7/2 1/2 5/2 3/2 | 7/2 1/2 5/2 | t3-t4 | 3,1,- | - | f0 p5 | 6+10+30 | 55 | Lbar,dbar | nu^c/singlet,Lbar,Q,d^c |
| 11010100 | 243165987 | 7/2 1/2 3/2 5/2 | 7/2 1/2 3/2 | t1-t4 | 1,-,- | - | f0 p5 | 6+10+30 | 47 | Lbar,Qbar | nu^c/singlet,Lbar,d^c,Q |
| 11010011 | 243176589 | 1/2 7/2 5/2 3/2 | 1/2 7/2 5/2 | t3-t4 | 3,2,- | - | f3 p10 | 5+15 | 56 | L,Q | Lbar,nu^c/singlet,Q,d^c |
| 11010010 | 243176598 | 1/2 7/2 3/2 5/2 | 1/2 7/2 3/2 | t2-t4 | 2,-,- | - | f3 p10 | 5+15 | 48 | L,d^c | Lbar,nu^c/singlet,d^c,Q |
| 11010001 | 243187659 | 1/2 3/2 7/2 5/2 | 1/2 3/2 7/2 | t3-t4 | 3,-,- | - | f3 p10 | 5+15 | 49 | Qbar,dbar | Lbar,d^c,nu^c/singlet,Q |
| 11010000 | 243198765 | 1/2 3/2 5/2 7/2 | 1/2 3/2 5/2 | other root | -,-,- | - | f3 p10 | 5+15 | 41 | Qbar,Qbar | Lbar,d^c,Q,nu^c/singlet |
| 11001111 | 254316789 | 1 0 -1 -2 | 1 0 -1 | t3-t4 | 3,2,1 | 1-3 | f0 p5 | 6+10+30 | 63 | Q,Q | nu^c/singlet,Q,d^c,Lbar |
| 11001110 | 254316798 | 1 0 -2 -1 | 1 0 -2 | t2-t4 | 2,1,- | 1-4 | f0 p5 | 6+10+30 | 55 | Q,d^c | nu^c/singlet,Q,Lbar,d^c |
| 11001101 | 254316879 | 1 -2 0 -1 | 1 -2 0 | t3-t4 | 3,1,- | 1-4 | f0 p5 | 6+10+30 | 56 | Lbar,dbar | nu^c/singlet,Lbar,Q,d^c |
| 11001100 | 254316987 | 1 -2 -1 0 | 1 -2 -1 | t1-t4 | 1,-,- | 1-3 | f0 p5 | 6+10+30 | 48 | Lbar,Qbar | nu^c/singlet,Lbar,d^c,Q |
| 11001011 | 254317689 | -2 1 0 -1 | -2 1 0 | t3-t4 | 3,2,- | 2-4 | f3 p10 | 5+15 | 57 | L,Q | Lbar,nu^c/singlet,Q,d^c |
| 11001010 | 254317698 | -2 1 -1 0 | -2 1 -1 | t2-t4 | 2,-,- | 2-3 | f3 p10 | 5+15 | 49 | L,d^c | Lbar,nu^c/singlet,d^c,Q |
| 11001001 | 254318769 | -2 -1 1 0 | -2 -1 1 | t3-t4 | 3,-,- | 2-3 | f3 p10 | 5+15 | 50 | Qbar,dbar | Lbar,d^c,nu^c/singlet,Q |
| 11001000 | 254319876 | -2 -1 0 1 | -2 -1 0 | other root | -,-,- | 2-4 | f3 p10 | 5+15 | 42 | Qbar,Qbar | Lbar,d^c,Q,nu^c/singlet |
| 11000111 | 265431789 | 2 1 0 -1 | 2 1 0 | t3-t4 | 3,2,1 | 2-4 | f3 p10 | 5+15 | 58 | Q,Q | Lbar,ubar(u),X,e^c |
| 11000110 | 265431798 | 2 1 -1 0 | 2 1 -1 | t2-t4 | 2,1,- | 2-3 | f3 p10 | 5+15 | 50 | Q,d^c | Lbar,ubar(u),e^c,X |
| 11000101 | 265431879 | 2 -1 1 0 | 2 -1 1 | t3-t4 | 3,1,- | 2-3 | f3 p10 | 5+15 | 51 | Lbar,dbar | Lbar,e^c,ubar(u),X |
| 11000100 | 265431987 | 2 -1 0 1 | 2 -1 0 | t1-t4 | 1,-,- | 2-4 | f3 p10 | 5+15 | 43 | Lbar,Qbar | Lbar,e^c,X,ubar(u) |
| 11000011 | 276543189 | -1 2 1 0 | -1 2 1 | t3-t4 | 3,2,- | 1-3 | f6 p5 | 10+30 | 52 | L,Q | e^c,Lbar,ubar(u),X |
| 11000010 | 276543198 | -1 2 0 1 | -1 2 0 | t2-t4 | 2,-,- | 1-4 | f6 p5 | 10+30 | 44 | L,d^c | e^c,Lbar,X,ubar(u) |
| 11000001 | 287654319 | -1 0 2 1 | -1 0 2 | t3-t4 | 3,-,- | 1-4 | f6 p5 | 10+30 | 45 | Qbar,dbar | e^c,X,Lbar,ubar(u) |
| 11000000 | 298765431 | -1 0 1 2 | -1 0 1 | other root | -,-,- | 1-3 | f6 p5 | 10+30 | 37 | Qbar,Qbar | e^c,X,ubar(u),Lbar |
| 10111111 | 142356789 | 1 0 -1 -2 | 1 0 -1 | t3-t4 | 3,2,1 | 1-3 | f-6 p5 | 10+30 | 67 | Q,Q | ebar,X,u^c,L |
| 10111110 | 142356798 | 1 0 -2 -1 | 1 0 -2 | t2-t4 | 2,1,- | 1-4 | f-6 p5 | 10+30 | 59 | Q,d^c | ebar,X,L,u^c |
| 10111101 | 142356879 | 1 -2 0 -1 | 1 -2 0 | t3-t4 | 3,1,- | 1-4 | f-6 p5 | 10+30 | 60 | Lbar,dbar | ebar,L,X,u^c |
| 10111100 | 142356987 | 1 -2 -1 0 | 1 -2 -1 | t1-t4 | 1,-,- | 1-3 | f-6 p5 | 10+30 | 52 | Lbar,Qbar | ebar,L,u^c,X |
| 10111011 | 142357689 | -2 1 0 -1 | -2 1 0 | t3-t4 | 3,2,- | 2-4 | f-3 p10 | 5+15 | 61 | L,Q | L,ebar,X,u^c |
| 10111010 | 142357698 | -2 1 -1 0 | -2 1 -1 | t2-t4 | 2,-,- | 2-3 | f-3 p10 | 5+15 | 53 | L,d^c | L,ebar,u^c,X |
| 10111001 | 142358769 | -2 -1 1 0 | -2 -1 1 | t3-t4 | 3,-,- | 2-3 | f-3 p10 | 5+15 | 54 | Qbar,dbar | L,u^c,ebar,X |
| 10111000 | 142359876 | -2 -1 0 1 | -2 -1 0 | other root | -,-,- | 2-4 | f-3 p10 | 5+15 | 46 | Qbar,Qbar | L,u^c,X,ebar |
| 10110111 | 142365789 | 2 1 0 -1 | 2 1 0 | t3-t4 | 3,2,1 | 2-4 | f-3 p10 | 5+15 | 62 | Q,Q | L,dbar,Qbar,nu^c/singlet |
| 10110110 | 142365798 | 2 1 -1 0 | 2 1 -1 | t2-t4 | 2,1,- | 2-3 | f-3 p10 | 5+15 | 54 | Q,d^c | L,dbar,nu^c/singlet,Qbar |
| 10110101 | 142365879 | 2 -1 1 0 | 2 -1 1 | t3-t4 | 3,1,- | 2-3 | f-3 p10 | 5+15 | 55 | Lbar,dbar | L,nu^c/singlet,dbar,Qbar |
| 10110100 | 142365987 | 2 -1 0 1 | 2 -1 0 | t1-t4 | 1,-,- | 2-4 | f-3 p10 | 5+15 | 47 | Lbar,Qbar | L,nu^c/singlet,Qbar,dbar |
| 10110011 | 142376589 | -1 2 1 0 | -1 2 1 | t3-t4 | 3,2,- | 1-3 | f0 p5 | 6+10+30 | 56 | L,Q | nu^c/singlet,L,dbar,Qbar |
| 10110010 | 142376598 | -1 2 0 1 | -1 2 0 | t2-t4 | 2,-,- | 1-4 | f0 p5 | 6+10+30 | 48 | L,d^c | nu^c/singlet,L,Qbar,dbar |
| 10110001 | 142387659 | -1 0 2 1 | -1 0 2 | t3-t4 | 3,-,- | 1-4 | f0 p5 | 6+10+30 | 49 | Qbar,dbar | nu^c/singlet,Qbar,L,dbar |
| 10110000 | 142398765 | -1 0 1 2 | -1 0 1 | other root | -,-,- | 1-3 | f0 p5 | 6+10+30 | 41 | Qbar,Qbar | nu^c/singlet,Qbar,dbar,L |
| 10101111 | 154236789 | -1/2 -3/2 -5/2 -7/2 | -1/2 -3/2 -5/2 | t3-t4 | 3,2,1 | - | f-3 p10 | 5+15 | 63 | Q,Q | L,dbar,Qbar,nu^c/singlet |
| 10101110 | 154236798 | -1/2 -3/2 -7/2 -5/2 | -1/2 -3/2 -7/2 | t2-t4 | 2,1,- | - | f-3 p10 | 5+15 | 55 | Q,d^c | L,dbar,nu^c/singlet,Qbar |
| 10101101 | 154236879 | -1/2 -7/2 -3/2 -5/2 | -1/2 -7/2 -3/2 | t3-t4 | 3,1,- | - | f-3 p10 | 5+15 | 56 | Lbar,dbar | L,nu^c/singlet,dbar,Qbar |
| 10101100 | 154236987 | -1/2 -7/2 -5/2 -3/2 | -1/2 -7/2 -5/2 | t1-t4 | 1,-,- | - | f-3 p10 | 5+15 | 48 | Lbar,Qbar | L,nu^c/singlet,Qbar,dbar |
| 10101011 | 154237689 | -7/2 -1/2 -3/2 -5/2 | -7/2 -1/2 -3/2 | t3-t4 | 3,2,- | - | f0 p5 | 6+10+30 | 57 | L,Q | nu^c/singlet,L,dbar,Qbar |
| 10101010 | 154237698 | -7/2 -1/2 -5/2 -3/2 | -7/2 -1/2 -5/2 | t2-t4 | 2,-,- | - | f0 p5 | 6+10+30 | 49 | L,d^c | nu^c/singlet,L,Qbar,dbar |
| 10101001 | 154238769 | -7/2 -5/2 -1/2 -3/2 | -7/2 -5/2 -1/2 | t3-t4 | 3,-,- | - | f0 p5 | 6+10+30 | 50 | Qbar,dbar | nu^c/singlet,Qbar,L,dbar |
| 10101000 | 154239876 | -7/2 -5/2 -3/2 -1/2 | -7/2 -5/2 -3/2 | other root | -,-,- | - | f0 p5 | 6+10+30 | 42 | Qbar,Qbar | nu^c/singlet,Qbar,dbar,L |
| 10100111 | 165423789 | 1/2 -1/2 -3/2 -5/2 | 1/2 -1/2 -3/2 | t3-t4 | 3,2,1 | - | f0 p5 | 10+30 | 58 | Q,Q | nu^c/singlet,Q,d^c,Lbar |
| 10100110 | 165423798 | 1/2 -1/2 -5/2 -3/2 | 1/2 -1/2 -5/2 | t2-t4 | 2,1,- | - | f0 p5 | 10+30 | 50 | Q,d^c | nu^c/singlet,Q,Lbar,d^c |
| 10100101 | 165423879 | 1/2 -5/2 -1/2 -3/2 | 1/2 -5/2 -1/2 | t3-t4 | 3,1,- | - | f0 p5 | 10+30 | 51 | Lbar,dbar | nu^c/singlet,Lbar,Q,d^c |
| 10100100 | 165423987 | 1/2 -5/2 -3/2 -1/2 | 1/2 -5/2 -3/2 | t1-t4 | 1,-,- | - | f0 p5 | 10+30 | 43 | Lbar,Qbar | nu^c/singlet,Lbar,d^c,Q |
| 10100011 | 176542389 | -5/2 1/2 -1/2 -3/2 | -5/2 1/2 -1/2 | t3-t4 | 3,2,- | - | f3 p10 | 5+15 | 52 | L,Q | Lbar,nu^c/singlet,Q,d^c |
| 10100010 | 176542398 | -5/2 1/2 -3/2 -1/2 | -5/2 1/2 -3/2 | t2-t4 | 2,-,- | - | f3 p10 | 5+15 | 44 | L,d^c | Lbar,nu^c/singlet,d^c,Q |
| 10100001 | 187654239 | -5/2 -3/2 1/2 -1/2 | -5/2 -3/2 1/2 | t3-t4 | 3,-,- | - | f3 p10 | 5+15 | 45 | Qbar,dbar | Lbar,d^c,nu^c/singlet,Q |
| 10100000 | 198765423 | -5/2 -3/2 -1/2 1/2 | -5/2 -3/2 -1/2 | other root | -,-,- | - | f3 p10 | 5+15 | 37 | Qbar,Qbar | Lbar,d^c,Q,nu^c/singlet |
| 10011111 | 124356789 | 5/2 3/2 1/2 -1/2 | 5/2 3/2 1/2 | t3-t4 | 3,2,1 | - | f-3 p10 | 5+15 | 68 | Q,Q | L,dbar,Qbar,nu^c/singlet |
| 10011110 | 124356798 | 5/2 3/2 -1/2 1/2 | 5/2 3/2 -1/2 | t2-t4 | 2,1,- | - | f-3 p10 | 5+15 | 60 | Q,d^c | L,dbar,nu^c/singlet,Qbar |
| 10011101 | 124356879 | 5/2 -1/2 3/2 1/2 | 5/2 -1/2 3/2 | t3-t4 | 3,1,- | - | f-3 p10 | 5+15 | 61 | Lbar,dbar | L,nu^c/singlet,dbar,Qbar |
| 10011100 | 124356987 | 5/2 -1/2 1/2 3/2 | 5/2 -1/2 1/2 | t1-t4 | 1,-,- | - | f-3 p10 | 5+15 | 53 | Lbar,Qbar | L,nu^c/singlet,Qbar,dbar |
| 10011011 | 124357689 | -1/2 5/2 3/2 1/2 | -1/2 5/2 3/2 | t3-t4 | 3,2,- | - | f0 p5 | 10+30 | 62 | L,Q | nu^c/singlet,L,dbar,Qbar |
| 10011010 | 124357698 | -1/2 5/2 1/2 3/2 | -1/2 5/2 1/2 | t2-t4 | 2,-,- | - | f0 p5 | 10+30 | 54 | L,d^c | nu^c/singlet,L,Qbar,dbar |
| 10011001 | 124358769 | -1/2 1/2 5/2 3/2 | -1/2 1/2 5/2 | t3-t4 | 3,-,- | - | f0 p5 | 10+30 | 55 | Qbar,dbar | nu^c/singlet,Qbar,L,dbar |
| 10011000 | 124359876 | -1/2 1/2 3/2 5/2 | -1/2 1/2 3/2 | other root | -,-,- | - | f0 p5 | 10+30 | 47 | Qbar,Qbar | nu^c/singlet,Qbar,dbar,L |
| 10010111 | 124365789 | 7/2 5/2 3/2 1/2 | 7/2 5/2 3/2 | t3-t4 | 3,2,1 | - | f0 p5 | 6+10+30 | 63 | Q,Q | nu^c/singlet,Q,d^c,Lbar |
| 10010110 | 124365798 | 7/2 5/2 1/2 3/2 | 7/2 5/2 1/2 | t2-t4 | 2,1,- | - | f0 p5 | 6+10+30 | 55 | Q,d^c | nu^c/singlet,Q,Lbar,d^c |
| 10010101 | 124365879 | 7/2 1/2 5/2 3/2 | 7/2 1/2 5/2 | t3-t4 | 3,1,- | - | f0 p5 | 6+10+30 | 56 | Lbar,dbar | nu^c/singlet,Lbar,Q,d^c |
| 10010100 | 124365987 | 7/2 1/2 3/2 5/2 | 7/2 1/2 3/2 | t1-t4 | 1,-,- | - | f0 p5 | 6+10+30 | 48 | Lbar,Qbar | nu^c/singlet,Lbar,d^c,Q |
| 10010011 | 124376589 | 1/2 7/2 5/2 3/2 | 1/2 7/2 5/2 | t3-t4 | 3,2,- | - | f3 p10 | 5+15 | 57 | L,Q | Lbar,nu^c/singlet,Q,d^c |
| 10010010 | 124376598 | 1/2 7/2 3/2 5/2 | 1/2 7/2 3/2 | t2-t4 | 2,-,- | - | f3 p10 | 5+15 | 49 | L,d^c | Lbar,nu^c/singlet,d^c,Q |
| 10010001 | 124387659 | 1/2 3/2 7/2 5/2 | 1/2 3/2 7/2 | t3-t4 | 3,-,- | - | f3 p10 | 5+15 | 50 | Qbar,dbar | Lbar,d^c,nu^c/singlet,Q |
| 10010000 | 124398765 | 1/2 3/2 5/2 7/2 | 1/2 3/2 5/2 | other root | -,-,- | - | f3 p10 | 5+15 | 42 | Qbar,Qbar | Lbar,d^c,Q,nu^c/singlet |
| 10001111 | 125436789 | 1 0 -1 -2 | 1 0 -1 | t3-t4 | 3,2,1 | 1-3 | f0 p5 | 6+10+30 | 64 | Q,Q | nu^c/singlet,Q,d^c,Lbar |
| 10001110 | 125436798 | 1 0 -2 -1 | 1 0 -2 | t2-t4 | 2,1,- | 1-4 | f0 p5 | 6+10+30 | 56 | Q,d^c | nu^c/singlet,Q,Lbar,d^c |
| 10001101 | 125436879 | 1 -2 0 -1 | 1 -2 0 | t3-t4 | 3,1,- | 1-4 | f0 p5 | 6+10+30 | 57 | Lbar,dbar | nu^c/singlet,Lbar,Q,d^c |
| 10001100 | 125436987 | 1 -2 -1 0 | 1 -2 -1 | t1-t4 | 1,-,- | 1-3 | f0 p5 | 6+10+30 | 49 | Lbar,Qbar | nu^c/singlet,Lbar,d^c,Q |
| 10001011 | 125437689 | -2 1 0 -1 | -2 1 0 | t3-t4 | 3,2,- | 2-4 | f3 p10 | 5+15 | 58 | L,Q | Lbar,nu^c/singlet,Q,d^c |
| 10001010 | 125437698 | -2 1 -1 0 | -2 1 -1 | t2-t4 | 2,-,- | 2-3 | f3 p10 | 5+15 | 50 | L,d^c | Lbar,nu^c/singlet,d^c,Q |
| 10001001 | 125438769 | -2 -1 1 0 | -2 -1 1 | t3-t4 | 3,-,- | 2-3 | f3 p10 | 5+15 | 51 | Qbar,dbar | Lbar,d^c,nu^c/singlet,Q |
| 10001000 | 125439876 | -2 -1 0 1 | -2 -1 0 | other root | -,-,- | 2-4 | f3 p10 | 5+15 | 43 | Qbar,Qbar | Lbar,d^c,Q,nu^c/singlet |
| 10000111 | 126543789 | 2 1 0 -1 | 2 1 0 | t3-t4 | 3,2,1 | 2-4 | f3 p10 | 5+15 | 59 | Q,Q | Lbar,ubar(u),X,e^c |
| 10000110 | 126543798 | 2 1 -1 0 | 2 1 -1 | t2-t4 | 2,1,- | 2-3 | f3 p10 | 5+15 | 51 | Q,d^c | Lbar,ubar(u),e^c,X |
| 10000101 | 126543879 | 2 -1 1 0 | 2 -1 1 | t3-t4 | 3,1,- | 2-3 | f3 p10 | 5+15 | 52 | Lbar,dbar | Lbar,e^c,ubar(u),X |
| 10000100 | 126543987 | 2 -1 0 1 | 2 -1 0 | t1-t4 | 1,-,- | 2-4 | f3 p10 | 5+15 | 44 | Lbar,Qbar | Lbar,e^c,X,ubar(u) |
| 10000011 | 127654389 | -1 2 1 0 | -1 2 1 | t3-t4 | 3,2,- | 1-3 | f6 p5 | 10+30 | 53 | L,Q | e^c,Lbar,ubar(u),X |
| 10000010 | 127654398 | -1 2 0 1 | -1 2 0 | t2-t4 | 2,-,- | 1-4 | f6 p5 | 10+30 | 45 | L,d^c | e^c,Lbar,X,ubar(u) |
| 10000001 | 128765439 | -1 0 2 1 | -1 0 2 | t3-t4 | 3,-,- | 1-4 | f6 p5 | 10+30 | 46 | Qbar,dbar | e^c,X,Lbar,ubar(u) |
| 10000000 | 129876543 | -1 0 1 2 | -1 0 1 | other root | -,-,- | 1-3 | f6 p5 | 10+30 | 38 | Qbar,Qbar | e^c,X,ubar(u),Lbar |
| 01111111 | 314256789 | 1 0 -1 -2 | 1 0 -1 | t3-t4 | 3,2,1 | 1-3 | f-6 p5 | 10+30 | 68 | Q,Q | ebar,X,u^c,L |
| 01111110 | 314256798 | 1 0 -2 -1 | 1 0 -2 | t2-t4 | 2,1,- | 1-4 | f-6 p5 | 10+30 | 60 | Q,d^c | ebar,X,L,u^c |
| 01111101 | 314256879 | 1 -2 0 -1 | 1 -2 0 | t3-t4 | 3,1,- | 1-4 | f-6 p5 | 10+30 | 61 | Lbar,dbar | ebar,L,X,u^c |
| 01111100 | 314256987 | 1 -2 -1 0 | 1 -2 -1 | t1-t4 | 1,-,- | 1-3 | f-6 p5 | 10+30 | 53 | Lbar,Qbar | ebar,L,u^c,X |
| 01111011 | 314257689 | -2 1 0 -1 | -2 1 0 | t3-t4 | 3,2,- | 2-4 | f-3 p10 | 5+15 | 62 | L,Q | L,ebar,X,u^c |
| 01111010 | 314257698 | -2 1 -1 0 | -2 1 -1 | t2-t4 | 2,-,- | 2-3 | f-3 p10 | 5+15 | 54 | L,d^c | L,ebar,u^c,X |
| 01111001 | 314258769 | -2 -1 1 0 | -2 -1 1 | t3-t4 | 3,-,- | 2-3 | f-3 p10 | 5+15 | 55 | Qbar,dbar | L,u^c,ebar,X |
| 01111000 | 314259876 | -2 -1 0 1 | -2 -1 0 | other root | -,-,- | 2-4 | f-3 p10 | 5+15 | 47 | Qbar,Qbar | L,u^c,X,ebar |
| 01110111 | 314265789 | 2 1 0 -1 | 2 1 0 | t3-t4 | 3,2,1 | 2-4 | f-3 p10 | 5+15 | 63 | Q,Q | L,dbar,Qbar,nu^c/singlet |
| 01110110 | 314265798 | 2 1 -1 0 | 2 1 -1 | t2-t4 | 2,1,- | 2-3 | f-3 p10 | 5+15 | 55 | Q,d^c | L,dbar,nu^c/singlet,Qbar |
| 01110101 | 314265879 | 2 -1 1 0 | 2 -1 1 | t3-t4 | 3,1,- | 2-3 | f-3 p10 | 5+15 | 56 | Lbar,dbar | L,nu^c/singlet,dbar,Qbar |
| 01110100 | 314265987 | 2 -1 0 1 | 2 -1 0 | t1-t4 | 1,-,- | 2-4 | f-3 p10 | 5+15 | 48 | Lbar,Qbar | L,nu^c/singlet,Qbar,dbar |
| 01110011 | 314276589 | -1 2 1 0 | -1 2 1 | t3-t4 | 3,2,- | 1-3 | f0 p5 | 6+10+30 | 57 | L,Q | nu^c/singlet,L,dbar,Qbar |
| 01110010 | 314276598 | -1 2 0 1 | -1 2 0 | t2-t4 | 2,-,- | 1-4 | f0 p5 | 6+10+30 | 49 | L,d^c | nu^c/singlet,L,Qbar,dbar |
| 01110001 | 314287659 | -1 0 2 1 | -1 0 2 | t3-t4 | 3,-,- | 1-4 | f0 p5 | 6+10+30 | 50 | Qbar,dbar | nu^c/singlet,Qbar,L,dbar |
| 01110000 | 314298765 | -1 0 1 2 | -1 0 1 | other root | -,-,- | 1-3 | f0 p5 | 6+10+30 | 42 | Qbar,Qbar | nu^c/singlet,Qbar,dbar,L |
| 01101111 | 315426789 | -1/2 -3/2 -5/2 -7/2 | -1/2 -3/2 -5/2 | t3-t4 | 3,2,1 | - | f-3 p10 | 5+15 | 64 | Q,Q | L,dbar,Qbar,nu^c/singlet |
| 01101110 | 315426798 | -1/2 -3/2 -7/2 -5/2 | -1/2 -3/2 -7/2 | t2-t4 | 2,1,- | - | f-3 p10 | 5+15 | 56 | Q,d^c | L,dbar,nu^c/singlet,Qbar |
| 01101101 | 315426879 | -1/2 -7/2 -3/2 -5/2 | -1/2 -7/2 -3/2 | t3-t4 | 3,1,- | - | f-3 p10 | 5+15 | 57 | Lbar,dbar | L,nu^c/singlet,dbar,Qbar |
| 01101100 | 315426987 | -1/2 -7/2 -5/2 -3/2 | -1/2 -7/2 -5/2 | t1-t4 | 1,-,- | - | f-3 p10 | 5+15 | 49 | Lbar,Qbar | L,nu^c/singlet,Qbar,dbar |
| 01101011 | 315427689 | -7/2 -1/2 -3/2 -5/2 | -7/2 -1/2 -3/2 | t3-t4 | 3,2,- | - | f0 p5 | 6+10+30 | 58 | L,Q | nu^c/singlet,L,dbar,Qbar |
| 01101010 | 315427698 | -7/2 -1/2 -5/2 -3/2 | -7/2 -1/2 -5/2 | t2-t4 | 2,-,- | - | f0 p5 | 6+10+30 | 50 | L,d^c | nu^c/singlet,L,Qbar,dbar |
| 01101001 | 315428769 | -7/2 -5/2 -1/2 -3/2 | -7/2 -5/2 -1/2 | t3-t4 | 3,-,- | - | f0 p5 | 6+10+30 | 51 | Qbar,dbar | nu^c/singlet,Qbar,L,dbar |
| 01101000 | 315429876 | -7/2 -5/2 -3/2 -1/2 | -7/2 -5/2 -3/2 | other root | -,-,- | - | f0 p5 | 6+10+30 | 43 | Qbar,Qbar | nu^c/singlet,Qbar,dbar,L |
| 01100111 | 316542789 | 1/2 -1/2 -3/2 -5/2 | 1/2 -1/2 -3/2 | t3-t4 | 3,2,1 | - | f0 p5 | 10+30 | 59 | Q,Q | nu^c/singlet,Q,d^c,Lbar |
| 01100110 | 316542798 | 1/2 -1/2 -5/2 -3/2 | 1/2 -1/2 -5/2 | t2-t4 | 2,1,- | - | f0 p5 | 10+30 | 51 | Q,d^c | nu^c/singlet,Q,Lbar,d^c |
| 01100101 | 316542879 | 1/2 -5/2 -1/2 -3/2 | 1/2 -5/2 -1/2 | t3-t4 | 3,1,- | - | f0 p5 | 10+30 | 52 | Lbar,dbar | nu^c/singlet,Lbar,Q,d^c |
| 01100100 | 316542987 | 1/2 -5/2 -3/2 -1/2 | 1/2 -5/2 -3/2 | t1-t4 | 1,-,- | - | f0 p5 | 10+30 | 44 | Lbar,Qbar | nu^c/singlet,Lbar,d^c,Q |
| 01100011 | 317654289 | -5/2 1/2 -1/2 -3/2 | -5/2 1/2 -1/2 | t3-t4 | 3,2,- | - | f3 p10 | 5+15 | 53 | L,Q | Lbar,nu^c/singlet,Q,d^c |
| 01100010 | 317654298 | -5/2 1/2 -3/2 -1/2 | -5/2 1/2 -3/2 | t2-t4 | 2,-,- | - | f3 p10 | 5+15 | 45 | L,d^c | Lbar,nu^c/singlet,d^c,Q |
| 01100001 | 318765429 | -5/2 -3/2 1/2 -1/2 | -5/2 -3/2 1/2 | t3-t4 | 3,-,- | - | f3 p10 | 5+15 | 46 | Qbar,dbar | Lbar,d^c,nu^c/singlet,Q |
| 01100000 | 319876542 | -5/2 -3/2 -1/2 1/2 | -5/2 -3/2 -1/2 | other root | -,-,- | - | f3 p10 | 5+15 | 38 | Qbar,Qbar | Lbar,d^c,Q,nu^c/singlet |
| 01011111 | 231456789 | 5/2 3/2 1/2 -1/2 | 5/2 3/2 1/2 | t3-t4 | 3,2,1 | - | f-3 p10 | 5+15 | 69 | Q,Q | L,dbar,Qbar,nu^c/singlet |
| 01011110 | 231456798 | 5/2 3/2 -1/2 1/2 | 5/2 3/2 -1/2 | t2-t4 | 2,1,- | - | f-3 p10 | 5+15 | 61 | Q,d^c | L,dbar,nu^c/singlet,Qbar |
| 01011101 | 231456879 | 5/2 -1/2 3/2 1/2 | 5/2 -1/2 3/2 | t3-t4 | 3,1,- | - | f-3 p10 | 5+15 | 62 | Lbar,dbar | L,nu^c/singlet,dbar,Qbar |
| 01011100 | 231456987 | 5/2 -1/2 1/2 3/2 | 5/2 -1/2 1/2 | t1-t4 | 1,-,- | - | f-3 p10 | 5+15 | 54 | Lbar,Qbar | L,nu^c/singlet,Qbar,dbar |
| 01011011 | 231457689 | -1/2 5/2 3/2 1/2 | -1/2 5/2 3/2 | t3-t4 | 3,2,- | - | f0 p5 | 10+30 | 63 | L,Q | nu^c/singlet,L,dbar,Qbar |
| 01011010 | 231457698 | -1/2 5/2 1/2 3/2 | -1/2 5/2 1/2 | t2-t4 | 2,-,- | - | f0 p5 | 10+30 | 55 | L,d^c | nu^c/singlet,L,Qbar,dbar |
| 01011001 | 231458769 | -1/2 1/2 5/2 3/2 | -1/2 1/2 5/2 | t3-t4 | 3,-,- | - | f0 p5 | 10+30 | 56 | Qbar,dbar | nu^c/singlet,Qbar,L,dbar |
| 01011000 | 231459876 | -1/2 1/2 3/2 5/2 | -1/2 1/2 3/2 | other root | -,-,- | - | f0 p5 | 10+30 | 48 | Qbar,Qbar | nu^c/singlet,Qbar,dbar,L |
| 01010111 | 231465789 | 7/2 5/2 3/2 1/2 | 7/2 5/2 3/2 | t3-t4 | 3,2,1 | - | f0 p5 | 6+10+30 | 64 | Q,Q | nu^c/singlet,Q,d^c,Lbar |
| 01010110 | 231465798 | 7/2 5/2 1/2 3/2 | 7/2 5/2 1/2 | t2-t4 | 2,1,- | - | f0 p5 | 6+10+30 | 56 | Q,d^c | nu^c/singlet,Q,Lbar,d^c |
| 01010101 | 231465879 | 7/2 1/2 5/2 3/2 | 7/2 1/2 5/2 | t3-t4 | 3,1,- | - | f0 p5 | 6+10+30 | 57 | Lbar,dbar | nu^c/singlet,Lbar,Q,d^c |
| 01010100 | 231465987 | 7/2 1/2 3/2 5/2 | 7/2 1/2 3/2 | t1-t4 | 1,-,- | - | f0 p5 | 6+10+30 | 49 | Lbar,Qbar | nu^c/singlet,Lbar,d^c,Q |
| 01010011 | 231476589 | 1/2 7/2 5/2 3/2 | 1/2 7/2 5/2 | t3-t4 | 3,2,- | - | f3 p10 | 5+15 | 58 | L,Q | Lbar,nu^c/singlet,Q,d^c |
| 01010010 | 231476598 | 1/2 7/2 3/2 5/2 | 1/2 7/2 3/2 | t2-t4 | 2,-,- | - | f3 p10 | 5+15 | 50 | L,d^c | Lbar,nu^c/singlet,d^c,Q |
| 01010001 | 231487659 | 1/2 3/2 7/2 5/2 | 1/2 3/2 7/2 | t3-t4 | 3,-,- | - | f3 p10 | 5+15 | 51 | Qbar,dbar | Lbar,d^c,nu^c/singlet,Q |
| 01010000 | 231498765 | 1/2 3/2 5/2 7/2 | 1/2 3/2 5/2 | other root | -,-,- | - | f3 p10 | 5+15 | 43 | Qbar,Qbar | Lbar,d^c,Q,nu^c/singlet |
| 01001111 | 231546789 | 1 0 -1 -2 | 1 0 -1 | t3-t4 | 3,2,1 | 1-3 | f0 p5 | 6+10+30 | 65 | Q,Q | nu^c/singlet,Q,d^c,Lbar |
| 01001110 | 231546798 | 1 0 -2 -1 | 1 0 -2 | t2-t4 | 2,1,- | 1-4 | f0 p5 | 6+10+30 | 57 | Q,d^c | nu^c/singlet,Q,Lbar,d^c |
| 01001101 | 231546879 | 1 -2 0 -1 | 1 -2 0 | t3-t4 | 3,1,- | 1-4 | f0 p5 | 6+10+30 | 58 | Lbar,dbar | nu^c/singlet,Lbar,Q,d^c |
| 01001100 | 231546987 | 1 -2 -1 0 | 1 -2 -1 | t1-t4 | 1,-,- | 1-3 | f0 p5 | 6+10+30 | 50 | Lbar,Qbar | nu^c/singlet,Lbar,d^c,Q |
| 01001011 | 231547689 | -2 1 0 -1 | -2 1 0 | t3-t4 | 3,2,- | 2-4 | f3 p10 | 5+15 | 59 | L,Q | Lbar,nu^c/singlet,Q,d^c |
| 01001010 | 231547698 | -2 1 -1 0 | -2 1 -1 | t2-t4 | 2,-,- | 2-3 | f3 p10 | 5+15 | 51 | L,d^c | Lbar,nu^c/singlet,d^c,Q |
| 01001001 | 231548769 | -2 -1 1 0 | -2 -1 1 | t3-t4 | 3,-,- | 2-3 | f3 p10 | 5+15 | 52 | Qbar,dbar | Lbar,d^c,nu^c/singlet,Q |
| 01001000 | 231549876 | -2 -1 0 1 | -2 -1 0 | other root | -,-,- | 2-4 | f3 p10 | 5+15 | 44 | Qbar,Qbar | Lbar,d^c,Q,nu^c/singlet |
| 01000111 | 231654789 | 2 1 0 -1 | 2 1 0 | t3-t4 | 3,2,1 | 2-4 | f3 p10 | 5+15 | 60 | Q,Q | Lbar,ubar(u),X,e^c |
| 01000110 | 231654798 | 2 1 -1 0 | 2 1 -1 | t2-t4 | 2,1,- | 2-3 | f3 p10 | 5+15 | 52 | Q,d^c | Lbar,ubar(u),e^c,X |
| 01000101 | 231654879 | 2 -1 1 0 | 2 -1 1 | t3-t4 | 3,1,- | 2-3 | f3 p10 | 5+15 | 53 | Lbar,dbar | Lbar,e^c,ubar(u),X |
| 01000100 | 231654987 | 2 -1 0 1 | 2 -1 0 | t1-t4 | 1,-,- | 2-4 | f3 p10 | 5+15 | 45 | Lbar,Qbar | Lbar,e^c,X,ubar(u) |
| 01000011 | 231765489 | -1 2 1 0 | -1 2 1 | t3-t4 | 3,2,- | 1-3 | f6 p5 | 10+30 | 54 | L,Q | e^c,Lbar,ubar(u),X |
| 01000010 | 231765498 | -1 2 0 1 | -1 2 0 | t2-t4 | 2,-,- | 1-4 | f6 p5 | 10+30 | 46 | L,d^c | e^c,Lbar,X,ubar(u) |
| 01000001 | 231876549 | -1 0 2 1 | -1 0 2 | t3-t4 | 3,-,- | 1-4 | f6 p5 | 10+30 | 47 | Qbar,dbar | e^c,X,Lbar,ubar(u) |
| 01000000 | 231987654 | -1 0 1 2 | -1 0 1 | other root | -,-,- | 1-3 | f6 p5 | 10+30 | 39 | Qbar,Qbar | e^c,X,ubar(u),Lbar |
| 00111111 | 134256789 | 1 0 -1 -2 | 1 0 -1 | t3-t4 | 3,2,1 | 1-3 | f-6 p5 | 10+30 | 69 | Q,Q | ebar,X,u^c,L |
| 00111110 | 134256798 | 1 0 -2 -1 | 1 0 -2 | t2-t4 | 2,1,- | 1-4 | f-6 p5 | 10+30 | 61 | Q,d^c | ebar,X,L,u^c |
| 00111101 | 134256879 | 1 -2 0 -1 | 1 -2 0 | t3-t4 | 3,1,- | 1-4 | f-6 p5 | 10+30 | 62 | Lbar,dbar | ebar,L,X,u^c |
| 00111100 | 134256987 | 1 -2 -1 0 | 1 -2 -1 | t1-t4 | 1,-,- | 1-3 | f-6 p5 | 10+30 | 54 | Lbar,Qbar | ebar,L,u^c,X |
| 00111011 | 134257689 | -2 1 0 -1 | -2 1 0 | t3-t4 | 3,2,- | 2-4 | f-3 p10 | 5+15 | 63 | L,Q | L,ebar,X,u^c |
| 00111010 | 134257698 | -2 1 -1 0 | -2 1 -1 | t2-t4 | 2,-,- | 2-3 | f-3 p10 | 5+15 | 55 | L,d^c | L,ebar,u^c,X |
| 00111001 | 134258769 | -2 -1 1 0 | -2 -1 1 | t3-t4 | 3,-,- | 2-3 | f-3 p10 | 5+15 | 56 | Qbar,dbar | L,u^c,ebar,X |
| 00111000 | 134259876 | -2 -1 0 1 | -2 -1 0 | other root | -,-,- | 2-4 | f-3 p10 | 5+15 | 48 | Qbar,Qbar | L,u^c,X,ebar |
| 00110111 | 134265789 | 2 1 0 -1 | 2 1 0 | t3-t4 | 3,2,1 | 2-4 | f-3 p10 | 5+15 | 64 | Q,Q | L,dbar,Qbar,nu^c/singlet |
| 00110110 | 134265798 | 2 1 -1 0 | 2 1 -1 | t2-t4 | 2,1,- | 2-3 | f-3 p10 | 5+15 | 56 | Q,d^c | L,dbar,nu^c/singlet,Qbar |
| 00110101 | 134265879 | 2 -1 1 0 | 2 -1 1 | t3-t4 | 3,1,- | 2-3 | f-3 p10 | 5+15 | 57 | Lbar,dbar | L,nu^c/singlet,dbar,Qbar |
| 00110100 | 134265987 | 2 -1 0 1 | 2 -1 0 | t1-t4 | 1,-,- | 2-4 | f-3 p10 | 5+15 | 49 | Lbar,Qbar | L,nu^c/singlet,Qbar,dbar |
| 00110011 | 134276589 | -1 2 1 0 | -1 2 1 | t3-t4 | 3,2,- | 1-3 | f0 p5 | 6+10+30 | 58 | L,Q | nu^c/singlet,L,dbar,Qbar |
| 00110010 | 134276598 | -1 2 0 1 | -1 2 0 | t2-t4 | 2,-,- | 1-4 | f0 p5 | 6+10+30 | 50 | L,d^c | nu^c/singlet,L,Qbar,dbar |
| 00110001 | 134287659 | -1 0 2 1 | -1 0 2 | t3-t4 | 3,-,- | 1-4 | f0 p5 | 6+10+30 | 51 | Qbar,dbar | nu^c/singlet,Qbar,L,dbar |
| 00110000 | 134298765 | -1 0 1 2 | -1 0 1 | other root | -,-,- | 1-3 | f0 p5 | 6+10+30 | 43 | Qbar,Qbar | nu^c/singlet,Qbar,dbar,L |
| 00101111 | 135426789 | -1/2 -3/2 -5/2 -7/2 | -1/2 -3/2 -5/2 | t3-t4 | 3,2,1 | - | f-3 p10 | 5+15 | 65 | Q,Q | L,dbar,Qbar,nu^c/singlet |
| 00101110 | 135426798 | -1/2 -3/2 -7/2 -5/2 | -1/2 -3/2 -7/2 | t2-t4 | 2,1,- | - | f-3 p10 | 5+15 | 57 | Q,d^c | L,dbar,nu^c/singlet,Qbar |
| 00101101 | 135426879 | -1/2 -7/2 -3/2 -5/2 | -1/2 -7/2 -3/2 | t3-t4 | 3,1,- | - | f-3 p10 | 5+15 | 58 | Lbar,dbar | L,nu^c/singlet,dbar,Qbar |
| 00101100 | 135426987 | -1/2 -7/2 -5/2 -3/2 | -1/2 -7/2 -5/2 | t1-t4 | 1,-,- | - | f-3 p10 | 5+15 | 50 | Lbar,Qbar | L,nu^c/singlet,Qbar,dbar |
| 00101011 | 135427689 | -7/2 -1/2 -3/2 -5/2 | -7/2 -1/2 -3/2 | t3-t4 | 3,2,- | - | f0 p5 | 6+10+30 | 59 | L,Q | nu^c/singlet,L,dbar,Qbar |
| 00101010 | 135427698 | -7/2 -1/2 -5/2 -3/2 | -7/2 -1/2 -5/2 | t2-t4 | 2,-,- | - | f0 p5 | 6+10+30 | 51 | L,d^c | nu^c/singlet,L,Qbar,dbar |
| 00101001 | 135428769 | -7/2 -5/2 -1/2 -3/2 | -7/2 -5/2 -1/2 | t3-t4 | 3,-,- | - | f0 p5 | 6+10+30 | 52 | Qbar,dbar | nu^c/singlet,Qbar,L,dbar |
| 00101000 | 135429876 | -7/2 -5/2 -3/2 -1/2 | -7/2 -5/2 -3/2 | other root | -,-,- | - | f0 p5 | 6+10+30 | 44 | Qbar,Qbar | nu^c/singlet,Qbar,dbar,L |
| 00100111 | 136542789 | 1/2 -1/2 -3/2 -5/2 | 1/2 -1/2 -3/2 | t3-t4 | 3,2,1 | - | f0 p5 | 10+30 | 60 | Q,Q | nu^c/singlet,Q,d^c,Lbar |
| 00100110 | 136542798 | 1/2 -1/2 -5/2 -3/2 | 1/2 -1/2 -5/2 | t2-t4 | 2,1,- | - | f0 p5 | 10+30 | 52 | Q,d^c | nu^c/singlet,Q,Lbar,d^c |
| 00100101 | 136542879 | 1/2 -5/2 -1/2 -3/2 | 1/2 -5/2 -1/2 | t3-t4 | 3,1,- | - | f0 p5 | 10+30 | 53 | Lbar,dbar | nu^c/singlet,Lbar,Q,d^c |
| 00100100 | 136542987 | 1/2 -5/2 -3/2 -1/2 | 1/2 -5/2 -3/2 | t1-t4 | 1,-,- | - | f0 p5 | 10+30 | 45 | Lbar,Qbar | nu^c/singlet,Lbar,d^c,Q |
| 00100011 | 137654289 | -5/2 1/2 -1/2 -3/2 | -5/2 1/2 -1/2 | t3-t4 | 3,2,- | - | f3 p10 | 5+15 | 54 | L,Q | Lbar,nu^c/singlet,Q,d^c |
| 00100010 | 137654298 | -5/2 1/2 -3/2 -1/2 | -5/2 1/2 -3/2 | t2-t4 | 2,-,- | - | f3 p10 | 5+15 | 46 | L,d^c | Lbar,nu^c/singlet,d^c,Q |
| 00100001 | 138765429 | -5/2 -3/2 1/2 -1/2 | -5/2 -3/2 1/2 | t3-t4 | 3,-,- | - | f3 p10 | 5+15 | 47 | Qbar,dbar | Lbar,d^c,nu^c/singlet,Q |
| 00100000 | 139876542 | -5/2 -3/2 -1/2 1/2 | -5/2 -3/2 -1/2 | other root | -,-,- | - | f3 p10 | 5+15 | 39 | Qbar,Qbar | Lbar,d^c,Q,nu^c/singlet |
| 00011111 | 123456789 | 5/2 3/2 1/2 -1/2 | 5/2 3/2 1/2 | t3-t4 | 3,2,1 | - | f-3 p10 | 5+15 | 70 | Q,Q | L,dbar,Qbar,nu^c/singlet |
| 00011110 | 123456798 | 5/2 3/2 -1/2 1/2 | 5/2 3/2 -1/2 | t2-t4 | 2,1,- | - | f-3 p10 | 5+15 | 62 | Q,d^c | L,dbar,nu^c/singlet,Qbar |
| 00011101 | 123456879 | 5/2 -1/2 3/2 1/2 | 5/2 -1/2 3/2 | t3-t4 | 3,1,- | - | f-3 p10 | 5+15 | 63 | Lbar,dbar | L,nu^c/singlet,dbar,Qbar |
| 00011100 | 123456987 | 5/2 -1/2 1/2 3/2 | 5/2 -1/2 1/2 | t1-t4 | 1,-,- | - | f-3 p10 | 5+15 | 55 | Lbar,Qbar | L,nu^c/singlet,Qbar,dbar |
| 00011011 | 123457689 | -1/2 5/2 3/2 1/2 | -1/2 5/2 3/2 | t3-t4 | 3,2,- | - | f0 p5 | 10+30 | 64 | L,Q | nu^c/singlet,L,dbar,Qbar |
| 00011010 | 123457698 | -1/2 5/2 1/2 3/2 | -1/2 5/2 1/2 | t2-t4 | 2,-,- | - | f0 p5 | 10+30 | 56 | L,d^c | nu^c/singlet,L,Qbar,dbar |
| 00011001 | 123458769 | -1/2 1/2 5/2 3/2 | -1/2 1/2 5/2 | t3-t4 | 3,-,- | - | f0 p5 | 10+30 | 57 | Qbar,dbar | nu^c/singlet,Qbar,L,dbar |
| 00011000 | 123459876 | -1/2 1/2 3/2 5/2 | -1/2 1/2 3/2 | other root | -,-,- | - | f0 p5 | 10+30 | 49 | Qbar,Qbar | nu^c/singlet,Qbar,dbar,L |
| 00010111 | 123465789 | 7/2 5/2 3/2 1/2 | 7/2 5/2 3/2 | t3-t4 | 3,2,1 | - | f0 p5 | 6+10+30 | 65 | Q,Q | nu^c/singlet,Q,d^c,Lbar |
| 00010110 | 123465798 | 7/2 5/2 1/2 3/2 | 7/2 5/2 1/2 | t2-t4 | 2,1,- | - | f0 p5 | 6+10+30 | 57 | Q,d^c | nu^c/singlet,Q,Lbar,d^c |
| 00010101 | 123465879 | 7/2 1/2 5/2 3/2 | 7/2 1/2 5/2 | t3-t4 | 3,1,- | - | f0 p5 | 6+10+30 | 58 | Lbar,dbar | nu^c/singlet,Lbar,Q,d^c |
| 00010100 | 123465987 | 7/2 1/2 3/2 5/2 | 7/2 1/2 3/2 | t1-t4 | 1,-,- | - | f0 p5 | 6+10+30 | 50 | Lbar,Qbar | nu^c/singlet,Lbar,d^c,Q |
| 00010011 | 123476589 | 1/2 7/2 5/2 3/2 | 1/2 7/2 5/2 | t3-t4 | 3,2,- | - | f3 p10 | 5+15 | 59 | L,Q | Lbar,nu^c/singlet,Q,d^c |
| 00010010 | 123476598 | 1/2 7/2 3/2 5/2 | 1/2 7/2 3/2 | t2-t4 | 2,-,- | - | f3 p10 | 5+15 | 51 | L,d^c | Lbar,nu^c/singlet,d^c,Q |
| 00010001 | 123487659 | 1/2 3/2 7/2 5/2 | 1/2 3/2 7/2 | t3-t4 | 3,-,- | - | f3 p10 | 5+15 | 52 | Qbar,dbar | Lbar,d^c,nu^c/singlet,Q |
| 00010000 | 123498765 | 1/2 3/2 5/2 7/2 | 1/2 3/2 5/2 | other root | -,-,- | - | f3 p10 | 5+15 | 44 | Qbar,Qbar | Lbar,d^c,Q,nu^c/singlet |
| 00001111 | 123546789 | 1 0 -1 -2 | 1 0 -1 | t3-t4 | 3,2,1 | 1-3 | f0 p5 | 6+10+30 | 66 | Q,Q | nu^c/singlet,Q,d^c,Lbar |
| 00001110 | 123546798 | 1 0 -2 -1 | 1 0 -2 | t2-t4 | 2,1,- | 1-4 | f0 p5 | 6+10+30 | 58 | Q,d^c | nu^c/singlet,Q,Lbar,d^c |
| 00001101 | 123546879 | 1 -2 0 -1 | 1 -2 0 | t3-t4 | 3,1,- | 1-4 | f0 p5 | 6+10+30 | 59 | Lbar,dbar | nu^c/singlet,Lbar,Q,d^c |
| 00001100 | 123546987 | 1 -2 -1 0 | 1 -2 -1 | t1-t4 | 1,-,- | 1-3 | f0 p5 | 6+10+30 | 51 | Lbar,Qbar | nu^c/singlet,Lbar,d^c,Q |
| 00001011 | 123547689 | -2 1 0 -1 | -2 1 0 | t3-t4 | 3,2,- | 2-4 | f3 p10 | 5+15 | 60 | L,Q | Lbar,nu^c/singlet,Q,d^c |
| 00001010 | 123547698 | -2 1 -1 0 | -2 1 -1 | t2-t4 | 2,-,- | 2-3 | f3 p10 | 5+15 | 52 | L,d^c | Lbar,nu^c/singlet,d^c,Q |
| 00001001 | 123548769 | -2 -1 1 0 | -2 -1 1 | t3-t4 | 3,-,- | 2-3 | f3 p10 | 5+15 | 53 | Qbar,dbar | Lbar,d^c,nu^c/singlet,Q |
| 00001000 | 123549876 | -2 -1 0 1 | -2 -1 0 | other root | -,-,- | 2-4 | f3 p10 | 5+15 | 45 | Qbar,Qbar | Lbar,d^c,Q,nu^c/singlet |
| 00000111 | 123654789 | 2 1 0 -1 | 2 1 0 | t3-t4 | 3,2,1 | 2-4 | f3 p10 | 5+15 | 61 | Q,Q | Lbar,ubar(u),X,e^c |
| 00000110 | 123654798 | 2 1 -1 0 | 2 1 -1 | t2-t4 | 2,1,- | 2-3 | f3 p10 | 5+15 | 53 | Q,d^c | Lbar,ubar(u),e^c,X |
| 00000101 | 123654879 | 2 -1 1 0 | 2 -1 1 | t3-t4 | 3,1,- | 2-3 | f3 p10 | 5+15 | 54 | Lbar,dbar | Lbar,e^c,ubar(u),X |
| 00000100 | 123654987 | 2 -1 0 1 | 2 -1 0 | t1-t4 | 1,-,- | 2-4 | f3 p10 | 5+15 | 46 | Lbar,Qbar | Lbar,e^c,X,ubar(u) |
| 00000011 | 123765489 | -1 2 1 0 | -1 2 1 | t3-t4 | 3,2,- | 1-3 | f6 p5 | 10+30 | 55 | L,Q | e^c,Lbar,ubar(u),X |
| 00000010 | 123765498 | -1 2 0 1 | -1 2 0 | t2-t4 | 2,-,- | 1-4 | f6 p5 | 10+30 | 47 | L,d^c | e^c,Lbar,X,ubar(u) |
| 00000001 | 123876549 | -1 0 2 1 | -1 0 2 | t3-t4 | 3,-,- | 1-4 | f6 p5 | 10+30 | 48 | Qbar,dbar | e^c,X,Lbar,ubar(u) |
| 00000000 | 123987654 | -1 0 1 2 | -1 0 1 | other root | -,-,- | 1-3 | f6 p5 | 10+30 | 40 | Qbar,Qbar | e^c,X,ubar(u),Lbar |
