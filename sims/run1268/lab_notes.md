# Run 1268: the tower's arm rule, the loop law, the hub and the closed E8 machine (stage 3b)

First reader. Lean: `TopDown/Floor/ArmLoops.lean`. Results: `results.json`. Code: `run.py` (numpy only;
settings read from the register through `sims/params.py`).

## Searched first

- `registry.py find arm loop thirds`: BOT-163, BOT-165, BOT-209 (3/3), BOT-154, BOT-156, BOT-160, BOT-166,
  BOT-167, BOT-207 (2/3). `registry.py find coprime nine boxes hub`: BOT-160, BOT-161, BOT-204 (3/4),
  MAT-090, BOT-196.
- `seen.py arm rule coprime` and `seen.py listen pentagon triangle thirds`: MAP.md lines of BOT-209,
  BOT-163, BOT-165, BOT-166; notes/BOXES.md (stage 3 paragraph); notes/tower-closing-the-loop-2026-11-26.md
  ("a triangle ticking colour, a pentagon listening").
- Found and used: the second reader's scratch (notes/second-nor-nets/*.py, read, not copied);
  RingLinks (entry_lap, slot_keeps_its_own, return_even_freezes, return_six_steady, six);
  RingClocks (ringStep, fedRun, ringStep_returns); NandLoop (netStep, pinned_forever).
- The key thing found in the search: the listening loop of the arm rule (first gate NOR(own last, triangle
  gate)) is EXACTLY the return loop of BOT-161 / RingLinks part 4 (`fedRun (six s)`): one machine. So
  half of part B is already proven there (even lengths).

## Tested

A. The arm rule as a function from arm lengths to a gate net, under the listening wiring, in two readings
   of "closed through the branch node" (each loop owns a copy of the branch node; or one shared hub gate),
   checked against every storey of the records (E3 to the closing node).
B. A ring of L NOT gates whose first gate is NOR(own last, one gate of a free ring of three): every
   start counted for L = 1 to 16, the slot count (resting on the proven lap law) for L = 1 to 24; the law
   proven in Lean for every L. Entry kinds NOR, NAND, flip (XNOR) compared for L = 1 to 13.
C. Every tree with one branch node of degree 3 on n = 4 to 12 nodes, degree 4 on n = 5 to 9: loops,
   triangle, thirds (every start counted), joint period, Coxeter number where the tree is of type A, D, E.
D. The hub of run 794 as rebuilt in run 1266 (gen ring 3 tapped at g, hub ring H entered at e): boxes for
   H = 1 to 15, and the derivation of nine from the law of B.
E. NandLoop (BOT-066) read as the E8 loops 3, 5, 2 closed into one cycle; on the starts where the triangle
   keeps its clock, the pentagon's shares. Side probe: two triangles talking to each other (E6's fifths).

## Predicted before (saved before the first real run)

The lead's guesses:
1. The arm rule reproduces the tower's storey drawings from E5 up; for the lowest storeys the records are
   too thin to tell.
2. The counting law is lap arithmetic: a loop of L flips fed a six-tick stream; thirds exactly when L is
   coprime to 6; provable with the slot argument.
3. For n = 8, E8 is the only one-branch tree that ticks in thirds; but among the E series every length
   coprime to 6 does, so 8 is not singled out by thirds.
4. The match of the free joint period 30 with E8's Coxeter number is alone in the list and is a
   coincidence of small numbers; the net does not know the inequality 1/p + 1/q + 1/r > 1.
5. The hub is the same net; the nine boxes follow from the same law.
6. NandLoop is the closed E8 machine of loops 3 and 5, and on its surviving cycles the pentagon still sits
   on thirds. Least sure of this one.

Mine (first reader), where they add to or differ from the lead's:
- B, sharper: with the triangle on its six-tick cycle, a loop with gcd(L, 6) = 1 forgets its own start
  within 4 laps and its entry gate settles to ONE stream, the same for every such L: on at the ticks
  with (t + s) mod 6 in {0, 4}; so every even-numbered gate of the loop is on 1/3, every odd one 2/3.
  gcd = 3: forgets its start, halves (the entry is NOT of the stream one tick back). gcd = 2: freezes
  (RingLinks). 6 | L: keeps the quiet half of its slots, so thirds from SOME starts only, a share
  C(L/2, L/3) / 2^(L/2) of all starts (3/8 at L = 6). On the triangle's two-tick cycle (2 of 8 starts):
  odd L halves, even L keeps half its slots. So "thirds from every ticking start" iff gcd(L, 6) = 1;
  "thirds from some start" iff gcd(L, 6) is 1 or 6. Shares of starts with a third: 3/4 for gcd 1.
- NOR is needed only as "an entry that clears on one value of the stream"; a NAND entry gives thirds
  too (2/3 at the entry); a flip entry gives none.
- A: with each loop owning its copy of the branch node, the listen column reproduces E5 to the closing
  hexagon; with one shared hub gate, every tree with an arm of 1 ticks in thirds (the arm of one becomes a
  single gate NOR(hub, itself), a loop of 1, coprime to 6), so E5, E6, E7 would show thirds: the shared
  reading fails the tower's column.
- C: n = 8: only (1, 2, 4). Over n = 4 to 12 the trees with thirds from every ticking start are exactly
  those with a triangle and another loop of length 5, 7, 11 (arm 4, 6, 10), e.g. (2, 2, 4) at n = 9,
  and E_n has thirds exactly for n - 3 coprime to 6 (n = 8, 10, 14, ...), partly for n = 9, 15.
- D: nine boxes iff gcd(H, 6) = 1 and H >= 3; three boxes when 3 | H (every hub gate is then a shifted
  copy of the triangle's stream, and tap and entry merge into one phase); even hubs muddle. One law.
- E: on every start whose latch pins and whose triangle ticks (600 of 1024), every pentagon gate sits on
  1/3 or 2/3 (proven, by pinned_forever plus B); on the 412 with the triangle on 000/111, halves.

## Results

All counts exhaustive (every start) unless marked. Lean: `TopDown/Floor/ArmLoops.lean` passed
`lake env lean` (no sorry, no native_decide; standard axioms only). Run time 4 s.

### B. The law of a loop fed the triangle (proven for every L; counted for L = 1 to 16, slot count to 24)

Share of ALL starts (triangle and loop) on a cycle where some loop gate sits on 1/3 or 2/3:

| L | gcd(L,6) | share with a third | what the loop does when the triangle ticks (proven) |
|---|---|---|---|
| 1, 5, 7, 11, 13, 17, 19, 23 | 1 | 3/4 | forgets its start within 4 laps; entry on at (t+s) mod 6 in {0,4}; even gates 1/3, odd gates 2/3 |
| 3, 9, 15, 21 | 3 | 0 | forgets its start within 2 laps; entry = NOT of the stream one tick back: halves |
| 2, 4, 8, 10, 14, 16, 20, 22 | 2 | 0 | freezes (stage 2's theorem) |
| 6, 12, 18, 24 | 6 | 3/8, 15/64, 21/128, 495/4096 | keeps the quiet half of its slots; thirds when L/3 of the L/2 kept slots are 1: C(L/2, L/3)/2^(L/2) |

On the triangle's other cycle (000/111, 2 of 8 starts): odd loops halves; even loops keep one parity of
slots (shares k/L: quarters at 4, eighths at 8, ...). Exhaustive and slot count agree for L = 1 to 16;
the law's prediction agrees for L = 1 to 24. The 3/4 is exactly the triangle's 6 of 8 ticking starts
(the loop's own start never matters for gcd 1). The scratch claim "thirds exactly when L shares no
factor with 6" is right for "from every ticking start"; for "from some start" add the multiples of 6.

Entry kinds (L = 1 to 13): NAND entry gives the same table (thirds at gcd 1, 3/8 and 15/64 at 6 and 12);
a flip entry (XNOR) gives no thirds at L = 1 to 11 and 13; at L = 12 it gives thirds on 3/16 of starts (results.json, B_entry_kinds; slip found by the second read). So what is needed is an entry that clears (or sets) on one
value of the stream; NOR as such is not needed.

### A. The arm rule against the storeys

Two readings of "closed through the branch node": each loop owns a copy of the branch node (loops of
arm + 1), or one shared hub gate (then each non-driving arm is a loop of `arm` fed by the hub).

| storey | diagram (first n nodes of E8) | rule gives | tower (quote) | listen column, computed (own copies) | match |
|---|---|---|---|---|---|
| E1 | node 1 | no branch node | "one NOR" | - | rule silent |
| E2 | nodes 1, 2 not joined | no branch node | "a two-loop latch" | - | rule silent; the latch is not an arm here |
| E3 | 1-3, and 2 alone | no branch node | "a triangle" | triangle halves | triangle put in |
| E4 | path 2-4-3-1; node 4 of degree 2 | triangle + latch if node 4 is closed anyway; triangle + node 2 hanging if only branch nodes close | "either a triangle plus a hanging node (3 + 1) or a square" | triangle + hanging node: halves | needs a convention; the forced reading (triangle + latch) is not one of the tower's drawings |
| E5 = D5 | arms 1, 1, 2 | loops 2, 2, 3 | "a triangle plus two latches" | halves (latches 0/1 when the triangle ticks) | yes |
| E6 | 1, 2, 2 | loops 2, 3, 3 | "triangle + triangle" | halves | yes (latch kept from E5) |
| E7 | 1, 2, 3 | loops 2, 3, 4 | "triangle + square"; "quarters 1/4 and 3/4 (period 4) both ways" | square FROZEN when the triangle ticks; quarters only on the 2 of 8 triangle starts 000/111; full talk back: quarters, period 4 | drawing yes; listen quarters only off the clock |
| E8 | 1, 2, 4 | loops 2, 3, 5 | "a triangle plus a pentagon inside one hexagon with a chord"; "listen thirds 1/3 and 2/3", "talk back no clock" | thirds on 3/4 (every pentagon gate); full talk back: no thirds, triangle frozen or halves, joint period 10 | yes |
| closing (affine E8) | 1, 2, 5 | loops 2, 3, 6 | "a closing hexagon shows 1/6 and 5/6" | 1/6, 5/6 (and 1/3, 2/3 on 3/8 of starts) | yes |

Shared-hub reading: E5, E6, E7, E8 and the closing node ALL tick in thirds on 3/4 of starts (the arm of
one becomes a single gate NOR(hub, itself), a loop of 1, coprime to 6). It fails the tower's column.
So the own-copies reading is the one that matches, and it is a choice put in.

E6's talk-back fifths (tower: "fifths 2/5 and 3/5 (periods 10, 5)"): not reproduced by the arm rule with
full talk back. Side probe (one round): two triangles, each one's entry reading one gate of the other:
18 of the 81 ways give 2/5 and 3/5 with periods 5 and 10 (46 of 64 starts), the tower's own periods.
In each of the 18 one cross wire reads the other triangle's entry gate and the other reads the gate just
before the receiving entry (relative offsets (0, 2) or (2, 0)). A lead, not a result.

### C. All one-branch trees (n = 4 to 12 with three arms; n = 5 to 9 with four arms)

Thirds (on 3/4 of starts, from the loop coprime to 6) for arms: (1,2,4) E8; (2,2,4); (1,2,6) E10;
(2,3,4); (2,2,6); (2,4,4); (2,3,6); (1,1,2,4) four arms at n = 9. Start-dependent thirds from a loop of 6:
(1,2,5) affine E8 3/8; (2,2,5) 3/8; (2,3,5) 3/8; (2,4,5) 27/32 (5 and 6 together). No triangle: rule not
defined (D_n, (1,3,3) affine E7, and others). Every count matches the law of B applied loop by loop.
(1) n = 8: only (1,2,4), because (Lean `eight_nodes_E8_alone`) a triangle needs an arm of 2 and a loop
coprime to 6 needs an arm of 4, 6, 10, ...; 2 + 4 leaves 1. (`none_below_eight`: no tree with fewer
nodes, three or four arms.)
(2) E_n ticks in thirds exactly when n - 3 is coprime to 6: E8, E10, E14, E16, ...; partly E9 and E15
(loops 6 and 12). Thirds do not single out 8 in the E series.
(3) Properties checked against the set of finite-type diagrams (1/p + 1/q + 1/r > 1) and against E8
alone: listen thirds share, joint period, the whole listen summary, triangle present, loops pairwise
coprime: none equals either set. E8's listen summary (thirds 3/4, joint period 6, periods 2 on 1/4 and 6
on 3/4) is shared by (2,2,4), (1,2,6), (2,2,6), (2,4,4) in these three numbers only (second read: cycle counts 3 for E8 and (1,2,6), 2 for the others; lead-in 20 ticks for E8, 28 for (1,2,6) and (2,2,6)). The free joint period equals the Coxeter number
only at E8 (30), but it is the arithmetic of free loops (lcm(2, 6, 10)); the coupled listening net of E8
runs at period 6. The entry does not know the inequality (second read: a gate reading all loop gates is on 1/6 at a loop of 5 and never at 7, 11, 13; for (2, 3, r) the inequality is r < 6, the six-tick day): Lean `coprime_same_stream` (the settled entry of a
loop of 5 equals that of 7 or 11). What is true and proven: among the finite-type diagrams only E8's net
has thirds (`finite_type_thirds`): the finite list ends at 5 and 5 is the first length above 1 coprime
to 6.

### D. The hub (gen ring tapped at g, hub ring of H entered at e, gen at 100, every hub start)

Gen 3: nine boxes at H = 5, 7, 11, 13; three at H = 1, 3, 9, 15; two at even H not divisible by 6
(frozen); six at H = 6, 12 (8 and 36 cycles per box: the start is kept). Every odd H: one cycle per box.
Gen 5: nine at H = 3, 7, 9, 11, 13; five at 5, 15; three at 1; even H two, H = 10 eight boxes.
The hub IS the listening net (Lean `hub_entry_zero`): the E8 pentagon fed by the triangle, with the tap
and entry spot free. Nine follows from the law of B (by hand, checked by the counts and in Lean for H = 5
and 3): (i) an odd hub forgets its start, so each (tap, entry) is one cycle; (ii) the three taps give the
stream at phases s, s + 2, s + 4; (iii) when 3 does not divide H the settled stream is on 2 ticks in 6,
not a shift of its own complement (4 in 6), so the parity of a gate's distance from the entry shows,
and distinct entries differ; when 3 divides H every hub gate carries a shifted copy of 111000 whose
shift is (tap phase - 2 e) mod 6: three values, three boxes. Nine boxes iff gcd(H, 6) = 1 and H >= 3:
the same condition as the thirds. One law.

### E. The closed machine

NandLoop holds E8's three loop lengths in one cycle (Lean `oneway_is_listening`; the pentagon is wired as in the arm rule, the latch reads the pentagon's last gate b4, not the triangle): triangle -> pentagon (listening
at a2, as in the arm rule) -> latch (through the valve) -> triangle. NAND valve, all 1024 starts:
600 (proven: TopDown/Floor/NandValve.nand_full_survives) end with the triangle on its six-tick cycle and the latch pinned: every pentagon gate on 1/3 or 2/3
(proven from the pinned state: `closed_pentagon_thirds`); 412 with the triangle on 000/111, latch pinned:
halves; 12 with the latch not pinned, triangle period 2: halves. NOR valve: 945 with the triangle frozen,
79 at period 2: no thirds anywhere. So on every cycle where the closed machine keeps the clock, the
thirds are there; and on every one of those cycles the latch sends 0, the NOR entry's rest value: the
way back is closed but silent. On every cycle with thirds the way back is silent; silence is not enough (the 412 silent cycles run at halves). This is stage 2's silent valve with the loop law added.

## Slips

- After the run, two dashes in my own prediction line (part C) were replaced by commas; no word of a
  prediction changed.
- The run's first lap of the slot count used a stream list too short for L above 26 (fixed before use;
  only L up to 24 is run).
- First Lean drafts: a generalize placed after an unfold (did not catch), a wrong witness for the loop
  of six (the all-zero start), decidability of a five-fold implication (rewritten as bounded
  quantifiers). All fixed before the final check.
- Earlier records, corrected here: BOT-209's "E7 quarters" in the listen column holds only on the two
  triangle starts 000/111; with the triangle ticking the square freezes. BOT-209's "thirds exactly when
  M shares no factor with 6" holds for 'from every ticking start'; multiples of 6 give thirds from some
  starts (the closing hexagon shows thirds on 3/8, not only sixths).

## Limits

- Exhaustive for loops up to 16 beside the triangle; 17 to 24 by the slot count (resting on the proven
  lap law and on the first lap's slots being independent, by hand).
- Trees: one branch node only (degree 3 to 12 nodes, degree 4 to 9 nodes). Trees with two branch nodes
  and paths have no single hub; the rule is not defined for them.
- The wiring choices (own copies, triangle drives, latch listens, NOR entry) are put in. The tower's
  code is not on disk. The hub's box is run 1266's definition (hub states over one joint cycle read
  from the tick where the clock shows 100).
- The two-triangle fifths are one round of a side probe; the tower's E6 talk-back wiring is not known.

## What it is and is not

It is: one law, lap arithmetic of a delay line fed a period-six stream (stage 2's return loop), proven
for every loop length; it gives the listen column, the thirds, the nine boxes of the hub and the thirds
of the closed NandLoop. E8 enters only through its arm lengths 1, 2, 4: a triangle (arm 2) and a loop of
5 (arm 4, the first loop above 1 sharing no factor with 6). Proven arithmetic on top: E8 is the smallest
tree with one branch node whose listening net ticks in thirds, the only one on eight nodes, and the only
finite-type diagram that does. It is not: a property of the gate net tied to E8 beyond the arm lengths;
the entry treats E8's pentagon and E10's loop of seven alike; a gate reading several gates tells them apart only by 5 < 6 (second read), which for (2, 3, r) is the inequality 1/p + 1/q + 1/r > 1.

## The predictions against the counts

- Lead 1 held, with a correction: from E5 to the closing node every drawing comes out; E7's listen
  quarters appear only on the two triangle starts 000/111. E1 to E4 are outside the rule (E4 needs a
  convention).
- Lead 2 held and is now proven for every L; the exact class is "from every ticking start" iff
  gcd(L, 6) = 1; "from some start" iff gcd(L, 6) is 1 or 6.
- Lead 3 held (proven as arithmetic: `eight_nodes_E8_alone`, `E_series`).
- Lead 4 held: the match 30 = 30 is alone among D_n, E6, E7, E8 and is free-loop arithmetic; the
  coupled net runs at 6 and does not know the inequality.
- Lead 5 held: one law (gcd(H, 6) = 1 for nine boxes, the same as for thirds).
- Lead 6 held, and more exactly: NandLoop holds all three of E8's loop lengths (3, 5 and the latch 2, which reads the pentagon, not the triangle) in one
  cycle; on all 600 starts that keep the clock the pentagon sits on thirds (proven from the pinned state).
- Mine held. New, not predicted: two triangles talking can give the tower's E6 fifths (periods 5, 10).
