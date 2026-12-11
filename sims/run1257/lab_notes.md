# Run 1257: how fast must a graph of NOR gates that loses nothing grow?

Probe, one round, ones and zeros only (tick 0, bit 1), whole-number counts, no random numbers.
First reader. Asked for by BOT-118's open point (1), the count.

## Searched first

`scripts/registry.py find` and `scripts/seen.py` with "gate graph growth", "NOR doubling layer",
"lossless NOR wires out", "heat death NAND distinctions" (multi-word: no record holds half of the
words), then "grows", "doubling", "NOR", "heat death" one at a time. Found: BOT-118 (adopted; its
open point (1) says by hand, not checked, that a lossless NOR hands on more wires than it takes in
and that the factor must be counted, here); BOT-061 (our NOR to NAND graph, "2 in 2 out", a lead);
WAL-143 (one kept bit never suffices; no lossless two-wire gate makes NOR; Lean GateHeat);
BOT-062 (the floor's three-wire gate, a fresh tick takes the NOR); BOT-116, BOT-117 (finite boxes give
fractions; an irrational mean needs infinitely many states); WAL-149, WAL-152 (a count that grows,
what fixes how fast: open); BOT-093 (P1); COS-003, COS-004 (beginning, end). Nothing on the map
counts the growth of a gate graph; no earlier run builds one from a single NOR.

## Tested

A. For one gate of two wires in, handing on its NOR and a keep of m wires: all keeps for m = 1, 2
(enumerated), the count of lossless ones; which of them copy a wire; the layer count 3G/2.
B. The growth classes (i) nothing copied, nothing fresh, nothing lost; (ii) our doubling, by each
way of feeding the second input; (iii) the floor's three-wire gate with a fresh tick.
C. The graph from one NOR fed two ticks, for the wirings named in Results, layer by layer.
D. The four starts (the first gate's two inputs free): how many layers can be told apart.
E. P1 against the growth, as a reading, with a computed count of past cones.

## Predicted before (written and saved before the first real run)

The lead's:
1. (A) The least is 3 wires out for 2 in; with nothing copied, nothing fresh and nothing lost the
   graph widens by 3/2 a layer. Forced within that class.
2. (B) A doubling is not what losing nothing gives: it needs a copy of each wire or a fresh tick per
   gate, and where a NOR is fed a wire and its copy it is a NOT and makes no heat. No wiring where the
   doubling is forced.
3. (C) From a single NOR the share of bits does not settle to all alike by itself; it flips from
   layer to layer or keeps a pattern. Least sure.
4. (D) What can be told apart does not grow: the same four cases spread over more wires.

Mine, where I add or differ:
- A. 1-wire keeps: 0 of 16 lossless (already Lean, WAL-143: a recount, cannot fail anew).
  2-wire keeps: 96 of 256 lossless (by hand 4·3·2 on the tick side times 4 on the bit side).
  Some lossless keeps copy no wire (neither input, nor the NOR, nor each other, nor a constant):
  I expect a handful, e.g. (AND, x and not y). Layer count: 3G/2 is whole only for G even; from one
  gate (G = 1) it is never whole, so a strict layering (every wire into exactly one gate of the next
  layer) fails at the first step; in general it lasts at most as many layers as G has factors of 2.
- B. I differ from the lead on "forced": I expect 3/2 to be the LEAST, not forced: a gate may hand on
  4 or more wires and still lose nothing with no wire copied, so 3/2 is forced only with "least
  wires out" put in. I expect (i) and (iii) to be one structure read two ways (a lossless gate of 2 in
  and 3 out is the three-wire bijection with its third input a fresh tick, by hand), so whether (i)
  takes something from outside is a reading, not a fact the count settles. A doubling with nothing
  copied and nothing fresh exists with 4 wires out, chosen, not forced.
- C. Copy doubling (each wire into both inputs of its own NOR): every NOR is a NOT; all wires alike
  from layer 1 on, flipping each layer (by hand). Lossless 3/2 wirings: the share of bits settles,
  not to all alike, somewhere between 1/3 and 1/2 for most keeps; not a flip. Lossy ring doublings
  (NOR and one kept bit, each wire into two gates): many fall into all alike, flipping, which then
  holds for ever (a layer all alike stays all alike under any NOR wiring). No wiring whose end I
  would read as NANDs by nature.
- D. At most four layers can be told apart at any depth, by how it is set up (one history for each of
  four starts): this is not a finding. The only thing D measures is loss: 4 for lossless wirings,
  2 or fewer for the copy and lossy ones from the first NOR on.
- What would count against "grows by design": every lossless wiring needs copies or fresh ticks to
  grow. What would count for it: a class with nothing from outside where growth is forced. I expect:
  growth of at least 3/2 a layer in wires IS forced on a lossless NOR that may hand on wires, but the
  extra wire is exactly a fresh tick named inside the gate, so it is "for" or "against" by reading.

## Results

Run: `.venv/bin/python sims/run1257/run.py` (13 s). All numbers in `results.json`. Tick 0, bit 1;
every count is a whole number; no random numbers. A gate's table gives its out wires for each of the
four inputs. Two passes of the same script: the second added only an analysis section (the
breakdown of the "other" class, the fixed point check), no new wiring.

### A. One gate (computed, enumeration; the least count was already Lean, WAL-143)

- Keep of 1 wire: 0 of 16 lossless (a recount of `one_bit_keep_fails`; could not fail anew).
- Keep of 2 wires: 96 of 256 lossless (= 4·3·2·4 by hand). So 3 wires out for 2 in is the least.
- Keep of 3 wires: 2688 of 4096 lossless.
- Copy-free (no out wire constant, none equal or complementary to an input, none equal or
  complementary to another out wire): 40 of the 96 two-wire keeps (e.g. NOR, AND, x and not y);
  192 of the 2688 three-wire keeps. So a lossless gate needs no copy of a wire. Second read: the 40 rest on calling an input passed on (or its complement) a copy; with copy meaning two out wires equal or complementary, or a constant, all 96 and 960 of 2688 copy nothing, and by the definition used here the floor's gate (x, y, NOR) is not copy-free.
- With the NOR's place among the 3 out wires: 288 gates. Every one of them is a bijection of three
  wires whose third input is a fresh tick (24 ways each). This is by counting (any one-to-one map of
  4 inputs into 8 extends), it could not fail: the lossless 2-in-3-out NOR and the floor's three-wire
  gate with a fresh tick (BOT-062) are one structure, read two ways.
- Layers (by hand, arithmetic): with every out wire into exactly one input, G gates feed 3G/2 gates,
  whole only for G even. A strict layering lasts exactly as many layers as G has factors 2
  (computed for G = 1, 2, 4, 6, 8, 12, 16, 1024: 0, 1, 2, 1, 3, 2, 4, 10). From one gate it fails at
  the first step: 3 wires, one gate, one wire left. No finite start keeps every wire used every
  layer for ever. What the net does with the odd wire is a choice, and it sets the counts (second read: sent to the wall, 1, 1, 1, ... gates for ever; fed a fresh tick, 1, 2, 3, 5, 8, 12, 18, 27, 41): here it is carried on unchanged
  to the end of the next layer (a link with no gate, put in). Gates per layer from one NOR:
  1, 1, 2, 3, 4, 6, 9, 14, 21, 31, 47, 70, 105, ... (ratio to 3/2).

### B. Growth classes (by hand, with the counts of A)

(i) Nothing copied, nothing fresh, nothing lost, every out wire into a later gate: the wires grow by
at least 3/2 a layer. That growth is forced only for a gate that must hand on the plain NOR (its third input a tick); the floor's own gate t <- t xor NOR (norx_twice) fed a wire of the graph is lossless, 3 in 3 out, and does not grow. A copy is itself a fresh tick turned into the copy, so (i), (ii) and (iii) are one count read three ways (second read). The factor 3/2 itself
is NOT forced: 4 out (2688 lossless keeps, 192 copy-free) is also lossless and gives exactly a
doubling (C5, widths 2, 4, 8, 16, ...). 3/2 is forced only with "least wires out" put in. If the
keep goes to the wall instead of on into later gates (WAL-142's "written to the wall"), only the
answer goes on: one wire for two, the graph halves, and from one NOR it stops after one gate.
(ii) our doubling 1, 2, 4, 8 needs 4 wire ends a gate. Ways: a copy of each wire as the second
input (NOR(w, w) = NOT w: no heat, nothing lost after the first gate, but a copy); a fresh tick as
the second input (NOR(w, 0) = NOT w: the same values, and to hand on two wires the NOT must still
copy its answer); a neighbour's wire as the second input (2 out wires a gate, so every wire must
feed two gates: copies; with a 1-bit keep each gate loses, WAL-143); or 4 out wires (lossless,
copy-free possible, chosen over the least 3). No wiring forces the doubling. The "two outputs"
(the answer and the heat) as bits are three wires, not two: the heat must be 2 wires.
(iii) The floor's three-wire gate: wires in = wires out; a layer of G gates needs G new fresh ticks
to feed 3G/2 gates, the same count as (i). By A, (i) and (iii) are the same gate: in (i) the gate
makes the third wire; in (iii) it is fed. Whether that wire is "from outside the graph" is a reading.

### C. The graph from a single NOR fed two ticks (computed)

C1, lossless, least (3 out): all 288 gates x 3 pairing rules (consecutive; halves: wire i with
i + W/2; fold: wire i with W - 1 - i; leftover carried to the end), to about 2e5 wires (about 28
layers). 864 runs. None goes all alike (final bit shares from 0.017 to 0.661); this rests on the odd wire being carried on: sent to the wall, 36 of 576 runs (consecutive, halves) end all alike, flipping, e.g. keep (not x, not y) (second read). 422 settle (last 8
layers within 0.01: a threshold put in), 442 do not by that mark; of these 37 flip with period two,
most move by less than 0.1. Settled values: 1/2 (72), 0.4 (38), 1/3 (31), 1/4 (16), 0.382 (13), and
many others. By rule: consecutive 258 of 288 settle, halves 80, fold 84.
The floor's gate (inputs pass, NOR on the third wire), deep, to 11 958 657 wires, 40 layers:
halves 4567938/11958657, fold 4567536/11958657, both within 3e-5 of (3 - √5)/2 = 0.381966 over the
last 6 layers; consecutive settles at 0.3656 (1/60 below). Reading, by hand: with the paired wires
unlinked, b' = (2b + (1 - b)²)/3, fixed point b² - 3b + 1 = 0, b = (3 - √5)/2, slope 2b/3 ≈ 0.25:
stable. It is the same point as the unstable 0.618 of a -> 1 - a² (tick share a = 0.618, bit share
0.382): the passed-on inputs turn the plain NOR's unstable point into a stable one. Consecutive
pairing pairs wires of one gate (linked), and misses it. Halves and fold pair wires far apart and change with the width; consecutive is the only local pairing here (second read). For this gate a layer is exactly the two start ticks plus every NOR answer made so far (checked at every layer), so the share is also the running mean of the answers in the order made. Local patterns at the deep end: all 4 input
pairs at the gates; 15 of 16 windows of four wires.
C2, copy doubling, and C3, fresh-tick doubling: identical layers: 1, 0000..., all bits, all ticks,
flipping each layer from layer 1 on. All alike at once; no heat after the first gate (all NOTs).
C4, lossy ring doubling (NOR and one kept bit, every wire into two gates on a ring), all 16 one-bit
keeps x 2 places, to 2^21 wires: 8 of 32 are all alike, flipping, from the first gate on: exactly
those whose kept bit on two ticks is 1 (both first outputs are bits). The other 24 never go all
alike; shares (4^k - 1)/(3·4^k) -> 1/3 and others, near 0.357, 0.46, 1/2. Whether a ring goes to "no
distinctions" is settled at the first gate: a layer all alike stays all alike under any wiring where
every gate is alike and no wire is left over; one that is not never becomes so here.
C5, lossless 4 out, consecutive pairing, all 2688 gates, to 2^17 wires: exact doubling;
42 all alike flipping (none copy-free), 1781 settle, 865 do not by the mark. Copy-free: 116 settle,
76 do not; values 1/2, 1/3, 1/4, 0.6, ...
NANDs: no wiring ends in NANDs. With every gate alike (BOT-100) the gate is the same in every layer;
an end read as NANDs needs ticks and bits to swap names (TopDown/Horizon/GateHeat.floor_mirror), which
nothing in the run does. By hand.

### D. Four starts (computed; bounded by 4 by how it is built)

Lossless 3-out, all 864 runs: 4 different layers at layer 15, every run. This follows from
composing one-to-one steps: it measures that nothing is lost, and nothing more. Copy and fresh-tick
doubling: 2 (the first NOR merges three starts; later NOTs lose nothing). Lossy rings at layer 12:
1 (6 of 32), 2 (6), 3 (20). So the widening graph holds no more that can be told apart than its
start: the same four (or fewer) cases spread over more wires. BOT-117: the run visits ever more
states (the width grows without bound), which meets its necessary condition trivially; at every
layer every share is a fraction. The deep pass-through runs suggest a share across one layer near
(3 - √5)/2, which is not a fraction; a finite run cannot show that the limit exists or is that
number. For the floor's gate the layer holds every answer ever made, so it is the running mean of the stream of answers in time as well as a share across one layer (second read); which
number comes out is set by the pairing rule and the keep (0.3820, 0.3656, 1/2, 1/3, ...): a choice.

### E. P1 against the growth (reading, by hand, with a computed past-cone count)

A place as a wire: each holds one tick or one bit; the count per place never grows, only the number
of places. A place as a gate with its past cone (gates behind it, itself included), floor's gate,
layers 0 to 13: consecutive, least n + 1, largest 2n - 1 to 2n + 1 (25 at layer 13); halves and
fold 72 to 92 at layer 13. So the count per place grows with the layer but is not the same at every
place. In the copy tree it is n + 1 at every gate (a chain of NOTs): the same everywhere and growing,
in the one wiring that makes no distinctions. A place as a layer index: same everywhere, grows, by
how layers are built.

## Failed predictions (second read)

- Lead 1, 'exactly 3/2, forced': failed. 3/2 is the most a 3-out gate gives a layer, with every wire read every layer, which cannot hold from one NOR; 4 out doubles; the floor's gate fed its own wires does not grow.
- Lead 2: holds only for a copy or tick into the same gate; a lossless gate with its NOR wire copied to a different gate doubles and keeps all four starts (second read, W3, share near 1/3).
- Lead 3, 'flips or keeps a pattern': mostly failed: 422 of 864 settle to a steady share, 37 flip; 'not all alike' rests on the odd wire carried.
- Lead 4: holds, by construction.

## Slips

- `first_all_alike` in C4's records reads the start (0, 0) as layer 0, so it is 0 for every run and
  means nothing; replaced by a direct look at the first 8 layers (in these notes).
- C3 is not free of copies: the fresh tick is only the second input; the NOT's answer is still copied
  to hand on two wires.
- "Settled" is my mark (last 8 layers within 0.01); the "other" class is mostly slow or small
  wobbles, not a finding about non-settling.

## Limits

- Wirings tried: layered, every gate alike; three pairing rules; the leftover carried to the end of
  the next layer (other leftover rules not tried); the start (0, 0). Depth: about 2e5 wires for the
  scans, 1.2e7 for the floor's gate, 2^21 to 2^23 for rings, 2^17 for 4-out.
- No wiring without layers (gates firing when two wires are ready) was run.
- "Copy" is defined as in A (constant, an input, another out wire, or a complement); other
  definitions would change the copy-free counts.
- The fixed point (3 - √5)/2 is a reading under "unlinked"; not a proof, not a limit shown.

## What it is and is not

It is: a count that a NOR that loses nothing and hands every wire on forces the graph to widen,
by at least 3/2 a layer in wires, with nothing copied; that the 3/2 is the least and not forced;
that the doubling is never forced and in its plain forms (a copy or a fresh tick into the same gate) makes every gate a
NOT and every layer all alike at once; that the extra wire of a lossless NOR can be counted as a fresh tick fed in or a wire made, the same count, read
from inside the gate. It is not: a derivation of the model's gates, a shown limit for any share,
a test of P1, or any physical number.
