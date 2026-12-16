# Run 2719: one arrow: CPT through fusion and passing the bit (BOT-368)

Test-driven physics: the targets come first as tests (tests/machine/test_arrow.py), seen red, then the physics in the
package (machine.plate, additive at the end of the file). No scripts here; the tests are the run.

## Searched first

The coordinator's search (brief, two sets of words, registry.py find and seen.py):

- `arrow of time hand matter`: BOT-368 (the owner's hunch: one direction for the arrow, the hand and the matter sign),
  WAL-213, CRY-058, CRY-262 (the step's one-bit put-ins: the reading bit and the side bit), CRY-567, CRY-858,
  CRY-1207 (an arrow from a record that only gains), BOT-034; headlines HL-50, HL-84.
- `CP violation plate fusion`: CRY-138 (Sakharov; CP), CRY-142 (the arrow of time, w_0 CP flavour T-violation; open),
  CRY-508 (parked: KM/Jarlskog readings), COS-011 (why bodies and not their mirror bodies), CRY-087.
- Coordinator: run 2718 (CRY-NEW-512, tests/machine/test_cpt.py), read whole before writing.

What is new relative to run 2718 (CRY-NEW-512): 2718 found CP exact for every meeting rule and the plate's reversal
Theta = (M, c0, t -> -t) holding on the free hop, turning and light, failing on fusion (not an involution) and passing
the bit (reads the bit just hopped); it stated "T as much as CP" as one expected failure over all plates. Here: the
failure is split per rule with its amounts (on the plate and on the rule itself), and a variant of each rule forced by
Theta is sought.

## The setting (from 2718)

    one tick:  S = M H,   H: (x, alpha, t) -> (x + g(alpha) e_(t mod 4), w alpha, t + 1),   g(alpha) = <w alpha, theta>
    Theta_0:   (x, alpha, t) -> (M x, c alpha, -t),   c = +-c0,  c0 w c0 = w^-1,  w c0 theta = -theta
    Theta_0 H Theta_0 = H^-1 (2718).  With the meeting on the boundary, Theta = Theta_0 M:
    Theta S^-1 Theta^-1 = Theta_0 M H^-1 M M Theta_0 = (Theta_0 M Theta_0) H,   so for an involution M:
    T holds  <=>  Theta_0 M Theta_0 = M  (the meeting is its own reversal).
    CP holds  <=>  (CP) M (CP) = M;   C = -1 is central in W(E8).

## Predictions (by hand, written before any computation of this run)

1. CP breaking is exactly zero on fusion and on passing, and on any rule built from E8's linear algebra (reflections,
   sums, conditions on |<a, v>|, PURE): C = -1 commutes with every element of W(E8) and every condition is even
   in a. So CP violation on the plate needs a rule that tells a from -a beyond W(E8) (the only such table in the
   plate is _SIGN, the charge's sign, used by 'light' for its hidden root).
2. Passing: Theta_0 M_pass Theta_0 = M' with
       c0 theta = -w^-1 theta,  so  <c0 a, theta> = -<a, w^-1 theta> = -<w a, theta> = -g(a)  (the bit about to hop),
       c0 s_theta c0 = s_(w^-1 theta).
   M' reads the bit about to hop and passes in w^-1 theta. Rule-level T defect (share of root pairs on which M and M'
   differ, among those on which either acts): near 1. On the gas: 275 of 400 differ (2718's number; re-measured).
3. Forced passing: a meeting at the boundary that passes a root v between the two, (a, b) -> (s_v a, s_v b) on
   <a, v> = -<b, v> = +-1 (keeps a + b; an involution), with v built from the two bits that meet at the boundary
   (theta: the bit just hopped; w^-1 theta: the bit about to hop), is kept by Theta only if c0 v = +-v. On
   span(theta, w^-1 theta) c0 swaps theta and -w^-1 theta, so the eigenvectors are theta -+ w^-1 theta
   (c0-fixed: theta - w^-1 theta; negated: theta + w^-1 theta). Exactly one is a root if <theta, w^-1 theta> = +-1
   (I cannot say which sign by hand); if it is 0 neither is, and the forced rule would be s_theta s_(w^-1 theta)
   (commuting reflections). Predicted: one root v, the rule "passing at the boundary" reads <a, v> = the sum or
   difference of the bit just hopped and the bit about to hop, and keeps Theta and CP: CPT whole, both kept, 0 differ.
4. Fusion: the fuse conditions (<a, b> = -1, a + b pure) are kept by c0 (PURE goes with the bits' period and sum,
   which c0 keeps, reversing their order), so Theta_0 M_fuse Theta_0 = M_fuse; but M_fuse is not an involution:
   the step forward never splits. Every fusion is a break of T; rule-level defect 1 of fusing meetings.
5. Forced fusion: the only way the meeting becomes its own inverse is that the step forward also splits:
   fuse + split, with split: a fused chronon alone (among those shown) on the pixel of the partner it last fused
   with splits back into the two (the stack of run 2715, threaded by a time-free pointer, not by the tick of fusion,
   which Theta negates). Predicted: Theta holds, CP holds, CPT whole, both kept. Predicted side effect: a fused root
   whose next bit is 0 stays on its partner's pixel and splits at once, so fusions flicker; fusions that move off
   last until the fused one comes back to the partner's pixel.
6. Size (brief, part 3): no variant breaks CP, so there is no CP-breaking rate to set beside the kaon's |epsilon|;
   CP violation (Christenson, Cronin, Fitch, Turlay 1964; the PDG's |epsilon| = 2.229e-3) stays an expected failure
   on every rule, the variants included.
7. BOT-368: with the forced variants the plate has no arrow at all (T and CP both exact); the arrow of today's plate
   lives only in the one-way fusion and in the order of reading in passing, neither tied to CP.

## Results

All in tests/machine/test_arrow.py (10 ok, 3 expected failures, about 2 s). Package: machine.plate, additive at its
end: WINV_THETA, BOUNDARY, BIT_BOTH, pair_rule, conjugate_pair_rule, pair_rule_defect, BothWaysPlate (meets
'pass_both' and 'fuse_both'; the old meets run unchanged through it, tested), reverse_both. No Setting added or read.

Red first: the module failed at import (no BothWaysPlate) before the package code was written.

Per rule (plate: share of chronons that differ after 24 ticks; rule: share of ordered root pairs on which the meeting
and its conjugate differ, among those on which either acts; the rule measure is the sharper: independent of plate,
density and n, and zero exactly when the meeting is its own conjugate, which with the hop's own reversal is the
symmetry of the step):

    rule                       plate T (Theta)   plate CP   plate CPT   rule T   rule CP
    fusion, fusing gas         286/1500          0          286/1500    every fusion (not an involution)
    fusion, hydrogen           2/2               0          2/2
    passing, gas               281/400           0          281/400     1        0
    turning (for comparison)                                            0        0
    fusion both ways           0                 0          0           (involution, c0-equivariant)
    passing at the boundary    0                 0          0           0        0

(2718's "143 of 1500" and "275 of 400" counted differently; here a chronon differs if its pixel, root, hidden root or
being shown differs.)

- Passing: c0 theta = -w^-1 theta, so <c0 a, theta> = -<a, w^-1 theta> = -g(a) and c0 s_theta c0 = s_(w^-1 theta):
  the reversal of "read the bit just hopped, pass in theta" is "read the bit about to hop, pass in w^-1 theta". The two
  act on different pairs and move a root differently where both act: T's rule defect is exactly 1.
- Forced passing: <theta, w^-1 theta> = -1; among x theta + y w^-1 theta (|x|, |y| <= 3) the only roots with
  c0 v = +-v are +-v0, v0 = theta + w^-1 theta, c0 v0 = -v0 (a d-quark root in the labels). <a, v0> = <a, theta> + g(a):
  the two bits that meet at the boundary read together. (a, b) -> (s_v0 a, s_v0 b) on <a, v0> = -<b, v0> = +-1 keeps
  a + b, is an involution, keeps Theta (both signs), CP and CPT. 130 passes in 24 ticks on the gas (125 for 'pass').
- Forced fusion: the meeting must be its own inverse, so the step forward also splits: a fused chronon shown alone on
  the pixel of the partner it last fused with splits back into the two; the stack of fusions is threaded by pointers
  (top, below), not by the tick of fusion (Theta negates it). Keeps Theta, CP and CPT on the fusing gas and hydrogen.
  138 fusions and 60 splits in 24 ticks on the gas; 87 of 218 splits in 60 ticks come one tick after the fusion.
  Hydrogen fuses at tick 1 and splits at tick 2 (the fused root's bit is 0, so it stays on its partner's pixel), then
  the two part and do not meet again in 24 ticks: hydrogen does not stay fused.
- CP: zero on every plate and every rule, the variants included. C = -1 is central in W(E8); every meeting built from
  E8's reflections, sums and conditions even in alpha commutes with it. Expected failure test_target_cp_is_broken
  (Christenson et al. 1964; the PDG's |epsilon| = 2.229e-3, S013EP).
- Size (brief, part 3): no variant breaks CP, so no CP-breaking rate exists to set beside |epsilon|; no comparison made.
- BOT-368: with the forced variants the plate has no arrow at all (T and CP both exact). The arrow of today's plate
  lives only in the one-way fusion and in the order of reading in passing, neither tied to CP. Nature keeps CPT and
  breaks CP and T together; the plate can do the first (the variants), not yet the second: a CP-odd meeting needs a
  choice that tells alpha from -alpha beyond W(E8) (the plate's one such table is the charge's sign, _SIGN, used only
  for light's hidden root).

Predictions: 1 HELD; 2 HELD (exactly 1: not predicted); 3 HELD (the sign, theta + w^-1 theta, was not predicted);
4 HELD; 5 HELD, flicker HELD, hydrogen not staying fused not predicted as such; 6 HELD; 7 HELD.

## Slips

1. The first guard on passing's rule defect asserted 0 < d < 1 (from "near 1"); it is exactly 1; the guard was rewritten
   to the computed fact, the target test (CPT for passing) unchanged.
2. A count in the hydrogen guard's first draft (258 splits) was summed by hand wrong from a scratch print; the test
   computes 218.
3. Amount scratch scripts were run in the scratchpad, not kept (rule 5b).

## Limits

Plate measures on one gas each (fixed seeds, 24 ticks); labels of reading A; no Lean. test_paper: the letter's count
(141 -> 144) and the article's appendix B do not yet list the module arrow; not edited (paper/ not touched).
