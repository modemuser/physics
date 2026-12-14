# Run 2438: the crossing root as a chronon in flight

**Searched first.** CRY-NEW-230 (run 2437: under the balanced order motion in space comes back only from hand-overs,
as kicks -+x_r[t, Y); the instant seesaw binds the deuteron as a breathing pair but merges positrons; range one
block); CRY-NEW-226 (lead: the crossing root must travel as a chronon of its own); CRY-NEW-229 (the balanced order).

**The rule (Places(carriers=True); World.emit, World._absorb; bus NearFrame).** After a tick's moves and meetings,
for two live places P, Q within one level-K block: if r = S_P - S_Q is a root, a chronon a of P has <a, r> = 1 and
some chronon of Q has <b, r> = -1, then a -> a - r and r is born as a chronon of its own (tag 'carrier') with a place
at P's point. It moves by its own bits like any place. Where it lands on another place they merge (the existing rule)
and the machine absorbs it: the first non-carrier b there with <b, r> = -1 becomes b + r and the carrier ends. A
carrier does not emit; a place emits at most once a tick. Undone exactly. No new number.

**By hand.** The carriers here are the W (p, n), ring roots (like charges) and gluons: f = 0, so over a year a lone
carrier returns to its start in space and in time; within the year it swings by at most 2 (W) or 4 (ring) in space
(run 2437's kicks). So its reach is its swing: a few steps, not a long range. A carrier that lands on nothing that can
take it is lost to P until it returns to P's point, if P has not moved on in time (P moves along time by its f).

**Predicted.**
1. Deuteron: emissions and absorptions both; the pair held at least as in run 2437 (merged 144 or more of 432).
2. Two positrons: carriers sometimes absorbed by the other positron, sometimes by none: a recoil without a partner.
   Whether they part: undecided; the swing is short.
3. Hydrogen: no emission (p - e not a root).
4. Running back exact.

**Results (probe.py; ten years; level 1; exact; the rule kept as carriers.patch, not in the package).**
| | without carriers | with carriers |
|---|---|---|
| deuteron (432): merged | 72 | 36 |
| deuteron: the rest, mean / largest distance in space | 1.09 / 1.41 | 1.42 / 2.0 |
| deuteron: emitted / absorbed / in flight at the end | 0 | 474660 / 474264 / 396 |
| e+ e+ (360): merged | 80 | 26 |
| e+ e+: the rest, mean / largest | 1.41 / 1.41 | 1.43 / 2.0 |
| e+ e+: emitted / absorbed / in flight | 0 | 287328 / 287088 / 240 |
| hydrogen (108) | unchanged | unchanged (no emission) |
The same every year from the first: a steady state. A carrier's largest distance from its sender: 0.87 (deuteron),
1.73 (positrons). Running back exact (6 chronons, no events, the start).

**Predictions.** 1 partly: held, but merged 36, fewer than without (predicted 144 or more). 2: carriers absorbed by
the partner almost always (a carrier lost is rare: in flight at the end, about one a case); the positrons do not part.
3 and 4 held.

**Reading.** A pair that can exchange does so about once a tick and keeps one carrier between them; the exchange
stops them from landing on one point (merges fall by half for the deuteron, by two thirds for positrons) and holds
them at about one and a half steps: a hard core with a hold, the same for nucleons and like charges. Nothing tells
them apart, and the reach is the carrier's swing, under two steps.

**Verdict.** Thrown out (positrons held as nucleons are). Kept: carriers in flight give a steady exchange and a
distance of closest approach. What is missing is range and the sign: a carrier whose day sum is zero returns each
year; nothing in this rule sends one far.
