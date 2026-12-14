# Run 2427: exchange as a chronon; does a QQQ proton hold on E12's tick?

**Searched first.** CRY-NEW-219 (run 2426: a QQQ proton parts on E12's tick, up-types (-8, 7, -8, 7) a period, the
down-type (7, -8, 7, -8)); run 2425 (emission of theta withdrawn: theta is a Qbar); seesaws.w() (isospin is one seesaw);
the fuse meeting (CRY-973). Checked today: colour goes round the proton's triangle on every tick (a 3-cycle, period 3);
the quarks share Y and differ in T3; q_u + w = q_d and q_d - w = q_u with <q, +-w> = -1, colour kept.

**The rule (machine.world, `exchange`, off unless given).** The world is given exchange roots X (here +-w, in the
tick-0 frame). Each tick: hop, then meetings, then emission:
- emission: a chronon a with <a, x> = 1 for an x of X (now-frame) splits, a = (a - x) + x, <a - x, x> = -1 (the reverse
  of the fuse meeting); a keeps its id as a - x, x is a new chronon at the same place. Exchange chronons do not emit.
  No condition of when: whenever the structure allows (nothing else is forced).
- absorption: two alone at one place, one an exchange chronon, <a, b> = -1: the other takes the sum.
- annihilation as before (w and -w annihilate). Every step undone exactly.

**Tested.** The QQQ proton of run 2426 sent to one place, a year: the spread of the three quarks' places; the number of
exchange chronons alive, emitted, absorbed; total root and total displacement kept; unstep exact.

**Predictions.** Each quark flips u <-> d every tick (it can always emit), so each alternates T3 tick by tick; its drift
changes, how is not predicted. The emitted w's move off on their own bits and rarely land on a quark: absorptions rare,
the count of w's grows by about three a tick. Prediction: the quarks still part (more slowly or not), and w's stream
away. If the spread grows as without exchange, the idea fails in this form.

**Results (probe.py, probe2.py; exact; the world's exchange code kept as exchange.patch, not in the package).**
- Without exchange the QQQ proton's quark spread grows 10, 15, 30 at a day, two days, a year.
- With +-w every quark emits every tick: spread 3, 1, 1 (a day, two, a year) and 1 after five years: the triple holds,
  at rest in space (centre (-79.7, -79.7, -79.7, -80) after five years: equal on the four links, time only).
- But it is no longer a proton: from tick 3 the three quarks carry one charge together, ddd, uuu, ddd, ... flipping each
  tick (the triple's charge -1, +2); the quarks' sum is not the proton root; 1799 w's alive after five years (900 +w,
  899 -w), streaming out to distance 230 (median 115); one absorption in five years.
- Total root kept; unstep exact.

**Predictions.** 'The quarks still part': FAILED (they hold). 'w's stream away, absorption rare, about three a tick':
held. Not predicted: the quarks lock to one T3 and flip together.

**Verdict.** As a proton, the idea fails: the triple holds only by becoming uuu/ddd and radiating W's for ever.
Thrown out of the package. What it shows: three quarks with one T3 move as one body, at rest in space; it is the
difference in T3 (the clock of two) that the modem turns into parting.
