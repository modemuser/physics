# Run 1316: the moving clock of the map's own body (27 Nov)

Brief: the hostile reader's next test after run 1312 (notes/redo-read-f-1312.json): put the walk's body in a
packet with drift v, count its own quantities per net tick, compare with 1, 1 - v, 1 - v^2, sqrt(1 - v^2).
Lean: TopDown/Einstein/LightConeCounts.lean (the counts side).

## Searched first
`registry.py find` (moving clock body root; light-cone counts crossings product interval; drifting packet bounce rate
meeting) and `seen.py` (moving clock walk phase; sin E root group velocity); twice, different words.
Found: EIN-116, EIN-117, EIN-121, EIN-122, EIN-124 (the means of a pair's legs, Lean CoincidenceClock), EIN-125 (the lead:
product kept = squares add), EIN-109, STA-011, BOT-126, BOT-128 (merged into BOT-133: the walk's phase E - k v is
m sqrt(1 - v^2) at second order, run 1260, by hand), WAL-136 (f - b = v, proven), QUA-018 (long wavelengths), EIN-002
(boost put in), EIN-106 (outline), BOD-004 (keeps squares), BOD-005 (a body AT REST bounces once every n ticks; adopted),
BOD-014 (theta = m N, put in), BOD-015 (cos E = cos(D/2) cos nu0, proven), WAL-175/WAL-180 (written meeting 2Re(conj A B)).
No record counts a drifting walk's bounces, flips or meetings per net tick; no record says exactly what a body's own clock
counts for a MOVING body. Run 1260 had the phase only (plane waves, by hand, borrowed E - k v).

## Tested
The step of run 1234 with a constant turn theta: A' = shift +1 of (cA - i sB), B' = shift -1 of (-iA s + cB).
(a) plane-wave eigenvectors (exact, double precision), theta = 0.05, 0.2, 0.5, v = 0 to 0.9 (the wave of that group speed
found by root finding; above cos theta no wave exists: theta = 0.5 stops at v = 0.8776, so v = 0.9 is empty there);
(b) a map of the phase miss over 8 thetas (0.05 to 1.3) x 8 k (0.025 to 1.5);
(c) 2000 random (theta, k) (seed 1316) for exact identities; 2000 more (seed 13161) for the closed form of the meeting;
(d) packets (Gaussian, width w = 80 sites, 300 ticks, 6000 sites, the positive-energy eigenvector at mean k): v = 0.3, 0.6, 0.85.
Per net tick, per quantity: (i) phase rate E - k v; (ii) flipping: the share turned by the coin, s^2 (|A|^2 + |B|^2)/total;
(iii) the meeting 2 Re(conj A B)/total (WAL-175's definition); (iv) f b and 2 sqrt(f b).
Rest value = the same at k = 0 (v = 0): phase theta, flip sin^2 theta, meeting 1, 2 sqrt(f b) = 1, f b = 1/4.

## Predicted before
sims/run1316/predicted.md (saved before the first run). The brief's three predictions P1-P3; mine M1-M5 differ at M1 (2 sqrt(f b)
is exact, not long-wavelength) and M3 (flipping per net tick has no slowing).

## Results
(Plane waves, computed to double precision; the table is in log.txt and results.json.)
1. 2 sqrt(f b) = sqrt(1 - v^2) EXACTLY (hostile read: one line from f + b = 1 and f - b = v, i.e. STA-011's 4 alpha omega = 1 - u^2 with the body's two parts as the shares, already in EIN-125; only the form sin theta / sin E is new), = sin theta / sin E (computed to 1.4e-14 over 2000 random draws; f - b = v to 3e-15).
   By hand (and Lean, LightConeCounts.root_is_sin_ratio): 1 - v^2 = sin^2 theta / sin^2 E from cos E = cos theta cos k. So the
   brief's prediction P1 ("only long wavelength") FAILS; mine (M1) held. It is a share (the part of one net tick's squares that
   is a geometric mean), not a rate that anything counts.
2. Flipping per net tick: sin^2 theta at EVERY v, to all digits, plane waves and packets (0.0025, 0.03947, 0.22985 = sin^2 of
   0.05, 0.2, 0.5). Ratio to rest 1 exactly: no slowing at all in net ticks. P3 (flipping carries the root) FAILS; M3 held.
   The coin turns theta a net tick whatever the drift (by construction, hostile read: it turns the share sin^2 theta of whatever it is handed); a count of the turns per net tick is the SUM kind (no slowing).
3. Phase rate E - k v: ratio to rest = root to 1e-4 at theta = 0.05 for all v up to 0.8 (0.9: 0.4351 against 0.4359), but the miss
   grows with k: theta = 0.5: 0.5458 against root 0.6000 at v = 0.8 (k = 0.816), -9% at k = 0.8. The map of
   rel. miss = phase/(theta root) - 1 is almost a function of k alone: -0.0001 (k = 0.025), -0.0004 (0.05), -0.0016 (0.1), -0.0065
   (0.2), -0.025 (0.4), -0.094..-0.087 (0.8; theta 0.05 to 0.5), -0.17 (1.2), -0.21..-0.14 (1.5; theta 0.05 to 1.0), falling by 4 for a
   doubling of k at small k (about -0.16 k^2 at small theta), with a weaker theta dependence (at k = 0.8 from -0.094 at theta = 0.05 to -0.038
   at theta = 1.3: -0.0376). The reader's miss at m = 0.5, k = 0.8 (0.2765 against 0.3029, -8.7%) is reproduced: -0.0873.
   Against m(1 - v^2): misses +0.1 to +14 (it is the wrong power). Against sin theta times root: also not exact. No closed form found
   (not looked for beyond these). So the phase carries the root at long wavelength only; the miss is O(k^2), by computation.
4. Meeting 2 Re(conj A B): ratio to rest = root x cos k. Closed form, computed to 8e-15 (2000 draws): meeting = cos k sin theta / sin E,
   and the imaginary part (the other half of 2 conj A B) = sin k sin theta / sin E; so |2 conj A B| = 2 sqrt(f b) = root and the
   relative phase of the two light-like parts is exactly k. The miss meet/root - 1 = cos k - 1 does NOT depend on theta (flat
   across theta in the miss map: -0.0003, -0.0012, -0.0050, -0.0199, -0.0789, -0.3033, -0.6376, -0.9293 for k = 0.025 ... 1.5).
   Same before the coin, after it and after the shift (computed, three cases). So the meeting carries the root only at long wavelength
   (k^2/2), and the factor cos k is exact by hand from the eigenvector (hostile read: real part of conj(a) b is |a|^2 sin(E - k)/sin theta, and sin^2(E - k) = cos^2 k (1 + cos^2 theta - 2 cos theta cos(k - E)) with cos E = cos theta cos k); it depends on pairing A and B at the same place: pairing B one place over moves the relative phase by k, so cos k is a convention of which amounts meet (a reading); the size |2 conj A B| is the root at every k.
5. f b: ratio to rest = 1 - v^2 exactly (since 4 f b = 1 - v^2): the product of the two parts' squares carries 1 - v^2 (the product,
   not the root), the root is its square root. Computed to the table's digits.
6. Packets (computed): v_meas within 3e-3 of v_exact for theta = 0.05 (momentum spread 1/(2w) = 0.006 is a third of k = 0.016: the
   packet is not at a single k; the law must be averaged over the momenta), within 1e-4 for theta = 0.5. meeting_meas against
   meeting_exact: 0.94338 / 0.95382, 0.79726 / 0.79944, 0.52607 / 0.52506 (theta = 0.05), 0.95133 / 0.95200, ... 0.49787 / 0.49781
   (theta = 0.2), 0.93963 / 0.93976, 0.72974 / 0.72977, 0.24875 / 0.24874 (theta = 0.5). Phase rate measured against exact:
   0.04846 / 0.04769 (theta = 0.05, k = 0.016), 0.19086 / 0.19066, ..., 0.47485 / 0.47478, 0.38937 / 0.38931, 0.22638 / 0.22636. Flip
   per tick 0.0025, 0.03947, 0.22985 exactly.
7. The counts side (Lean, LightConeCounts, no sorry, checked with -DautoImplicit=false): for any path of whole steps in any order,
   crossings with the two streams are rho (t - x), rho' (t + x) (times the densities); the product is rho_R rho_L (t^2 - x^2) =
   rho_R rho_L 4 l r; it depends on the path only through (t, x), is the same under reordering, has the same ratio between two paths
   for any two pairs of densities, is kept by (k rho_R, rho_L / k), and over net ticks is 1 - (x/t)^2; the SUM with equal densities is
   2 rho t (no slowing). Also 1 - v^2 = sin^2 theta / sin^2 E on the walk (Lean).

## Answer to the brief's (3)
Is "a body's own clock" defined by any adopted record? No. BOD-005 (adopted) is a body at rest bouncing once every n ticks; it
says nothing of a moving body. BOD-014 (put in) gives the angle theta = m N with N the local clock of the place (the field's clock,
the quotient alpha/omega), not a drift's. BOD-010 reads the angle in local ticks. Applied to the drifting walk, the one thing the
definitions fix, the turn per tick, is sin^2 theta per NET tick at every v: no slowing, the "sum" kind. The root appears only in (a) the
phase accumulated along the path (E - k v, borrowed as 'the phase along a path'; long wavelength), (b) the coherent meeting of the two
parts times cos k (long wavelength), (c) exactly in 2 sqrt(f b) = sin theta / sin E, which is a share and not a rate. So the moving clock of
a body is NOT one Lean box away from the adopted definitions: they give no slowing. It is one box away only if a body's own clock is
DEFINED as the phase along its path E - k dE/dk (or its meeting). The box then is: for cos E = cos theta cos k, v = dE/dk, E - k v =
theta sqrt(1 - v^2) (1 + O(k^2)) with the O(k^2) written out (and an inequality: meeting <= 2 sqrt(f b)); the exact statement is that it
does NOT equal theta sqrt(1 - v^2) beyond long wavelength. Why a body of gates counts the product and not the sum is still not shown.

## Slips
- First script line `from scipy.optimize import brentq if False else None` was nonsense; replaced before any run.
- The cos k closed form was found after seeing that the miss was flat in theta (not predicted); added as a second part and a second seed.

## Limits
Plane waves exact; packets only 9 (theta, v) cases, one width (80), one run each (a packet with narrow k spread at theta = 0.05 is off in
the third digit; not repeated: the law averaged over momenta is not computed). Positive-energy branch, constant theta (no field). The
phase rate E - k v is the textbook phase along a path (borrowed, by hand, as in BOT-133). No closed form of the phase miss. Packets hold
v < cos theta only. "Own clock" as flip/meeting/phase is the reader's choice among candidates: no gate counts any of them.

## What it is and is not
It is: a measured table of four quantities of the map's own walk against 1, 1 - v, 1 - v^2, sqrt(1 - v^2); two exact identities
(2 sqrt(f b) = sin theta / sin E; meeting = cos k sin theta / sin E); the finding that the turns per net tick do not slow; and Lean for
the counts. It is not a derivation of a moving clock, and not a bridge from gates to the root.
