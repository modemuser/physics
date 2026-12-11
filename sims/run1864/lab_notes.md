# Run 1864: are the shares of the gravity half the shares of the turn's bit? (exploration, a guide)

Date 4 Dec 2026. Exact arithmetic (fractions) on E8's 240 roots; no Lean, no registry change.

## Searched first
`registry.py find` and `seen.py` for "share of empty ticks ring", "signed bit share", "alpha omega gain", "126 114":
0 records and 0 lines for each (nothing on the shares of the gain per ring). Read: sims/run1859/run.py (ring set-up),
sims/batch9/lib_batch9.py (W, H0, g8, RA, RB), sims/run1842 header, CRY-1022, CRY-1057, CRY-1092, spine/schwarzschild.md,
spine/crowd-temperature.md. The gain used is g(a) = <W a, theta> (CRY-1057: T_j a = W a + g(a) n_j).

## What is tested and why
Gravity half (assumed): N = alpha/omega, ruler (2 omega)^2, 1/T = ln(alpha/omega), nothing present = shares 1/2, 1/2.
Turn half: a root's tick is empty (g = 0) or carries a bit (g != 0). If the two halves are one, the shares of the gain
should be the gravity shares. Guide only, not a result.

## Predictions (written before the first run)
User's: (U1) speed per tick |f|/30 is exactly the net share omega_+ - omega_-; (U2) overall shares not exactly even (126/240, 114/240)
but exactly even under one natural weighting; (U3) no ring at (1/3, 2/3).
Mine: (M1) U1 holds as net signed bit sum_g / L, with the two +-2 roots counted twice; with plain tick counts omega_+ - omega_- it fails on
the ring(s) holding the +-2 roots. (M2) The weighting that works is by g^2: sum g^2 = 120 = 60 <theta,theta> (a Dynkin-index identity), so
mean g^2 = 1/2 exactly; |g| weights (116) do not give 1/2; the Cartan 8 does not mend it. (M3) 126 = roots of E7 = theta-perp, 114 = the
tower's last slab (roots off E7): so the unevenness is E7 against its complement, i.e. a fact of the diagram, not of the tick.
(M4) By counts alone some ring will have omega = 1/3 or 2/3 (rings of length 3, 6, 15, 30), so U3 probably fails; whether it is a mechanism is another matter.
(M5) The ring shares are not a function of |f|. (M6) Total excess over a generation is not zero. (M7) The four ticks of E12 and the eight of E16
with closing root theta have the same gain, hence identical shares; gamma' and H0 give other per-ring shares, but the totals 126/114 stay.
Excess u_R = 2 omega_R - 1 over all 240 roots is -12/240 per root.

## Results (exact; out.txt, results.json; run.py)
Set-up checks: W has 23 rings of lengths 2, 3x2, 5x6, 6x2, 10x4, 15x6, 30x2; g = <W a, theta> has multiplicities 1, 56, 126, 56, 1;
over a day sum g = -f on every ring and A + B = -f (A, B as run 1859). Per day of 30 a ring of length L has 30 alpha_R empty and 30 omega_R bit-carrying
ticks (L divides 30, so a turn of the ring and a day have the same shares). Table of the 23 rings is in out.txt.

(alpha, omega) by ring (reading A kinds): W 0,1 | gluon 1/3, 2/3 (two rings) | e-bar, e^c 4/5, 1/5 | singlet 3/5, 2/5 (four rings) |
X 1/2, 1/2 | L, Lbar 1/2, 1/2 | u^c, ubar 3/5, 2/5 | d^c, dbar 8/15, 7/15 | Q, Qbar 7/15, 8/15 (the two 30-rings).
Over all 240: 126 empty, 114 carrying, omega = 19/40, alpha/omega = 21/19, 1/T = ln(21/19) = 0.1001; sum|g| = 116, sum g^2 = 120, sum g = 0.
126 = the roots orthogonal to theta = E7 (checked: 126), 114 = the rest, the tower's last slab; so the 12 is E7 against its complement.

1. Net speed. Exact: per tick, sum g / L = -f/30 on every ring, i.e. speed |f|/30 = |omega_+^w - omega_-^w| where a +-2 root counts twice
(w = weighted). With plain ticks (omega_+ - omega_-) it fails on rings 6 and 7 (L = 30: net 1/30 against 0).
Speed is a function of (omega_+, omega_-) but not of (alpha, omega): (3/5, 2/5) holds |f| = 0 and 4; (1/2, 1/2) holds |f| = 3 and 5.
omega is not a function of |f| (|f| = 0 has omega 1, 2/3, 2/5). (A, B) is not a function of the shares either (9 rings have A != B, not simply tied).
2. Rings with the gravity shares. The two gluon rings (length 3, f = 0, g = (-1, 0, +1) in some order) have (alpha, omega) = (1/3, 2/3): alpha/omega = 1/2,
(2 omega)^2 = 16/9, alpha*omega = 2/9 (the angle's rate), u = 1/3, 1/T = -ln 2. Some mechanism: three roots of a ring sum to 0, so sum g = 0,
and with |g| <= 1 off the singular +-2 pair the only non-trivial triple is (1, 0, -1); that the colour ring is not orthogonal to theta is the content.
No ring has omega = 1/3 (so none at e^{-1/T} = 1/2). Six rings (X, L, Lbar) sit at (1/2, 1/2), the gravity vacuum, with net speed 1/6 or 1/10.
Not found: 3/8, 7/30 as shares or products on any ring (|f|/30 = 7/30 never occurs: |f| <= 6; 1/30 and 1/5 do). alpha*omega = 2/9 only on the gluon rings.
Lead (number match, only the mechanism above): the gluon colour ring is the angle's 2/9.
3. Other bits. The four ticks of E12 and the eight of E16 with closing root theta have this same g, hence these same shares (one link receives the bit per tick).
Closing root gamma' (E16) and the hub-less turn H0 with alpha_2: same totals 126/114, sum g^2 = 120, but every ring is all-empty or all-carrying
(alpha, omega) = (1, 0) on 12 rings (lengths 3, 3, 5x6, 15x6) and (0, 1) on 11 (2, 6x2, 10x4, 30x2), net zero: the gain is -2 T_3 on W's rings
(240/240 checked), so it carries the weak isospin: a ring carries bits exactly when it is a weak multiplet. The multiset of (L, omega) is the same for
gamma'/W and H0/alpha_2 (g8 carries one to the other, 240/240), different from theta/W.
4. Excess u_R = 2 omega_R - 1. Excess rings: W (u = 1), gluon (1/3), Q, Qbar (1/15). At zero: X, L, Lbar. Deficit: d^c (-1/15), u^c, ubar, singlet (-1/5), e^c (-3/5).
Not a function of |f| or of Y^2 (kinds with Y = 0 have u = 1/3 and -1/5); correlation with f^2 is -0.54 (nothing exact found). Not tested: colour and weak Casimirs.
Sum over a full sixteen in reading A (all 20 sixteens): ring excess = -6/5 every time (Q 2/5, u^c -3/5, d^c -1/5, L 0, e^c -3/5, nu^c -1/5);
own-tick excess (+1/-1) varies (-4, 0, 6) with sum g -10, -2, 4. All 120 matter roots: -10; whole E8: -12 (own = ring, as it must be);
so the gauge/antimatter half sits at -2. Reading B: eight copies of 16 give ring excess -4/3 (copies +-1, +-4) or -4/15 (copies +-2, +-3), total -32/5.
Not zero anywhere; the total over E8 is -12/240 = -1/20 per root. Excess is a deficit of bits for matter overall.
Weightings: plain, |g| (116), g^2 (120), each with the Cartan 8 as bit, empty or 4+4: none gives bit = empty (closest: |g| + Cartan as bit, 124 against 126;
g^2 + Cartan as bit 128 against 126). What is exactly 1/2 is the mean of g^2 per root (120/240), a Dynkin-index identity sum_a <a,v>^2 = 60 <v,v> with <theta,theta> = 2
(the same identity gives 1800 for b_A); 120 is also E9's sum of squared marks: a match of numbers, no mechanism found beyond both being 4 x 30. It is a second moment, not a share.
5. Temperature. 1/T = ln(alpha/omega): positive on 12 rings, negative on 4 (W aside: alpha = 0), zero on 6, undefined on the W ring (alpha = 0). None at omega = 1/3.

## Predictions scored
- U1 (speed = net share omega_+ - omega_-): holds only as the weighted net (+-2 counted twice); plain shares fail on the two 30-rings. Partly failed.
- U2 (not even; even under one natural weighting): not even confirmed; NO weighting tried makes it even. Second half failed within what was tried
  (plain, |g|, g^2, Cartan 8 as bit/empty/4+4; E9 levels and the lifted tick's 112 not tested separately).
- U3 (no ring at 1/3, 2/3): FAILED: the two gluon rings are at (1/3, 2/3).
- M1 held. M2 half failed: g^2 gives mean 1/2 but not the bit/empty balance (120 against 126). M3 held. M4 held for 2/3, not for 1/3.
- M5 held. M6 held (-6/5 per sixteen). M7 held in totals; I did not predict the all-or-nothing form of gamma' rings.

## Slips and limits
- A ring's (A, B) depend on where the day starts (parity); I used the run 1859 start. Rings are not distinguished by name beyond index, except through the labels.
- Shares are taken at the ring level (the average over the ring's roots), the root's own tick is a single 0/1. The 'bit' here is g != 0; a +-2 tick is one tick with two bits.
- Not tested: the E9 levels as weights; the lifted tick's 112 odd states; Casimirs; any dynamics linking these shares to a metric. The gravity half's shares are those of an
  excess around a body, a different object; this run only asks whether the tick's counts look like them. Nothing here is a result; leads only.
