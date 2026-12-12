# Run 2312: the nexus: the lens aimed at a point
Tom (12 Dec): "the observer angle looks through the lens at the screen. And the center of focus, like your literal
direction that where you look, you see in focus, and the rest around it is a bit blurry. So I feel there is like a
nexus in the modem, and that is your focal point for your observer angle." Earlier (28 Nov): the projector "need[s] to
aim ... render the particle in the right spot".
Searched: registry find (nexus; focal point; lens aim; fish-eye centre; observer looks at): only CRY-1770 (a "mirror
nexus" across storeys E12..E38, a different thing). Code: modem.lens.fisheye (run 2298) is centred at the origin of
each sub-screen, r^2 = |P_d h|^2; modem.lens.observed_day weighs each standing root h by its fish-eye on the carriers
of d. Run 2311: carriers 2, 3 keep the ring modes, the five-carrier mixes them (it is the ring's carrier).
## The nexus, in code
fisheye_at(h, d, aim): w_d(h) = 4 / (1 + |P_d (h - n_d)|^2 / R_d^2)^2, n_d = P_d of the aim. Aim = a point of E8 (here a
standing root h0: the observer looks at one point of E8), on the ring's carrier only (d = 5) or on all carriers.
## Predictions (before running)
1. Aims related by the tick (h0 -> W^6 h0: same charges, ring places moved by one) give the same masses, and the
   eigenstates move one ring place with the aim.
2. In focus: with the aim at h0 (places {a, b}), the right-handed electron's eigenstates (e sits on one place each)
   localise: at least one has more than half its weight on a or b. Without an aim the lens's eigenstates are spread
   (maximum weight on a place well below 1/2 for most).
3. The masses stay five distinct, none zero; the aim moves them by a fraction, not by orders of magnitude.
## Results (`out.txt`, `check.txt`, `focus.txt`; modem.lens.fisheye_at, modem.lens.aimed; tests/test_modem.py)
Electron table e x L(-1) through the lens (observed_day), standing roots the neutral L, Lbar; the aim n = a standing
root h0 (the observer looks at one point of E8).
- Without an aim (fish-eye at the origin): m = 58.8, 56.8, 55.2, 13.2, 11.3; the eigenstates are spread over the
  ring's places (largest weight on one place 0.36 to 0.55).
- The aim on the ring's carrier (d = 5) only, or on all carriers: the same eigenstates and the masses times one factor
  (about 0.73 for Lbar aims, 3.46 for L aims). Carriers 2 and 3 see every standing root alike from the aim: the focus
  is the ring carrier's alone.
- Prediction 2 HELD in 18 of 20 (fails: Lbar on (1, 4), 0.47; Lbar on (0, 2), 0.50): aimed, an electron state
  sits on an aimed place with weight above 1/2; the sharpest reach 0.97.
- Found (`focus.txt`): WHICH states come into focus depends on what is looked at.
      aim at a neutral L (T3 = +1/2):   the two lightest electron states sit on the two aimed places, 10/10
                                        (signed corners; 9/10 unsigned); the heaviest never does (0/10)
      aim at a neutral Lbar (T3 = -1/2): the heaviest sits on an aimed place 7/10 (signed; 10/10 unsigned); the two
                                        lightest never on them (0/10)
  Looking at a pair of ring places makes the electron light there (or heavy there, through the conjugate aim).
- Prediction 1 FAILED with signed corners (tick-related aims: masses differ by 4 to 6) and HELD exactly with unsigned
  corners (|dm| ~ 1e-14). The cause, checked: W^6 M_h W^-6 equals M_(W^6 h) only up to signs. The sign cocycle
  eps(a, b) is not carried by the tick: the third time (runs 2282, 2295): the tick's lift to the signs is missing.
- Prediction 3 HELD: five distinct masses, none zero, moved by tens of percent.
## What is new and next
- New: the lens has a nexus (fisheye_at, aimed): the focus lives on the ring's carrier only, and the aim decides which
  electron states are light: they sit where the observer looks.
- Next (the gap, now named three times): lift the tick to the signs: find signs eta(a) with
  W E_a = eta(a) E_(W a) an automorphism of E8's algebra, and carry eps with it; then tick-related aims must agree.
