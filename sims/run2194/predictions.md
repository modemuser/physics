# run2194: predictions (written before any computation of this run)

Read first: run 2191 (lab_notes, predictions, run.py, analyse.py, out.txt, draft_record), run 2187 (run.py, the solver
used here read-only), records CRY-1974, CRY-1978, CRY-1983, CRY-1984. Searched: `registry.py find` "Woods-Saxon"
(only CRY-493, a parked Lean target archive), "magic", "spin-orbit", "short well" (CRY-1868, CRY-1883 the closure
series as counts on E8; CRY-1974, CRY-1983, CRY-1984); `seen.py` "Woods-Saxon", "short well magic", "spin-orbit shells"
(nothing beyond these). No run on file binds the walk with a short-range well.

## Question

Run 2191: with the net's 1/r kernel, scalar S plus vector V at fixed 1s depth gave the nuclear sign of the spin-orbit
split, growing to 0.76 of the shell spacing at r_v = g_v/g_s = 0.9, but the shells were hydrogen's (2, 10, 28) and the
1f7/2 fell into n = 3. Here the kernel is replaced by a SHORT-RANGE well (a put-in):

    H = P [ (w(q) - m) - g_s f(r) X + g_v f(r) ] P ,   f(r) = 1 / (1 + exp((r - R)/d)) ,   g_v = r_v g_s ,
    depth at the centre held fixed:  (g_s - g_v) f(0) = D   =>   g_s = D / ((1 - r_v) f(0))

(2187's no-pair Hamiltonian on the positive-energy spin-1/2 bands, cut |q| < qc in the Gamma valley; X the step's
mass matrix; r in the net's coordinate units, cube side 2, link sqrt3; the walker's mass M = tan m = 1 in these units,
m = pi/4.)

## Choices (made before running, by hand)

- Shape: R = 24, d = 2.4 (R/d = 10, as in nuclei: 6.5 fm / 0.65 fm), in coordinate units. Reason: the brief's R ~ 5-8
  with M = 1 would need D ~ 0.6 M to bind the 1g, and the 1g's momentum (~ 8.2/R) would sit at the cut 1.1. With
  R M = 24, d M = 2.4 the well is nuclear in shape and size relative to the walker's Compton length (nuclei:
  R M ~ 25 to 30, d M ~ 3).
- Depth D near 0.06 to 0.10 (D/M; nuclei 0.053), fixed by one pilot at r_v = 0.9 so that the 1g9/2 is bound
  (E < 0 with margin); the pilot looks only at whether the 1g9/2 is bound, not at the gaps.
- Box L = 96 (half-width 48, twice R), cut qc = 0.8 (the 1g's momentum ~ 0.33, the surface's ~ 1/(pi d) ~ 0.13; the
  well's Fourier transform at 1.6 is ~ e^-12). Check: one setting at L = 80 and 112 (or 128 if memory allows), and at
  qc = 1.1.
- Second shape: the net's kernel screened, f_Y(r) = pi K(r) exp(-mu r) (-> e^{-mu r}/r), mu = 1/8, coupling set so the
  1s energy matches the Woods-Saxon run at r_v = 0, then the same (g_s - g_v) at r_v = 0.9.
- Gaps: by (l, j) groups (2j + 1 states each, cubic splits merged), counted per kind (B's multiplicity, A4's halved).
  A gap is reported when E_min(next group) - E_max(this group) exceeds 1.5 times the mean spacing between consecutive
  group centroids over the bound range; all such gaps listed with their cumulative count, plus the ranked top six.

## Predictions

1. Q1, r_v = 0 (scalar alone, small spin-orbit). The groups come in the Woods-Saxon order 1s; 1p; 1d, 2s; 1f, 2p; 1g,
   2d, 3s. Gaps at 2, 8, 20: 90 per cent. At R/d = 10 the well is closer to a square well than to the oscillator, so
   I expect a gap at 18 (1d below 2s) and at 34 (1f below 2p) as well, the 34 gap comparable to or larger than the 40
   gap (square well: x^2 = 48.8, 59.7, 67.0 for 1f, 2p, 1g); "2, 8, 20, 40 are the four largest": 40 per cent.
   The p split at r_v = 0 below 0.05 of the shell spacing.
2. BINDING. At fixed V + S the levels rise with r_v (the free spinors' attraction g_s (M/E - r_v) falls with momentum,
   CRY-1983): the 1s moves up by 10 to 40 per cent of its binding at r_v = 0.9. 1g9/2 bound at 0.9 only because the
   depth is chosen for it.
3. Q3, the size. Delta_l = E(l, j = l - 1/2) - E(l, j = l + 1/2) > 0 (nuclear order) for every l and every r_v: 95 per
   cent. Delta_l grows with r_v by more than 2191's p split did at fixed depth (factor 5.6 at 0.9), since the
   short well holds the states in: factor 8 to 19 at 0.9 over r_v = 0 (60 per cent). Delta_f / spacing at r_v = 0.9 between
   0.3 and 1.0 (centre 0.5); at 0.8 about half of that; at 0.5 under 0.15. Delta_l/(2l+1) roughly constant in l at
   fixed r_v (the surface term), so Delta_g > Delta_f > Delta_d > Delta_p.
4. Q2, the gaps. At r_v = 0.8 and 0.9 the 1f7/2 separates from the N = 3 shell: a gap at 28 is reported at 0.9
   (80 per cent) and at 0.8 (60 per cent). The 1g9/2 drops toward N = 3: a gap at 50 at 0.9 (55 per cent; it needs
   Delta_g * 5/9 larger than the distance from the 1g to the 2d at r_v = 0 minus something, and the 1g9/2 bound). The 40
   gap shrinks as the 1g9/2 comes down. 2, 8, 20 survive at every r_v (80 per cent; at 0.9 the 1d5/2 and 2s1/2 still
   below 20). Textbook expectation at the largest split: 2, 8, 20, 28, 50 (with 14 and 32, 38 as smaller sub-shell gaps).
5. WALK vs CONTROL. A4's groups and gaps the same as B's; splits within 10 per cent (2191: 2.5 to 8).
6. BOX and CUT. Group centroids move by under 1e-3 relative between L = 96 and the larger box, except levels within
   0.005 of threshold; splits by under 5 per cent between qc = 0.8 and 1.1 (the well is smooth: unlike 2191, the
   short-distance 1/r core is absent).
7. YUKAWA (mu = 1/8, the net's kernel screened). Its 1/r core puts the 2s lower than in Woods-Saxon (toward the
   hydrogen order of 2191): at r_v = 0 the gap at 20 weaker or absent and 2s at or below the 1d (55 per cent); at
   r_v = 0.9 a gap at 28 less likely than with Woods-Saxon.
