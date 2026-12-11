# Run 1896: does the walk create pairs while a clock falls, and does it stop? (batch 19, seed 3)

Searched first: registry find (Bogoliubov, particle creation, negative frequency, vacuum, Unruh), seen.py (Hawking radiation).
Earlier records: CRY-113, CRY-176, CRY-445/446/447 (parked, old top-down Unruh/Bogoliubov showcase: the Rindler KMS
period 2 pi/a and a Planck spectrum as Lean statements about a prescribed boost orbit; no walk, no time-dependent clock),
CRY-153 (open: E8 r + (-r) CAR Fock pair algebra, 864-site vertex: the only pair algebra on the books; not used here),
CRY-1205 (fall in the place-dependent step), CRY-1258, CRY-1233, CRY-791 (surface gravity 1/4M), CRY-1264 (turn back).
Nothing found that puts the walk's own bands in a falling clock and counts created quanta.

## Predictions (written before any run; the coordinator's P1-P4 plus mine)
P1 zero creation for a static clock (to rounding).
P2 creation while the clock falls, spectrum close to Fermi factor at T = kappa/(2 pi) mid-band, departures at the edges.
P3 flux stops within a few 1/kappa after the clock is held; total proportional to ln B.
P4 solar mass: negligible; Planck mass: of the order of its own mass (by hand).
Mine: P5 T = kappa/(2 pi) = 0.008 (kappa 0.05) is below the ring's mode spacing 2 pi/256 = 0.0245, so it cannot be resolved
at kappa in 0.01-0.1; I expect only the shape at large kappa (0.3, 0.6) to be testable, and I expect NO clean Fermi factor
there, because a bump that falls everywhere at once is not a horizon (no ray with the exponential map).
P6 creation is mostly non-adiabatic at the start of the fall and at the switch; the held clock gives a constant count.
P7 setting the centre to exactly 0 changes the count only by the step's sudden change (one place), small.
Stated limits: 1D ring (periodic), n=256 places, prescribed bump clock N(y,t) = 1-(1-Nc(t)) exp(-(d/20)^4), Dirac sea PUT IN.
m=0 replaced by m=0.02 (W has a double zero at k=0 for m=0; the filled lowest n levels are then ambiguous).

## Method (rule stepped in time; whole system 2n = 512, n = 256, ring)
Step V_t = exp(-i H(t)), H = {N(y,t), W}/2 (run 1889's rule), N = 1-(1-Nc) exp(-(d/20)^4), ln Nc quantised to 0.05.
Vacuum = lowest n levels of W (Dirac sea PUT IN; CRY-153 is the only pair algebra on the books, not used).
n_inst = ||P_+^{H(t)} Psi||^2 (non-adiabatic mixing, includes local dressing); Q_D = ||Pi_{d>D} P_+^{free} Psi||^2 (free positive-band
quanta beyond D places), minus the same for the instantaneous vacuum of H(t) ('net'; static dressing alone gives 1e-3 to 7e-3 at m=0.02).
Branches at t_fill = ln(B-1)/kappa: floor (hold N_floor = 1/(B-1)), zero (centre set to exactly 0), control (fall continues).

## Results
- P1 held: static clock n_inst = 1e-27 to 1e-25 (m = 0.02 and 0.3, Nc = 1, 0.2, 0).
- Created in total (n_inst), m = 0.02, kappa = 0.05, B = 120: grows through the whole fall (0.003, 0.009, 0.017, 0.029, 0.045, 0.064 at t = 16..94),
  constant to 4 digits after the hold (0.0673: the hold stops it, trivially, since H is then static); in the control it keeps growing (0.17 at +50, 0.28 for B = 1000).
  Setting the centre to exactly 0 jumps it to 0.52 (a quench of one place and its neighbours; not radiation).
  By B: 0.030, 0.064, 0.149 at B = 30, 120, 1000 (t_fill 68, 96, 139): not proportional to ln B (ratios per ln B 0.009, 0.013, 0.022).
- What reaches the far region (net, D = 50): 0.003 quanta at most, about 4% of n_inst; the rest stays at the bump. In w it sits in the lowest
  bins (w < 0.05, the mass gap and the ring's resolution): 2.6e-3 of 3.0e-3 total. The Fermi fits (relres 0.000) are single-bin fits and mean nothing;
  kappa/(2 pi) = 0.005 to 0.016 is BELOW the ring's mode spacing 0.0245 for every slow kappa, so no thermal test was possible; at kappa = 0.3, 0.6
  (T = 0.048, 0.095) the net far count is negative during the fall and +0.007 to +0.008 later: a quench-like transient, no Fermi shape resolved.
  P2 FAILED/not testable. m = 0.3: total 0.001 to 0.003, far region exactly 0.
- Does the far flux stop? Q50(t) rises with a 50-tick delay and is flat from about t_fill + 30 in the floor branch, and equally flat in the CONTROL
  (no steady flux when the fall just continues). Timing says emission ends around Nc of 0.02 to 0.05 (about 3 to 4 e-folds), well before the floor and
  independent of whether the clock is then held: the bump goes opaque. So 'stops' holds, but not because of the hold; and the far count does NOT grow with B
  (0.0041, 0.0033, 0.0012 at B = 30, 120, 1000; the last contaminated by ring wrap after t about 150). P3 held for n_inst, failed for the far flux (no ln B).
- P5, P6 held; P7 failed (zero branch changes n_inst by 0.45).

## Slips
- I launched from the repo root and run.py wrote results.json there: it OVERWROTE the untracked results.json that was in git status at the start (463 kB now mine; the earlier content is lost, was untracked, owner unknown). Moved mine here and fixed the path in run.py.
- First launch killed after one run (added the adiabatic baseline); the baseline matters: raw Q50 is up to 3x the net value.

## Limits
Prescribed bump, not a horizon (no ray with the exponential map); 1D ring; Dirac sea put in; energy not taken from M; n = 256 too small for T = kappa/2pi; ring wrap after t about 150.
