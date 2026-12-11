# Run 1944: two temperatures: is 'cold on the counted side' the same as 'hot and dense on the measured side'?

new: against CRY-1410 and CRY-1458 (one family, d tau = N dt, a = psi^p): the whole table of four time readings
(ticks; own time per tick alpha; event time N; events counted omega) by four length readings (psi, psi^2, 1/N,
1/(N psi)) with closed forms, H, (dH/dtau)/H^2, the power k in H ~ T^k, a crude helium fraction, the elapsed observer
time and the particle horizon; the cell 'events counted, a = 1/N' (a = 2 e^(cn) - 1, H = c/omega, D = -alpha: -1, -1/2, 0)
is not on file. Against CRY-1397 and CRY-1398: the map between the two temperatures on the ruler reading,
T_rad/T_0 = ((1 + N)/(1 + N_0))^2 with N = exp(1/T_c); that T_rad ~ N itself is not supported (the records' own rule
gives the opposite sign); that only event time gives a local light speed of 1. Against CRY-1563: the three clocks
used as cosmic times. Counted side, against CRY-1508: the tick of each root's first dot by class. Nothing on
nucleosynthesis was on file.
reproduced: CRY-1403/CRY-1383 (omega(t), H = 2 c omega, D = +1/2 for d tau = N dt, a = psi^2: exactly that cell and no
other); CRY-1410's formula for q = 0; CRY-1398 (the clock ratio alone blueshifts; redshift = ratio of rulers);
CRY-1508's classes of counts (2, 6, 60, 52, 60, 50, 10).

Side: the observer's side throughout (readings of clock, ruler, temperature of radiation); the counted side
is named where used (the shares alpha, omega; the crowd temperature T_c; the counts of the 240 roots).
Measured values are GUIDES; each is labelled 'PDG, read at source' or 'from memory'.

## Searched first

`registry.py find cold start nucleosynthesis background temperature`, `registry.py find redshift radiation
temperature ruler wavelength`, `seen.py cold start expansion deceleration`, `seen.py helium freeze-out neutron`.
On file:
- CRY-1382 (Lean): 1/T_c = ln(alpha/omega) = ln N = -2 phi; cold, equator, hot by the sign.
- CRY-1383 (Lean), CRY-1403: the logistic history; d tau = N dt; a = psi^2; H = 2 c omega; (dH/dtau)/H^2 = 1/2.
- CRY-1404: the law is not forced; c and the origin are free.
- CRY-1410: the family L = (2 omega)^p, d omega/dt = c alpha^a omega^b with d tau = N dt:
  (dH/dtau)/H^2 = (b - (a - 1) omega/alpha)/p; no member slows and then speeds up. CRY-1458: rounding changes nothing.
- CRY-1397 (by hand): a table keeping T_c apart from the temperature kappa/(2 pi N) read off a field; no identity.
- CRY-1398 (by hand): on the cold start the clock ratio alone would BLUEshift; the redshift is the ratio of rulers,
  1 + z = psi^2(now)/psi^2(then) = (omega_now/omega_then)^2; 'radiation emitted hot is read cold'.
- CRY-1405: a walk on a growing ruler: redshift = ratio of rulers, clock alone 1.000; both built in.
- CRY-1356 (Lean): E := m N is a definition; N1/N2 = exp(2(phi2 - phi1)); local frequency = E/N (hypothesis).
- CRY-1563: own time per tick alpha, per event N = alpha/omega, events per tick omega.
- CRY-1557: alpha is the share of own time. CRY-1510: clock and ruler from the step (1, u).
- PREDICTIONS.md rows 8.18 (contradicted), 8.19 (contradicted), 8.20 (in tension); the fix asked for there:
  'a map from the crowd temperature of ticks to the observed temperature (B19, B41, B42)'.
- Nothing on file on nucleosynthesis, the helium fraction, H(T), or time readings other than d tau = N dt.
- Run name 1944 was free (ls).

## Tested

The coordinator's proposal: two temperatures, T_c on the counted side (cold at the start) and a radiation
temperature on the measured side proportional to N = exp(1/T_c) (hot at the start), with 1 + z = N_then/N_now.
Items 1 to 6 of the task: definitions and T_rad(alpha, omega) under each reading; the history in four time
readings and four length readings; H ~ T^k; the helium fraction by the standard freeze-out estimate; the
elapsed observer time from omega = 0 to 1/2; the verdict.

## Predicted (written before run.py was written or run; the algebra of P2 to P4 was done in the head first,
## so those are by-hand expectations to be checked by sympy; P5 to P9 are real guesses)

P1. The sign: the records' rule (CRY-1356: local frequency = E/N, E per tick kept) gives T_local ~ 1/N, so on
    the cold start (N falling) it is a BLUEshift, as CRY-1398 says. So 'T_rad ~ N with 1 + z = N_then/N_now'
    is NOT what the records support; the supported reading is T_rad ~ 1/psi^2 (the ruler). Hot early: yes,
    but by the ruler, T_rad = T_0 ((1 + N)/(1 + N_0))^2, about N^2 early, not N.
P2. CRY-1410's +1/2 is (time: d tau = N dt) x (length: psi^2), and nothing else in the table gives +1/2.
P3. With d omega/d tau = c alpha^A omega^B and a = omega^p alpha^(-q):
    D := (dH/dtau)/H^2 = [-(A-1)/alpha + (B-1)/omega + (q-p)/(p alpha + q omega)] alpha omega/(p alpha + q omega).
    No cell of the 4 x 4 table (ticks, own time per tick, event time, events counted) x (psi, psi^2, 1/N, 1/(N psi))
    decelerates early and accelerates late. The nearest: events counted with a = 1/N: D = -alpha: -1, -1/2, 0.
P4. Powers k in H ~ T^k (T ~ 1/a, omega -> 0): k = -D(0): none is 2; the largest is 1 (events counted, a = psi or 1/N).
P5. (guess) Helium fraction by the crude estimate: below 10^-3 in every cell (H at 1 MeV too small by about 8
    orders once H_0 is fixed today, so the neutrons stay in equilibrium and are gone).
P6. (guess) Observer time from omega = 0 to 1/2: finite only for events counted (ln 2 / c); infinite in the other three.
P7. (guess) A particle horizon exists (finite integral of d tau/a from the start) in no cell with k <= 1.
P8. (guess) In a scan of d tau = alpha^r omega^s dt, r, s in -2..2, with the four lengths, at least one member
    has D = -2 at the start and D between -1 and 0 at omega = 1/2; fewer than 5 of the 100 do.
P9. (guess) On the counted side every one of the 240 roots carries its first dot within the first 5 ticks of a day.

## Results (out.txt, results.json; sympy exact unless marked; numbers by mpmath)

### 1. Definitions and T_rad

- 1/T_c = ln(alpha/omega) = ln N (CRY-1382). N = alpha/omega = e^(-2 phi). psi = 2 omega; ruler psi^2. E := m N per tick,
  local frequency E/N (CRY-1356). Clock ratio N_1/N_2 = e^(2(phi_2 - phi_1)).
- Sign. In a static field the far frequency per tick is kept, so nu_obs/nu_em = N_em/N_obs and 1 + z = N_obs/N_em.
  On the cold start N_then > N_now (omega = 1/1101 then, 1/2 now: N = 1100 and 1): the same rule gives
  nu_obs/nu_em = 1100: a BLUEshift. 'T_rad ~ N, 1 + z = N_then/N_now' uses the right number with the opposite
  meaning; with the records' rule the local temperature goes as 1/N (Tolman), cold at the start. And E = m N is an
  energy per TICK: a local observer divides by N and reads m. So the proposal's T_rad ~ N is not supported.
- A photon of comoving wave number k (kept in a history that is the same at every place): phase per tick
  k N/psi^2 (light's speed N/psi^2), wavelength 2 pi psi^2/k places. Local frequency = phase per tick over the
  clock's rate: ticks: k alpha/(4 omega^3); own time per tick: k/(4 omega^3); event time: k/(4 omega^2) = k/psi^2;
  events counted: k alpha/(4 omega^4). Frequency times wavelength is 1 only for event time (alpha/omega, 1/omega,
  1, alpha/omega^2). So with the speed N/psi^2 only d tau = N dt has a local light speed of one, and there
  T_rad ~ 1/psi^2 = 1/a, T_rad(z) = T_0 (1 + z) with 1 + z = psi^2_now/psi^2_then: this is the statement that
  ds^2 = -N^2 dt^2 + psi^4 dx^2 with shares depending on t only is a Friedmann metric. Supported by CRY-1398, CRY-1405.
- T_rad under each reading (now = 1 at omega = 1/2), at omega -> 0 and as a function of N:
  N: infinite; 1/N: 0; N psi = 2 alpha = 2N/(1 + N): 2 (never hot); 1/psi = (1 + N)/2: infinite;
  1/psi^2 = (1 + N)^2/4: infinite.
- The map asked for in PREDICTIONS (B41): on the ruler reading T_rad/T_0 = ((1 + e^(1/T_c))/2)^2: cold on the counted
  side is hot on the measured side, monotone, but as N^2 early and not N; and only IF there is radiation with a
  temperature (not derived; CRY-1406's pairs are not thermal).

### 2. The table. D = (dH/dtau)/H^2; deceleration is D < -1. General (checked): with d omega/d tau = c alpha^A omega^B,
a = omega^p alpha^(-q): D = [-(A-1)/alpha + (B-1)/omega + (q-p)/(p alpha + q omega)] alpha omega/(p alpha + q omega).

Closed forms (omega = 1/2 at tau = 0): ticks: 1/(1 + e^(-ct)); (i) d tau = alpha dt: e^(c tau)/2;
(ii) d tau = N dt: 1/(2 - c tau); (iii) dn = omega dt: 1 - e^(-cn)/2.

| time \ length | psi | psi^2 | 1/N | 1/(N psi) |
|---|---|---|---|---|
| ticks | -omega/alpha: 0, -1, -inf; crosses at 1/2 (downward) | -omega/(2 alpha): 0, -1/2, -inf; crosses at 2/3 (downward) | 0 | N: inf, 1, 0 |
| (i) alpha | 0 | 0 | omega: 0, 1/2, 1 | 1/omega: inf, 2, 1 |
| (ii) N | 1 | **1/2 (CRY-1410, CRY-1403)** | 1 | (2 - omega)/omega: inf, 3, 1 |
| (iii) omega | -1/alpha: -1, -2, -inf | -1/(2 alpha): -1/2, -1, -inf; crosses at 1/2 (downward) | **-alpha: -1, -1/2, 0** | 0 |

(values at omega -> 0, 1/2, -> 1.) No cell decelerates early and accelerates late. The three cells that cross -1
do it the wrong way (speeding up first, slowing later). The nearest: events counted with a = 1/N:
alpha = e^(-cn)/2, a = omega/alpha = 2 e^(cn) - 1, H = c/omega = c (1 + 1/a), D = -alpha, q = -omega: coasting at
the start (a ~ n), -1/2 at omega = 1/2 (guide: measured about -0.47, from memory), exponential at the end; it
never decelerates (no -3/2, no -2). Guide against it: H_0 t_0 = 2 ln 2 = 1.386 at omega = 1/2 and >= 1 at every
omega; measured about 0.95 (from memory).

Scan (a guide, a fit from 100 candidates, not a result): of d tau = alpha^r omega^s dt, r, s in -2..2, with the
four lengths, exactly one has D = -2 at the start and -1 < D < 0 at 1/2: d tau = alpha omega^2 dt with a = 1/N:
D = 3 omega - 2 (-2, -1/2, +1; crosses -1 upward at omega = 1/3, which is z = 1 if now is omega = 1/2; measured
about 0.6 to 0.7, from memory). It passes through -3/2 without staying.

### 3. Epochs as shares (T ~ 1/a, now at omega = 1/2; T_0 = 2.7255 K from memory; z values from memory)

| a | recombination z = 1100 | T = 1 MeV (1 + z = 4.26e9) |
|---|---|---|
| psi | omega = 4.54e-4, N = 2201 | omega = 1.17e-10, N = 8.5e9 |
| psi^2 | omega = 0.0151, N = 65.4 | omega = 7.7e-6, N = 1.3e5 |
| 1/N | omega = 9.07e-4, N = 1101 | omega = 2.3e-10, N = 4.3e9 |
| 1/(N psi) | never (T_rad <= 2 T_0) | never |

1 MeV is 8.2e-23 of the Planck energy (from memory). Powers k in H ~ T^k at the start (k = -D(0); needed 2):
ticks: 0, 0, 0; (i): 0, 0, 0; (ii): -1, -1/2, -1 (H FALLS toward the start); (iii): 1 (psi), 1/2 (psi^2), 1 (1/N).
No k = 2. The largest is 1.

### 4. Helium (crude: weak rate G0 T^5 calibrated so the standard history gives Y = 0.245 with T_f = 0.719 MeV;
neutron mean life 878.3 +- 0.4 s, PDG, read at source 5 Dec 2026, pdgapi.lbl.gov/summaries/S017T; Q = 1.2933 MeV,
g* = 10.75, H_0 = 67.4 km/s/Mpc, Y = 0.245, bottleneck 0.07 MeV: all from memory; c fixed by H(omega = 1/2) = H_0)

Standard H(1 MeV) = 0.677 /s. In the table: the best cells have 1.9e-8 /s (events counted, psi) and 4.7e-9 /s
(events counted, 1/N): short by 3.6e7 and 1.5e8; ticks and (i): about 1e-18 /s (short by 1e17); (ii): 5e-28 to
3e-23 /s (short by 1e22 to 1e27). In every cell the weak rate stays above H down to T_f between 3e-5 and 1e-2 MeV,
below the 0.07 MeV where nuclei can form, so neutrons are still in equilibrium there: n/p = e^(-Q/0.07) = 9.5e-9,
Y about 2e-8 against 0.245. The estimate is crude (no slow burning over the long time: published work on linearly
coasting models, from memory and not read, finds that slow burning can rebuild helium near 0.24 with more baryons
and leaves almost no deuterium), but the misfit is 7 orders in Y and 8 to 27 orders in H.

### 5. The first events

- Observer time from omega = 0 to 1/2: ticks: infinite; (i): infinite (log); (ii): infinite (power);
  (iii) events counted: ln 2/c, finite. So only in counted events is there a beginning a finite time ago;
  in event time the start is an endless stretch, not an instant.
- Particle horizon (integral of d tau/a from the start): infinite in every cell where a -> 0; finite (1/(2c)) only
  for events counted with a = 1/(N psi), which has no hot phase. So where there is a hot start there is no
  horizon: every place has been in reach of every other.
- Counted side (src/python/physics/, exact; both orders give the same): the tick of each root's first dot in a day, by class
  (E, Q): 114 roots have a dot at tick 0, 168 by tick 1, 200, 220, 232, 238, and all 240 by tick 6. Class (0, 30):
  both at tick 0; (10, 20): by tick 1; (24, 6): ten roots, two at each of ticks 0 to 4; the last two roots are
  of class (16, 14) at tick 6. So on the counted side nothing waits: every kind of root has its first dot within
  seven ticks of a day and no root has omega below 1/5. omega -> 0 is a statement about a place's share on the
  observer's side, not about a root. No claim is made about which root is a photon or an electron. (The start
  of the day, t = 0, is a convention of src/python/physics/tick.py.)

### 6. Verdict

(i) Qualitatively: yes, but not as proposed. Hot and dense early follows from the ruler (1/psi^2 or 1/psi -> infinity,
lengths -> 0), and T_rad(z) = T_0 (1 + z) is automatic for any reading in which wavelengths stretch with a. It does
not follow from E = m N (a per-tick energy; locally m), and the clock ratio alone has the wrong sign. The reading
N psi is never hot. Row 8.18 of PREDICTIONS can be reworded with the map T_rad/T_0 = ((1 + N)/(1 + N_0))^2; that
radiation is there and thermal is still put in.
(ii) Quantitatively: no. T ~ 1/a: yes (kinematics). H ~ T^2: no cell (k <= 1). The sign of the deceleration: no
cell decelerates first. Killed by: the measured deceleration history kills every cell (wrong sign or wrong order);
nucleosynthesis kills every cell by at least 7 orders in the expansion rate at 1 MeV; a = 1/(N psi) is killed by
T(z) itself. Survivors: none. Nearest: events counted with a = 1/N (right late half; k = 1).
What the measured history would demand: a ~ tau^(1/2) early. With a ~ omega (psi or 1/N) and omega ~ e^(ct) that is
d tau ~ omega^2 dt early (for a = psi^2: omega^4): one more power of omega than counting events gives, e.g. own time
per tick alpha times the ruler omega^2 (the scan's member). That is a fit, not a reading on file; and it still has
no matter era (D passes -3/2) and its constant is not checked.

## Predictions against results

P1 held (by the records; the proposal's sign is not supported). P2 held. P3 held. P4 held (largest k = 1).
P5 held (Y about 2e-8 in every cell with a hot phase). P6 held. P7 held as worded (the one finite horizon is in a
cell with no hot phase and no k). P8 held (one member of 100).
P9 FAILED: 232 of 240 roots have a dot within the first five ticks; the last arrive at ticks 5 and 6.

## Slips

- The by-hand general formula for D could not be confirmed by sympy's simplify with symbolic powers; it is checked
  numerically at five points and by the 16 cells.
- First version integrated the improper integrals with sympy directly and got spurious complex terms; redone as
  limits of proper integrals.
- The algebra of P2 to P4 was done in the head before the predictions were written; they are not blind.

## Limits

- The law d omega/dt = c alpha omega, its constant and 'now at omega = 1/2' are put in (CRY-1404); N23-21 says the
  stack's own history is not logistic.
- One share for the whole world and one c: no matter content, no second clock, no radiation with its own density;
  the standard a^-4, a^-3 have no counterpart here, so 'equality' is only a redshift.
- Mixing the light speed N/psi^2 (derived with the event clock) with the other clocks is not consistent
  (local light speed not 1); T by frequency in those clocks differs from T by wavelength (1/a) used for k.
- The helium estimate is a freeze-out estimate with equilibrium assumed down to 0.07 MeV; guides from memory
  except the neutron's mean life.
- The scan is a fit over 100 candidates; its hit is a lead at most.
- The distance to redshift relation, the peaks of the background and the age in years were not computed
  (only H_0 t_0 for one cell).
- The first-dot table depends on where a day is started.
