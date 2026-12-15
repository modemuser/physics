# Run 2705: echoes from the dark sphere?

## Searched first
- `registry.py find echo`: 11 records, none on gravitational-wave echoes (BOT-186 is a 320-tick echo of the
  open net's streams, a different thing; WAL-122 the modem both ways). `find dark sphere`: 0. `find reflect`: 371,
  none on a reflecting surface at the clock's stop. `seen.py echoes`: only WAL-122's wording.
- physics-cloud registry: "echo" only in bottom/wall/crystal as above. Dark-sphere records: CRY-NEW-414 (horizons as
  targets: kappa = 1/(4M), peel rate, S = A/4), CRY-NEW-424 (Hawking from the crowd: modes are CONTINUED through the
  clock's stop, alpha < 0 inside, weight exp(-TURN E/kappa)), CRY-1307/1279/1289 (pair creation at a collapsing clock).
  Old map: WAL-058 / STA-065 "a cell is 1.311 Planck lengths" (not in the package); the package's only link scale is
  quantum/gravity_entangles (G = hbar = c = 1, a link the Planck length, in a docstring).
- Section: `dark-holes` (registry/headlines.json, "The limit u to 1").

## Tested
Does the dark sphere (clock N = alpha/omega = (2rho - M)/(2rho + M) stopping at rho = M/2, R = 2M) reflect waves, so that
a ringdown repeats as echoes; delay and amplitude.

## Predictions (before computing)
1. Light's crossing time in the package's form dt = psi^2/N drho equals the tortoise form; delay between the light
   ring (R = 3M) and a surface at proper distance l from the stop: Delta t ~ 8M ln(M/l) (= 4M ln(M/eps_R) with
   eps_R = l^2/(8M), coordinate).
2. eps: the package has NO surface outside the stop: CRY-NEW-424 continues modes through it. So the package's own answer
   is eps = 0, no echoes. A surface one link out (a link = Planck length) is a put-in.
3. With l = l_P and GW150914's remnant (~68 Msun detector frame, M ~ 3.4e-4 s): Delta t ~ 8 x 3.4e-4 x 92 ~ 0.25 s,
   non-spinning; Abedi et al. quote ~0.29 s with spin. Expect a ~15 per cent miss for want of spin.
4. R: the thermal weight exp(-TURN E/kappa) between a mode's two possibilities, as an amplitude, gives
   R = exp(-TURN E/(2 kappa)) = exp(-omega/(2 T_H)); at the l=2 ringdown (omega M ~ 0.37) R ~ e^-4.7 ~ 0.01: echoes
   tiny, consistent with LVK's null result either way.

## Results (physics in src/python/physics/spacetime/echoes.py, chapter tests/spacetime/test_echoes.py: 6 ok, 2 xfail)
- Light's time int psi^2/N drho = tortoise r_* (quadrature vs closed form, 1e-9). Surface at proper l: R_s - 2M -> l^2/(8M);
  Delta t - 8M ln(M/l) -> const (checked to 1e-6 at l = 1e-9, 1e-12). Prediction 1 held.
- eps: the package's own answer is NONE: no surface outside the stop (config echo_surface = 'none', default), so no
  echoes. Prediction 2 held. A surface one link (l_P) out is a priced put-in (echo_surface_links = 1, whole).
- Ringdown from the package's clock (V = N^2 (l(l+1)/R^2 - 6M/R^3), WKB 3rd order): M w = 0.37316 - 0.08922 i vs
  Leaver 0.37367 - 0.08896 i (0.14 %, 0.29 %).
- R thermal = exp(-TURN w/(2 kappa)) = exp(-4 pi M w) = 0.0092 at the l=2 mode; barrier |T|^2 = 0.369.
  Echoes A_k = |T|^2 R (R |R_b|)^(k-1): thermal 3.4e-3, 2.5e-5, 1.8e-7; full (R=1) 0.369, 0.293, 0.233.
- GW150914 (GWTC-1: 63.1 Msun source, z = 0.09; M = 3.388e-4 s detector frame): with the put-in surface, non-spinning,
  Delta t = 0.2519 s (l = l_P), 0.2511 s (l = 1.311 l_P, old STA-065); 8M ln(M/l_P) = 0.2484 s. Prediction 3 held.
  Abedi et al.: 0.2925 +- 0.0092 s (with spin 0.67): 4.4 sigma off non-spinning; the miss is the spin (open).
- Targets: (a) no significant echoes: reached (none by default; 0.3 % first echo if thermal surface put in).
  (b) Abedi delay: expected failure. (c) Kerr ringdown: expected failure (no spinning dark sphere). (d) Leaver: reached.

## Slips
- mpmath at 60 digits gave Delta t = inf: R_s - 2M ~ l^2/M ~ 1e-80 M; raised to 120 digits.
- First draft read CODATA inside spacetime (test_sides): c and l_P now handed in by the caller.

## Limits
- WKB is not an exact mode; the echo amplitudes use first-order barrier transmission at the mode's real part and a
  single frequency (no wave-packet, no frequency-dependent R across the ringdown's band).
- The thermal R is a reading (square root of the crowd's weight), carried as a setting.
