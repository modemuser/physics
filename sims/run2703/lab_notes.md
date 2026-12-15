# Run 2703: hydrogen's 66 NIST levels with the Lamb shift added (15 Dec)

The question: with the Lamb shift added, do the 66 levels come within NIST's errors, one atom's levels whole?

## Searched first
- `registry.py find lamb`, `seen.py lamb shift`, crystal.jsonl: the old map has nothing on the Lamb shift beyond the
  Dirac fine structure (the 2s/2p degeneracy "before the Lamb shift"). The package has:
  - run 2458 / CRY-NEW-442: the lens (Dirac through the projection) gives NIST's 66 H I rows to a median 2.5e-6,
    largest 3.3e-6, rms 0.27 cm^-1, the ground's Lamb shift; every level lies below the lens by L(nl) - L(1s).
  - run 2467 / CRY-NEW-341: `atoms.lamb`, leading Lamb shift for 1s only (Bethe log 2.98387 by Dalgarno-Lewis,
    screening share -1/5 from modem.screening); 1s gives 3.3559e-5 eV = 8115 MHz, NIST's residual 3.3701e-5 eV:
    0.42 per cent short. What it missed: every level other than 1s (no ln k0(n, l), no p, d, f terms), the proton's size.
- Targets that exist: `test_target_hydrogens_ionization_energy_is_nists` (1s, xfail) and the broad scoreboard target
  over all NIST rows (xfail). None for hydrogen's 66 levels alone: written here.

## Test list (first, seen red)
- TARGET (xfail) `atoms/test_binding::test_target_every_hydrogen_level_is_nists_within_its_error`.
- facts: `test_bethes_logarithm_of_every_level_from_hydrogens_own_levels` (vs Drake-Swainson 1990 to 2e-4),
  `test_the_lamb_shift_of_every_level_at_leading_order`, `test_the_protons_size_lifts_the_s_levels`,
  `test_scoreboard::test_the_lamb_shift_brings_nists_hydrogen_levels_to_parts_in_a_hundred_million`.

## Predictions (before computing)
- (a) NIST's errors on the 66: 1e-9 cm^-1 (2s, from 1S-2S) to 5e-5 cm^-1; relative 1e-14 to 5e-10.
- (b) Lamb per level: s levels L(1s)/n^3 scaled by the change of ln k0; p_1/2 about -13 MHz/ (n^3/8), p_3/2 +6.5 MHz
  at n = 2; d, f smaller still.
- (c) With it: the residual is what leading order leaves, mostly alpha (Z alpha)^5 m/n^3 (s levels only):
  coefficient 4(1 + 11/128 - ln2/2) + 5/48 = 3.06, 57 MHz at 1s = 0.0019 cm^-1. So rms about 0.002 cm^-1, median
  and largest about 2e-8 relative, and 0 of 66 within NIST's error; largest pull at 2s (error 1e-9), about 1e6.
- Proton size: (2/3)(Z alpha)^4 mu^3 r_p^2/n^3 = 1.1 MHz at 1s, 4e-5 cm^-1: 50 times below the alpha (Z alpha)^5 gap.
- An input floor besides: alpha and m_e (in eV) carry 1.5e-10 and 3e-10 relative uncertainty; at 1.1e5 cm^-1 that
  is about 5e-5 cm^-1, above every NIST error but the largest. Within NIST's error cannot be reached with alpha and
  m_e as separate inputs at all; it would need the Rydberg constant (1.1e-12) as the scale.

## Results (computed; atoms.lamb, scoreboard.nist_hydrogen_rows(with_lamb=True))

Bethe's logarithm of every level, ln k0(n, l) = (n^3/2) sum_m |p_nm|^2 dE ln(|dE|/Ry), from hydrogen's own levels
(atoms.lamb.bethe_log; the levels at or below n in each channel l' = l +- 1 taken out and added one by one, the rest by
Dalgarno-Lewis, the cut K to 1e8): Drake-Swainson's 1s, 2s, 2p, 3s, 3p, 3d, 4s, 4f to 1e-7. (The 1s routine of run
2467 stops K at 1e5 and is 2.6e-4 low; left as it is, its test reads that value.)

Lamb per level, a = alpha (Z alpha)^4 mu^3/(pi n^3 m^2):
  dE = (4/3) a [ d_l0 (ln (Z alpha)^-2 + 11/24 - 1/5) - ln k0(n, l) - (3/8)/(kappa (2l + 1)) ]
1s 8114 MHz; 2s - 2p_1/2 within 1 per cent of NIST's 1057.8 MHz.

| step (66 rows, cm^-1) | median rel | largest rel | rms | within NIST's error | largest pull |
|---|---|---|---|---|---|
| lens (run 2458) | 2.55e-6 | 3.31e-6 | 0.271 | 0 | 2.4e8 (2s) |
| + leading Lamb, every level | 1.09e-8 | 1.47e-8 | 1.16e-3 | 0 | 9.6e5 (2s) |
| + proton size (1.1 MHz at 1s) | 1.05e-8 | 1.43e-8 | 1.12e-3 | 0 | 9.3e5 |
| + two-body recoil (-23.8 MHz at 1s) | 1.80e-8 | 2.33e-8 | 1.91e-3 | 0 | 1.7e6 |
| + alpha (Z alpha)^5 on s (57.0 MHz at 1s) | 1.26e-10 | 6.26e-10 | 2.02e-5 | 27 | 9.8e3 (2s) |

Slip in my prediction: I expected the leading Lamb shift to leave 57 MHz at the ground; it left 34 MHz, because the lens
(mu sech y) also lacks the two-body recoil -mu^2 (f - 1)^2/(2(m + M)) (Barker-Glover, -23.8 MHz at 1s), which cancelled
part of the alpha (Z alpha)^5 gap. With both in, the residual is the ground's: 0.39 MHz (1.3e-5 cm^-1) on every level.

The 27 within all have NIST errors of 8e-6 cm^-1 or wider (some wide rows miss too, the n = 3 rows among them, 3.5e-5
off); every row NIST gives to 7e-6 or better is missed (smallest residual outside its error 9.7e-6 cm^-1). The target
stays an expected failure.

What stands between (the ground's 0.39 MHz): alpha (Z alpha)^6 with its logarithms, two loops alpha^2 (Z alpha)^4
(about 1 MHz at 1s from B40 = 0.54, by recall, not computed), the recoil at (Z alpha)^5 m^2/M (Salpeter); these are
of order 0.1 to a few MHz and partly cancel. Not computed here.

Input floor: alpha and m_e (PDG = CODATA 2022, 11 digits in MeV) give R_inf = alpha^2 m_e/2 5.6e-12 low against
CODATA's R_inf, 6e-7 cm^-1 at the limit: above NIST's 1e-7 (limit), 8e-8 (5f to 6h) and 1e-9 (2s). Their stated
uncertainties (3.1e-10, 1.5e-10) are 4e-5 cm^-1. So with alpha and m_e as the inputs those rows cannot come within
error even with every QED term; the scale would have to be the Rydberg constant (1.1e-12), and the 2s row (1e-9) is the
1S-2S interval that fixes it. (By recall, not checked: NIST's H I table, Kramida 2010, rests on CODATA 2006's R_inf and
proton radius.)

Put in or borrowed, with prices: lamb_form_factor_slope 11/24 and lamb_anomalous_moment 3/8 (rational; the 5/6 of run
2467 split), lamb_next_order 4(1 + 11/128 - ln2/2) + 5/48 (modem), law_two_body_recoil (borrowed, Barker-Glover);
read: CODATA's proton rms charge radius. Bethe's logarithms are computed, not borrowed.

## Slips

None recorded (heading added on 15 Dec, when the lab notes' sections became a test; nothing else changed).
