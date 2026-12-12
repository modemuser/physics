# Run 2273: E_n's numbers continued through E9, and their magnitudes over natural counts

Explore mode, pure mathematics. Tom (12 Dec): "we're doing pure math here, just exploring our framework ... we have
stuff given from our framework, and that is the day length, and that is 4 frames being a body ... We're not trying
to reach a specific number. We're exploring the space where the right magnitudes sit."

## Searched first
`registry.py find` "growth rate word", "Hurwitz 84", "Coxeter number continued", "triangle group": nothing on the
continuation. On file: the stretch lambda_n of the turn (CRY-1170: x^3 - x - 1 governs every storey, 1.176281 at E10
to the plastic number); the word growth gamma_n for E10 to E14 (computed in an earlier session, not recorded).
New: one table of the three continued numbers from E6 to E16, and their magnitudes over natural counts.

## What is computed (`physics.tower_numbers`)
For E_n = T(2, 3, n - 3):
1. the triangle number 12(n - 3)/(9 - n) (rotation group of the solid; infinite at E9; negative above);
2. the Coxeter element (n reflections in diagram order): largest |eigenvalue| lambda_n, and h where it is finite;
3. |W| up to E8 from the degrees; growth rate gamma_n from E10 (Steinberg's formula over finite parabolics).
Natural counts, given by the framework: the day (30 ticks), four of a kind making a body, two bodies (8), and the
120 of E9 (= 4 x 30). Magnitudes as log10 of lambda^N, gamma^N, |W(E8)|^k.

## Expectations (not predictions of a target)
- Triangle numbers 12, 24, 60, inf, -84, -48, -36, ... tending to -12.
- lambda_n and gamma_n both rise with n toward limits (the plastic number 1.3247 for lambda; gamma's limit 1.2727
  from the earlier session); gamma_n < lambda_n? (not known to me beforehand).
- One day at E12 gives about 10^3; magnitudes like 10^20 to 10^50 need hundreds of ticks.

## Results (`out.txt`; eigenvalues by numpy, growth by Steinberg's formula, 11 s)
| n | triangle number | Coxeter element | |W| or growth |
|---|---|---|---|
| 6, 7, 8 | 12, 24, 60 | rotation, h = 12, 18, 30 | 51,840; 2,903,040; 696,729,600 |
| 9 | infinite | a shear (largest |eigenvalue| 1) | infinite, polynomial growth |
| 10 | -84 (Hurwitz) | stretch 1.1762808 (Lehmer) | gamma 1.1380788 |
| 11 | -48 | 1.2303914 | 1.1829166 |
| 12 | -36 | 1.2612310 | 1.2096319 |
| 13 | -30 | 1.2806382 | 1.2271245 |
| 14 | -132/5 | 1.2934860 | 1.2391368 |
| 15 | -24 | 1.3022688 | 1.2476700 |
| 16 | -156/7 | 1.3084090 | 1.2537981 |
Triangle numbers go on -21, -20, -96/5, -204/11, -18 (E17 to E21) toward -12. The stretch and growth agree with
the earlier session's values (growth to 7 digits).

Magnitudes (log10): one day at E12 is lambda^30 = 10^3.02 (log10 lambda_12 = 0.1008, a decade every ten ticks).
Over 240 ticks (eight days; two bodies of four): stretch 10^16.9 (E10), 21.6 (E11), 24.2 (E12), 25.8 (E13); growth
10^13.5, 17.5, 19.8, 21.3. Doubling the count doubles the exponent: 480 ticks at E12 give 10^48.4 (stretch),
10^39.7 (growth). |W(E8)|^k = 10^8.8 k.

## Readings (none forced)
- The magnitudes of the hierarchy (10^19 to 10^23 for the masses, their squares 10^38 to 10^45 for gravity) sit at
  E11 to E13 over eight days, and their squares at twice the count: pairing two bodies squares the number, as
  gravity's ratio is the square of the mass ratio.
- Triangle numbers meet the days: -30 at E13 (E8's day), -24 at E15 (the day of 24), -18 at E21 (E7's h).
  A sight only.

## Put in: E12 and eight frames (Tom: "I live in E12 ... 240 is 8 frames. Let's just put it in if it works")
E12 is where we live (an observation, a target), 240 ticks = 8 frames of 30. Then lambda_12^240 = 10^24.19 and
gamma_12^240 = 10^19.84. Ticks of E12's stretch between the Planck mass (sqrt(hbar c / G)) and each mass,
N = ln(m_P/m) / ln lambda_12: e 222.02, mu 199.05, tau 186.89, p 189.64, pi+ 197.85, W 170.46, Z 169.92,
H 168.55, top 167.17. With the reduced Planck mass every N drops by 6.95.
Lead: the electron sits at 222.02 = 240 - 18, eight frames less the 18 ticks of the day on which its left meets its
right (CRY-1575); the muon at 199.05. A fit used as a guide: which Planck mass belongs (the framework's own G,
0.76478 in axis steps) shifts every N by a constant and decides it.

## The machine's units, and the generations (Tom: G = c = hbar = 1 in the machine, so m_P = 1)
With m_P = 1 the electron is at N = 222.02 = 240 - 18 (with h = 1 instead, hbar = 1/2pi, every N drops by 3.96).
Left meets right over the day, M = <W^t e_L, e^c> (CRY-1575's count, reproduced): tick's frame, all 50
left-right pairs: M = -1 on 18 ticks, 0 on 12; the same for every generation. Old labels, same copy: copy 1 12,
copy 2 15, copy 3 12, copy 4 15 ticks at M = -1. Muon and tau would need 240 - 41 and 240 - 53: no count of one day
gives more than 30, and neither reading's meeting count tells the generations apart in the needed way.
So: the electron at 240 - 18 holds; the same rule puts mu and tau at 222 too, which is wrong. The muon sits 22.97
ticks above the electron, the tau 12.16 above the muon: what counts those is open.
