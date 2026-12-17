# Run 2782: demodulation's weights and the third light

Budget two hours, one round. Built on run 2781 (CRY-NEW-565, modem.demodulation.meeting).

## Searched first

- `registry.py find`: "two photon share" (0), "interference demodulation" (0), "ortho three photons" (0), "meeting
  entropy" (0), "positronium" (CRY-NEW-565, CRY-NEW-108), "photon pair branching" (0), "arrow of time" (11: CRY-080
  and CRY-626, recurrence of the E8 turn and its absence on E9; CRY-567, a classical count walk irreversible; CRY-142,
  CRY-512 parked Kac-ring targets; none reads a meeting's lost information), "carrier phase" (0).
- `seen.py`: "two photon share", "interference demodulation", "ortho three photons", "meeting entropy", "branching
  photons", "irreversible annihilation": 0 lines each; "positronium": CRY-NEW-565, CRY-NEW-108, run 2781's notes.
- Beside it: CRY-NEW-524 (E8's bracket; the split Casimir Omega on the 304 weight-nought pairs, U = exp(i theta Omega)
  unitary, period one day; an electron pair's largest share in the Cartan pairs 0.072), CRY-NEW-548 (H_a's light, Z
  and ring parts through the tick's vacuum; the photon A with e^2 = 3/4), CRY-NEW-523 (only +-u2 move null).
- New relative to them: weights on demodulated outcomes; the observation that the zero day's outcomes are exactly the
  root part of Omega's block; C and exchange selection read on that block with the lights along the unbroken direction;
  the information a meeting loses, per class of <a, b>.

## Seen before writing predictions (a probe; not predictions)

- Carrier content (modem.modulation.brightness, |P_d a|^2 for d = 1, 2, 3, 5): the electron root (the ten of
  M.electron_roots' class) is (6/5, 0, 0, 4/5); u2 is (0, 2, 0, 0): the light is the whole two-carrier, the
  alternating day (+1, -1, ...), day power 30; the electron's day one bit every five ticks, day power 6.
- So <g(u2), g(e)> = 0: the electron and the light share no carrier.

## Predictions (written before the weights were coded)

1. (a1) Day-overlap weights, amplitude <g(c), g(v1)><g(d), g(v2)> + exchange: the two-light weight is exactly 0
   (no shared carrier; any w-equivariant overlap vanishes between orthogonal carriers). RED.
2. (a2) Energy kept carrier by carrier (each carrier's brightness summed over the outcome equal to the pair's):
   the only outcomes of e- e+ are the pair's own ring {w^k e, -w^k e}: 5 sets, no lights. RED. This is the machine
   closed in another dress.
3. (a3) The algebra's wave on the zero day's outcomes, U = exp(i theta Omega) averaged over its period (one day): the
   two-light share is small (< 0.1; CRY-NEW-524's best Cartan share 0.072). RED.
4. (b) Exchange parity is kept by Omega (it is symmetric in its two factors): ortho (exchange-odd) reaches only
   odd outcomes; along one light direction A, A (x) A - A (x) A = 0: ortho never reaches two lights along the photon
   (Landau-Yang-like, green); para does (share > 0, green). Ortho to three lights: Omega keeps two bodies: RED.
   With the ordered root pairs, ortho does reach the exchange-odd two-light state (u2, -u2) - (-u2, u2): the package's
   lights +-u2 are not C eigenstates, so on the roots the C selection's odd half FAILS (prediction: red).
5. (c) lambda_p/lambda_o: ortho's rate to lights nought in every weighting: not finite. RED; 1115 RED.
6. (d) Lost information log2 N for <a, b> = -2, -1, 0, 1, 2: log2 120 = 6.907, log2 29 = 4.858 (sizes 1 and 2),
   log2 7 = 2.807, 0, 0. The mean over the 57 600 ordered meetings below one bit.

## Tested, and why

Targets first, in `src/python/physics/tests/modem/demodulation/test_meeting_weights.py` (W1 to W5), run red (the
module's functions missing: 15 FAIL) before a line of the weights was written. The weights are one new switch,
`meeting_weights` ('count' default; 'day overlap', 'carrier kept', 'wave'), a put-in in config with its price.

The pair state is e(1) e+(2) + c e+(1) e(2) (c = +1 para, -1 ortho, as in run 2781), for both of the dictionary's
electron roots: left-handed (T3 = -1/2, index 133) and right-handed (T3 = 0, index 152; run 2781's
M.electron_roots()[0] is of this class). Lights are read two ways: the null roots +-u2, and the Cartan pair A (x) A
along the photon (CRY-NEW-548; the test passes A, the modem reads no name).

The wave: the zero day's two-root outcomes are exactly the root part (E_a, E_-a) of E8's weight-nought block of
g (x) g, the 304-dimensional space on which the bracket's two-body meeting Omega acts (CRY-NEW-524). So the obvious wave
on the demodulated outcomes is U(theta) = exp(i theta Omega), and with its period one day the day's average of a share
is exact:

    < |<o| U(theta) |psi>|^2 >_day = sum_lambda |<o| P_lambda |psi>|^2,   lambda in {-1, -1/2, -1/5, 0, 1/30}.

## Results (computed; tests: 8 ok, 7 expected failures)

W1, two-light branching of para (the share of what the meeting changes, i.e. excluding the pair itself):

| weights | left e (T3 = -1/2) | right e (T3 = 0) |
|---|---|---|
| count (run 2781, k = 2) | 1/119 = 0.0084 | 1/119 |
| day overlap | 0.1307 | 0 |
| carrier kept | 0 | 0 |
| wave (+-u2 and A (x) A) | 0.0233 | 0.0203 |

Target one: RED in every reading. Carrier sums (d = 1, 2, 3, 5): lights (0, 4, 0, 0); the pair (3/5, 1, 0, 12/5) left,
(12/5, 0, 0, 8/5) right: the lights change every carrier.

Wave shares averaged over the day:

| state | stays | other root pairs | Cartan pairs | A (x) A | +-u2 |
|---|---|---|---|---|---|
| para, either e | 4713/7688 = 0.6130 | rest | 484/6727 = 0.07195 | 0.005743 | 0.003257 (L), 0.002105 (R) |
| ortho, either e | 197/225 = 0.8756 | rest | 0 | 0 | 1/450 (L), 0 (R) |

(484/6727 is CRY-NEW-524's "best share over a period" of the ordered pair: para's average is the ordered pair's
maximum.)

- W2 (no lone light): GREEN under every weighting (no one-root outcome of the zero day; the wave keeps two bodies).
- W3: para to two lights, both readings: GREEN. Ortho never to two lights along the photon: GREEN, by exchange parity
  (Omega symmetric in its factors; A (x) A even). Ortho never to two lights on the roots: RED for the left-handed
  electron (1/450): +-u2 are not C eigenstates (C takes u2 to -u2), so (u2, -u2) - (-u2, u2) is a C-odd two-light
  state. Ortho to three lights: RED.
- W4: lambda_p/lambda_o read as the ratio of averaged two-light shares (+-u2 plus A (x) A): 4.050 (left), infinite
  (right). Target 1135.0 RED; leading order 9 pi / (4 (pi^2 - 9)) alpha^-1 = 1114 (CODATA alpha) RED. Neither is a
  partial hit.
- W5 (lead): log2 N lost by a meeting = 6.907, 4.858, 2.807, 0, 0 bits for <a, b> = -2, -1, 0, 1, 2; mean over the
  57 600 ordered meetings 2.636 bits.

## Hypotheses, red or green

- (a) weights from the wave: RED for W1 in all three readings. What is learned: the light is the whole two-carrier, so
  any reading that pairs carrier with carrier (day overlap, carrier kept) sees nothing of the lights from a
  right-handed electron; the algebra's wave reaches them but keeps the pair 61 per cent of the day and sends most of
  the rest to other pairs {c, -c}.
- (b) the lights' energy not the root norm: no handle found. The day reads only the sum, the only null roots are +-u2,
  and no odd number of them adds to nought, so no count k of the observer's gives three lights on the roots; the
  frequency reading (u2 at 1/2 a tick, the electron's mean frequency 3/25 in the forced form) gives no whole count.
  What did come out: on the Cartan reading the C selection's two halves hold by exchange parity (para to A (x) A,
  ortho never), with no third light.
- (c) the rate ratio: RED (4.05 or infinite against 1135).
- (d) the information lost: numbers recorded as a lead.

## Slips

- The first 'count' branching read 0.000146 because the outcome set took sizes 1 to 3 (2360 outcomes with weight);
  run 2781's 1/120 is at k = 2. Fixed: outcome_weights takes its sizes from meeting_by_demodulation unless given.
- The first rate ratio for the right-handed electron printed 3.7e28 (ortho's shares at 1e-30, float noise): the test
  now treats shares below 1e-12 as nought.
- Prediction 4 did not foresee that the right-handed electron's ortho reaches no +-u2 (its <e, u2> = 0).

## Limits

- Shares are floats from the eigen-decomposition; stays and Cartan shares read as exact fractions (residual 1e-16),
  the light shares do not at denominators below 1e5 (they are rational in principle: Omega and the form are).
- The wave is the bracket's two-body meeting only: no three-body term; a third light needs one, or lights of other
  headings than +-u2 (CRY-NEW-523's open item).
- The reading point u = -1/4 entered no share; the projection was not used.
- Positronium's para/ortho are read as the pair's exchange parity (no spin in the machine), as in run 2781.
