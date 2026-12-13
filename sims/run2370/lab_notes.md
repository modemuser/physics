# run2370: the two nucleons' scattering lengths, with nothing new put in

## Searched first
registry "scattering length", "effective range": checked below. CRY-NEW-151 (s = 1/4, deuteron at x_d = 0.88, spin-zero
pair at 3/4 of its pull), CRY-NEW-152 (kappa = 38.73 MeV, raster unit u = 1.267 fm).

## What is tested
Two nucleons in relative coordinates: 2 kappa (1 - Hop/12) (both walk) and a pull x on neighbouring places; no two on
one place. At zero energy, far outside the pull, psi = A (1 - a / r): a is the scattering length. Solved on a ball with
psi = 1 beyond its edge, A and a fitted to psi = A + B/r on a middle shell (package: few_body.scattering_length).
Spin one: x_t = 0.88 (the deuteron). Spin zero: x_s = 0.88 x 27/36 = 0.66. Units u = 1.267 fm.

## Predictions
A1. a_t between 4.5 and 6.5 fm (measured 5.42).
A2. a_s negative and large, between -12 and -40 fm (measured -23.7 np, -18.9 nn): the spin-zero pair just short of
    binding (x_s = 0.66 against the threshold 0.707).
A3. The deuteron's rms radius (half the rms distance) between 1.6 and 2.3 fm (measured 1.97, matter).

## First results (out.txt, out_threshold.txt)
A1 HELD: a_t = 4.301 u = 5.45 fm (measured 5.42) at x_t = 0.88 (ball R2 = 400).
A2 FAILED: a_s = +70 u (+89 fm): the spin-zero pair at x_s = 0.66 is just BOUND. The threshold 0.707 of runs 2363 to
2368 was a finite ball's (R2 = 162): from 1/a crossing zero the open threshold is x_c = 0.650 (1/a: -0.0156 at 0.64,
+0.0143 at 0.66). The measured a_s = -23.7 fm = -18.7 u needs x_s = 0.618: 0.70 of the deuteron's pull, not 3/4.
Slip: every "loose" of runs 2363 to 2367 was judged against a ball's threshold.
The light nuclei of runs 2364 to 2368 sat in small balls (A = 3: R2 = 32; A = 4: R2 = 8): squeezed, t/d and He-4/d low.

## Second round (predictions before it)
B1. In bigger balls (deuteron R2 = 400, three R2 = 50, four R2 = 12) t/d and He-4/d rise at fixed s.
B2. Then the s that gives t/d = 3.81 rises above 1/4, toward the 0.70 ratio the scattering length wants (s near 0.30).

## Second round results (out_bigger.txt)
Bigger balls: s = 1/4, x_d = 0.88: t/d 3.78 (was 3.76), He-4/d 13.21 (was 12.61, no light). B1 HELD for helium-4,
hardly for the triton. B2 FAILED: s = 0.30 gives t/d 3.11. One s cannot give both t/d = 3.81 and the unbound spin-zero pair.

## Third round: the two-body sector from two-body data alone (prediction before it)
x_d by a_t (0.88 gives 5.45 fm against 5.42); s by a_s = -23.7 fm: x_s = 0.618 = 0.702 x_d, so
(30 - 12 s)/(30 + 24 s) = 0.702, s = 0.310. Then the triton and helium-4 are predictions.
C1. They come out under-bound (t/d near 3.0, He-4/d near 11): the triton binding problem, the room for a force of three.

## Third round results (out_twobody.txt)
s = 0.310, x_s = 0.618: a_s = -24.4 fm (measured -23.7 np), a_t = 5.45 fm (5.42). kappa 38.14 MeV, u = 1.277 fm.
    triton 6.64 MeV (8.482: short 1.84)   helium-3 6.02 (7.718)   helium-4 23.86 (28.296: short 4.44)
C1 HELD: with the two-body sector set by two-body data alone the three and four are under-bound, as for the realistic
two-nucleon forces of the literature (from memory, not checked here: helium-4 about 4 MeV short, the triton about 1 MeV).
Our helium-4 gap is that size; our triton gap is twice it. The room for a force of three.
Package: few_body.scattering_length, rms_distance; tests in tests/test_few_body.py (a_t, the open threshold).
The scans (bigger.py, the third round inline) stay here: scans of s with package functions only.
