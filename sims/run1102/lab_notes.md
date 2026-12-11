# Run 1102: the law for the flow-like term of a travelling winding (2026-11-20; probing, a scan)



Scan on the lattice step along a line of 64 cells, light. Winding about z, travelling along x: pitch
k = 2 pi q / 64 (q even), rate w_t = 2 pi / N per step (N = 16, 32, 64), size 0.3 and 0.15, dwell 0.25 and 0.
Read: w = [E(+p) - E(-p)] / 2p at p = 0.03 and 0.06, the spread between spin states, the rest energy.

## Predictions (weak; this is a scan to find the law)
S1. w goes as (1 - cos beta_eff), the same factor as the spin's turning (run 1100).
S2. w is linear in p wherever the winding is tight enough; where it is not, it is not a flow.
S3. w depends on pitch and rate only through one combination. I do not know which (the speed w_t / k of the
    pattern is my first guess).

## Results
In every case the term is the same for both spin states (spread 1e-16) and vanishes exactly at k = pi
(a winding of period two cells has no sense of travel).
S1. Half. w goes as the size squared, but NOT with the dwell's shrinking: the factor is (1 - cos beta), the
    same with dwell 0.25 and 0 (ratios agree to 1%), unlike the spin's turning (1 - cos beta_eff).
S2. Held in 29 of 38 cases (w the same at p = 0.03 and 0.06 to 5%). The other nine are scattered (e.g.
    N 16 q 4, where the pattern outruns light; N 64 q 12; N 32 q 4 with the dwell on) and I have no rule for
    them.
S3. FAILED as guessed: not the pattern's speed. w is proportional to the RATE w_t (N = 16, 32, 64 at fixed
    pitch: ratios 2.0 to 2.2) times a function of the pitch alone. Fit found by eye (fit1102.py):
        w = - (w_t / 2) (1 - cos beta) tan(k/2) / cos^2(k/2)
    measured over formula in the 29 clean cases: 0.88 to 1.23, median 1.02. For long windings this is
    - w_t k (1 - cos beta) / 4: rate times pitch times half the solid angle over two.
    A FIT, not a law: 10% scatter, not derived, not exact.

## What it means
The flow-like term is real, alike for both spin states, of first order in the solid angle, proportional
to rate times (a function of) pitch. It is small for long windings and grows steeply as the winding's
period comes down to a few cells. Not derived; nine of 38 cases are not a clean flow.
