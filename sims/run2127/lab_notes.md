# run2127: is the source-strength coefficient exactly 10? (7 Dec, working session; sweep, pre-registered)

**Searched first:** runs 2123 to 2126 (this session), STA-045, STA-069, CRY-071 (1PN EIH, open).
**Code:** `batch.py`, a vectorised version of run2125/2126 (many binaries at once); reproduces their numbers exactly (B: 1.5483, 1.3593, 0.9860; EIH: 0.9934, 0.9966).

## Pre-registration (written before the sweep)
- Grid: M/a ∈ {0.02, 0.01, 0.005, 0.0025}, e ∈ {0.1, 0.3, 0.5}, q = m2/m1 ∈ {0.1, 0.25, 0.5, 1}: 48 binaries; models EIH, B(c = 8), B(c = 12); 20000 steps an orbit, 8 orbits.
- Estimator: precession is linear in c (run2126), so c*(M/a, e, q) = the c where B(c) equals EIH on the same data, by linear interpolation between 8 and 12. Then c*(M/a) extrapolated linearly to M/a → 0 for each (e, q).
- Prediction: c* → 10.00 within ±0.05 at M/a → 0, independent of e and q. Finite-M/a deviations scale with M/a (higher order). If the limit is not 10, or depends on e or q, then the Doppler-link rule misses more than one 1PN term, and the "one factor" reading fails.
- Runtime measured: 10 s an orbit for 48 binaries (B), 3 s (EIH); about 6 min in all.

## Results (sweep finished; dashboard.html holds the full table)
c* by M/a (e = 0.3): q = 0.1: 11.87, 10.99, 10.51, 10.26; q = 0.25: 10.42, 10.18, 10.08, 10.04; q = 0.5: 9.99, 9.95, 9.96, 9.98; q = 1: 9.87, 9.88, 9.92, 9.96 (M/a = 0.02, 0.01, 0.005, 0.0025).
Extrapolated to M/a → 0 (quadratic in M/a over the four; linear over the two smallest in brackets), all twelve (e, q):
- e = 0.1: 10.003 (10.008), 9.998 (9.996), 9.996 (9.992), 9.995 (9.991)
- e = 0.3: 10.004 (10.008), 9.998 (9.996), 9.996 (9.992), 9.995 (9.990)
- e = 0.5: 10.006 (10.009), 9.999 (9.994), 9.996 (9.989), 9.995 (9.987)
(q = 0.1, 0.25, 0.5, 1 in each row.) **c* → 10.00 ± 0.01, for every e and q. Prediction held.**
The finite-M/a slope of c* grows as the mass ratio falls (84 to 112 at q = 0.1, about −4 at q = 1): the model's higher-order content differs from EIH's (which stops at 1PN), and c* divides that by ν. Not a GR comparison at 2PN; not chased.

## Reading
With the eight Doppler-weighted links, every 1PN two-body term but one is already right, exactly, at every eccentricity and mass ratio; the one left is the source's strength inside the other's excess, 1 − 10u, one universal number. New to us (within this reading of the dynamics). What it is in the shares is open (N⁵, N³/ψ⁴, N²/ψ⁶, …), the orbit at this order cannot tell, and a derivation is owed.
## Limits
EIH as GR's stand-in at 1PN; the reading of the dynamics (each body rides the other's boosted field) is put in.

## Addendum (7 Dec, after our reading "a literal 10 from the algebra")
Textbook, checked against the literature: in the PPN N-body equations of motion the m_A m_B / r³ term has coefficient (2γ + 2β + 1), = 5 in GR (harmonic gauge; in a family of gauges it reads 5 − 2λ). In the modem's own variable u = U/2 that is 2(2β + 2γ + 1) = 10, with β = γ = 1 already proven for the modem metric (CRY-087). So the ten the orbit asks for is GR's 5 written in u: two from u's normalisation, and 2β + 2γ + 1 from the clock's square term and the ruler. A tie to the ten of the mass section (C(5,2), the 10 of SU(5)) would need a mechanism; kept as an open lead, not closed as coincidence. The derivation target is sharper for it: a rule for how a source writes inside another's excess whose coefficient comes out as 2(2β + 2γ + 1) from the modem's own β and γ.
