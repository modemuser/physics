# run2123: a binary under the modem rule vs Einstein-Infeld-Hoffmann (7 Dec, working session)

**Searched first:** CRY-1205 (one body falling on the walk), CRY-1274 (two equal bodies released, instantaneous potentials, 1D), CRY-076 (geodesic Hamiltonian H = N√(m² + p²/ψ⁴)), CRY-144 (perihelion 6πM/p, test body), CRY-071 (1PN EIH, open). Nothing on file runs a two-body orbit or tests the frame.

**Rule tested (a reading, not the paper's; the paper has no dynamics):** each body follows the geodesic of the OTHER body's instantaneous static modem metric (the CRY-1274 rule, in the plane). Reference: 1PN EIH equations (Blanchet's harmonic-gauge form). Same coordinate positions and velocities at the start; same measurement. RK4, M = m1 + m2 = 1, a = 100 (M/a = 0.01), e = 0.3, 20000 steps an orbit, 6 orbits. Timing measured: 0.14 s per 1000 steps, 17 s a run.

**Predicted:** test-mass limit matches 6πM/(a(1−e²)) = 0.2071 rad/orbit; equal masses do not (guess: off by tens of per cent), because the static metric has no term for the source's velocity; boosted binary precesses differently (preferred frame); centre of mass drifts for unequal masses.

## Results (`binary.py`, out.txt)
| q = m2/m1 | EIH adv/orbit (÷GR) | modem adv/orbit (÷GR) | CM drift EIH / modem |
|---|---|---|---|
| 1e-4 | 0.2077 (1.003) | 0.2139 (1.033) | 2.6e-8 / 5.3e-7 |
| 0.25 | 0.2064 (0.997) | 0.1194 (0.576) | 2.3e-5 / 5.4e-4 |
| 1 | 0.2058 (0.993) | 0.0693 (0.335) | 0 / 0 (symmetry) |

- Test-mass limit: modem matches at 1PN; the extra 3% is of the size of the 2PN term (exact Schwarzschild vs truncated EIH), not checked further.
- **Failed for the rule (prediction held, larger than guessed):** precession falls with the symmetric mass ratio ν = m1m2/M². Fitted by eye: ratio ≈ 1 − (8/3)ν (q = 0.25: ν = 0.16, 1 − 0.424 → 2.65ν; q = 1: ν = 0.25, 1 − 0.665 → 2.66ν). GR at 1PN is ν-independent (EIH reproduces this here to 0.7%). The 8/3 is a fit to two points, owed analytically.
- CM: modem drift 23× EIH's at q = 0.25 (both from a linear fit of the Newtonian CM; EIH's is oscillation leakage). Suggests momentum not conserved at 1PN (action ≠ reaction). Suggestive, not settled: the 1PN CM was not used.

## Boost test (`boost.py`, boost_out.txt; first attempt in out.txt was wrong, see slips)
Equal masses, v_cm = 0.3, Lorentz-composed initial velocities, worldlines transformed to the comoving frame, relative vector at equal comoving time.
- EIH: rest 0.2058, boosted 0.1679 (spread 1.9e-2)
- modem: rest 0.0693, boosted 0.1494 (spread 2.4e-2)
EIH should be unchanged, so the measurement still carries an artifact of about −18% (initial simultaneity neglected; periapsis noise). The modem moves the other way by +115%. **Suggestive of a preferred frame, not quantified.** The clean argument is analytic (by hand): the rule's Lagrangian for body 1 has no v1·v2 or (n·v1)(n·v2) terms, and those are exactly what makes EIH boost-invariant at 1PN, so the rule cannot be boost-invariant at 1PN (in PPN terms, preferred-frame effects; textbook framework, our reading).

## Slips
- First boost run added velocities Galilean-style and measured in the lab frame: EIH gave 0.40 of GR. Measurement artifact (Lorentz contraction biases the coordinate periapsis); withdrawn, replaced by boost.py.
- The first background run was killed when its shell ended, before the boosted cases; rerun in the foreground.

## Limits
Point bodies, instantaneous potentials, self-field dropped, no field energy or momentum, one M/a, one e.

## What it means
The static modem metric is right for one body and right for the force between two (run2122), but "each body rides the other's static metric" is not a dynamics: it loses the ν-dependence and the boost invariance of 1PN gravity. What is missing is the velocity part of the field (a g_0i, gravitomagnetism) and the field's share in the motion. A rule for how u moves is the open step.
