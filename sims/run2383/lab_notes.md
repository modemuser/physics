# run2383: the whole machine through one modem angle: the screen, and whether one number makes every row exact

## Searched first
CRY-NEW-156 (nuclei at x_d = 7/8), CRY-NEW-158 (1/alpha = 120/(1 - u^2)), CRY-NEW-165 (6 pi^5), CRY-NEW-168 (neutron
step), CRY-NEW-171? none. modem.projection.fine_structure is the only modem map in the package so far.

## What is tested
The machine: x_d = 7/8, s = 1/4, kappa = m c^2/24, m_p/m_e = 6 pi^5, m_n - m_p = 3 m_e - light, alpha_em through the
modem at one angle u: alpha_em = (1 - u^2)/120. Two screens: u = -1/4 (the hinge, no perspective: 1/128) and the one
u that makes alpha_em exact (u^2 = 0.124318). Every row: d, t, He-3, He-4, a_t, m_p/m_e, m_n - m_p, alpha_em.
## Predictions
P1. No single u makes every row exact: the angle moves only the rows that carry alpha_em (He-3, He-4 by their light,
    the neutron step by its light); t and d do not move, and they miss with opposite sign to He-4.
P2. The angle that makes alpha exact makes the neutron step better (more light at 1/128 makes it worse).

## Results (out.txt; screen.py)
Screen at the hinge (u = -1/4, 1/alpha = 128): d -1.30%, t -1.74%, He-3 -0.99%, He-4 +1.06%, a_t +1.57%,
m_p/m_e -0.002%, m_n - m_p -3.75%, 1/alpha -6.59%.
Screen at the one angle that makes alpha exact (u = -0.35259): d -1.30%, t -1.74%, He-3 -0.39%, He-4 +1.24%,
a_t +1.57%, m_p/m_e -0.002%, m_n - m_p -2.28%, 1/alpha exact.
P1 HELD: the angle moves only the rows that carry alpha (He-3, He-4, the neutron step); d and t do not move and miss
with the opposite sign to He-4. P2 HELD: the exact-alpha angle improves the neutron step (-3.75% to -2.28%) and He-3
(-0.99% to -0.39%) and worsens He-4 slightly (+1.06% to +1.24%).
The most general single perspective on energies (one factor lam on all of them) cannot help either: the ratios
t/d, He-3/d, He-4/d are blind to it and miss by +0.45%, -0.91%, -2.51% (model 3.796, 3.501, 13.047 against 3.813,
3.469, 12.720); the best lam = 1.0056 leaves -0.75, -1.19, +0.16, +1.80 per cent.
So: one angle makes alpha exact and helps the rows that carry alpha; the nuclear residuals are in the machine's own
readings (x_d = 7/8, the pull per pair, s = 1/4), not in a perspective. m_p/m_e = 6 pi^5 is the one row already
within 2e-5, and no angle touches a ratio of masses.
