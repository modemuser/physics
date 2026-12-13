# Run 2316: the sweep: every route to the masses at once
On run 2315's two ways forward (12 Dec): there should always be one obvious way, so there is no fork but a broom;
sweep them all.
Searched: as run 2315 (same subject, same words; nothing in the registry; runs 2299 to 2315 are the earlier work).
## What is swept
U = the neutral L orbits (H_d), the neutral Lbar orbits (H_u), and both. For each:
1. Stillness, signed and unsigned: the standing vector v = sum c_h e_h (amplitudes carried by the tick) under its own
   corners: M_U v. Run 2315 counted pairs unsigned; signed, the pair (a, h) and (h, a) give eps(a,h) + eps(h,a) = 0
   (antisymmetry of the bracket: [v, v] = 0).
2. Both directions of every mass block: a line u meeting a standing root can become Q (u + L = Q), as well as Q
   becoming u (Q + Lbar = u). In the Standard Model one doublet gives the up quark its mass through its conjugate
   H~ = i sigma_2 H*. Blocks read: e<->L(-1), d<->Q(-1/3), u<->Q(2/3), L(0)<->ring, both orders.
3. Higher orders: the day of M_U^n (n = 1..3) on the up block, for H_d alone.
## Predictions
Q1. Signed: M_U v = 0 exactly for H_d + H_u (both stand still together); unsigned: not zero (run 2315's count).
Q2. With H_d alone the reversed up block (Q(2/3) row, u column) is filled: one doublet gives u, d and e, as the
    Standard Model's H and H~. Confidence moderate: depends on which names this label set calls u and Q.
Q3. With H_d alone the forward up block (u row, Q column) is zero at every order (hypercharge: k L corners shift Y by
    -k/2, the block needs +1/2).
Q4. If Q2 holds, the up masses from H_d's reversed block equal the up masses from H_u's forward block (the tick
    relates L and Lbar), with the same three k = 0 zeros.
## Results (`out.txt`; tests/test_masses.py::test_one_doublet_gives_every_mass)
- Q1 HELD: H_d + H_u standing together: signed M v = 0 exactly, unsigned |M v| = 120. In the signed count the cross
  meetings cancel pair by pair (eps(a,h) + eps(h,a) = 0, i.e. [v, v] = 0): both stand still together. Run 2315's
  "never both still" came from the unsigned count and is WITHDRAWN.
- Q2 HELD: H_d alone fills the reversed up block (u + L = Q(2/3)): up masses 15 tan(2pi/5) x6, 15 tan(pi/5) x6,
  0 x3, the same as H_u gives forward. It also fills the reversed ring x L(0) block (the neutrino's Dirac pairing).
- Q3 HELD: the forward up block stays zero for H_d at orders 2 and 3.
- Q4 HELD: H_d reversed = H_u forward, block by block; H_d + H_u gives the same values both ways.
## Reading
One doublet, not two. The neutral Lbar roots are the negatives of the neutral L roots: standing L and standing Lbar
are one standing doublet and its conjugate, the Standard Model's H and H~ = i sigma_2 H*. Read in both directions, the
neutral L alone gives every mass (run 2315 read one direction and saw two doublets; that reading is WITHDRAWN).
From the one standing doublet, with the lifted tick, all in units of 15:
       electron   sqrt10,  tan(2pi/5) x2,  tan(pi/5) x2
       down       the electron's, per colour (m_d = m_e)
       up         tan(2pi/5) x6, tan(pi/5) x6, 0 x3 (no k = 0 mode)
       neutrino   Dirac with the ring roots: 2 + sqrt2, 3.13465 x2, 2.67413 x2, 2.57801 x2, 0.61391 x2, 2 - sqrt2
                  (the middle values in digits only)
## Open, in sweep order
- The neutrino's Dirac masses are of the electron's size; the observed ones are far lighter. The ring roots, the
  neutrino's partners, move one another (ring + ring = ring, run 2315): if that gives them a large mass of their own,
  the light neutrino is the seesaw (m_nu ~ m_D^2 / M_ring). The seesaw (12 Dec) points here. Next to sweep.
- The up quark's three k = 0 zeros; the relative size of the up, down and electron masses (all from one coupling here,
  so only the lens and the aim can split them).
Ported 13 Dec: the logic now lives in physics.particles.feynman.standing_orbits and physics.particles.masses (standing_doublets, ring_orbits, mass_tables, dirac_masses, seesaw_*) (tests in tests/test_masses.py).
(Their scripts imported _six_orbits from tests/test_masses.py, now feynman.standing_orbits: they ran on the commit their notes name.)
