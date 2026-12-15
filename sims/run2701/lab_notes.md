# run 2701: which neutral doublet members are light? (the Z's invisible width)

Target: `particles/test_particles.py::test_target_the_number_of_light_neutrinos_is_the_pdgs`, PDG
N_nu = 2.9963 +- 0.0074 (particles.measured S007NE), expected failure.

## Searched first

`registry.py find` / `seen.py` with: light neutrino, invisible width, Z width, seesaw, sterile, fourth family,
neutrino Z. Read: CRY-1576, CRY-1622, CRY-1629, CRY-1674, CRY-1695, CRY-1731, CRY-1167, CRY-1227; book
`generations/fourth-and-the-z.tex`, `particle-physics-the-masses/higgs-and-neutrinos.tex`; package
`particles/masses.py` (seesaw_table, seesaw_day, seesaw_spectrum, ring_orbits), `particles/neutrino_table.py`,
`tests/modem/test_seesaw.py` (the modem's E_e, E_o, m^2 = 4 E_e E_o).

What earlier records tried, and what failed:
- counts of pairings (CRY-1576, CRY-1695): every neutral L root pairs with the Z's direction z at 1/2, the fourth
  generation as the three; by the charges 4 (older labels) or 10 (ring); a joining root on {4, X}: 3 disjoint + 6
  sharing a place; two mirrors: 5 orbits; four frames as one body: 1 a kind. None gives 3 without a mass.
- amounts on roots (CRY-1629, CRY-1731): three neutral members massless exactly when one root carries the amount (then
  the generations are degenerate); with all ten amounts two stay massless; nothing makes the others heavy.
- many days (CRY-1674): only exp(a C) spreads the neutrinos by 10^11, and then two heavy and two light, not one and
  three.
- the package's seesaw (CRY-NEW-47, CRY-NEW-52): ring orbit at weight G (put in): light states fall as 1/G; book: one
  orbit 2 massless + 4 light, all four orbits 2 massless + 8 light, a pair at 15(2 - sqrt2) kept.
- no record computes a Z width from masses; none counts the light states weighted by their Z coupling.

## Tested (the test list first)

1. target (exists): Gamma_inv/Gamma_nu = N_nu (PDG), expected failure until reached.
2. facts: the neutral members per family with (Y, T3); Z coupling g = T3 - Q s^2 = T3 for Q = 0; ring roots have
   Y = T3 = 0 and do not couple.
3. light = mass below m_Z/2, with the package's mass laws: (a) the modem's m^2 = 4 E_e E_o against the W's E = 30 and
   m_Z = m_W / cos theta_W (cos^2 = 1 - 15/64); (b) the ring seesaw (masses.seesaw_spectrum) with the Z-weighted count
   N = sum_{i,j light} |C_ij|^2, C = V_light^T P_active V_light.

## Predicted (before computing)

- Z-coupled neutral members: 4 per C1 family set (one per family), 10 on the ring; ring roots 0.
- (a) modem: L has E = 15, p = 3, m^2 = 216, m = 6 sqrt6 = 14.70; m_Z/2 = (30 * 8/7)/2 = 120/7 = 17.14: every neutral
  L root light, count 4 (C1) or 10: not 3.
- (b) seesaw: Z-weighted count about 8 (eight light states, mostly active) plus part of the pair at 15(2 - sqrt2)
  if it counts as light; not 3. The scale of "light" needs m_Z in the table's units: not fixed in the package (put-in).

## Results
Code: `particles/neutrino_table.py` (new block "the Z's invisible width": neutral_members, z_coupling,
modem_mass_squared, modem_z_mass_squared, light_by_the_modem, invisible_count, seesaw_states,
z_weighted_light_count, seesaw_levels, ring_mode_zero_masses). Tests in `tests/particles/test_particles.py`.

1. Z couplings (fact test, passes): g_Z = T3 - Q sin^2 theta_W. All ten neutral L roots: (Y, T3, g_Z) =
   (-1/2, +1/2, 1/2); four of them in the C1 families (one a family). The twenty ring roots: Y = T3 = g_Z = 0.
   Prediction held.
2. The modem's projection (fact test, passes): m^2 = E^2 - p^2 = 4 E_e E_o depends on the name only. Neutral L:
   E = 15, p = 3, m^2 = 216. W root: m^2 = 900; m_Z^2 = 900/(1 - 15/64) = 57600/49. A pair fits:
   4 * 216 = 864 < 1175.5. Every Z-coupled member is light: Gamma_inv/Gamma_nu = 4 (families), 10 (ring).
   Prediction held. No free number in this law, so this is the package's answer today: 4, +135.6 sigma.
3. The ring seesaw (fact test, passes), masses.split's hand rule (without it the light states are pure ring and the
   heavy ones active: the unsplit day mixes hops into the table; first try, discarded).
   - Ring mode k = 0 gets no Majorana mass from any orbit: its two active states keep the Dirac masses of ring|L0,
     m = HALF_DAY (2 -+ sqrt2) = 8.7868, 51.2132, whatever G.
   - Modes +-1, +-2 are conjugate under W^6 and the day is real: their masses come in pairs, and they are the ones
     the seesaw lowers as 1/G (active weight -> 1).
   - Z-weighted count N(mu) = |V_l^T P_L V_l|_F^2 at G = 10^6, for all 15 sets of standing orbits: plateaus 2, 4
     (one orbit) or 2, 4, 6, 8 (two or more) below 15(2 - sqrt2), then +1 at each k = 0 mass, to 10
     (one orbit: 2, 4, 5, 5 or 7, 7 or 9, 9, 10). Never 3.
   - At finite G the count is not whole: G = 1, four orbits, mu between 4.22 and 8.79: N = 3.02 (two pairs partly
     active). A tuned G and a tuned unit would hit 2.9963: two put-ins, a fit. Not done, not adopted.
   Prediction "about 8, not 3" held for large G with two or more orbits; with one orbit the floor is 4.

## Outcome

The target stays an expected failure; its body now computes Gamma_inv/Gamma_nu from the package's free-of-put-ins law
(the modem's projection: 4), and its reason carries the counts above. No law in the package makes three neutral
members light and the rest heavy.

What would be put in, and its price:
- the ring seesaw needs G and the unit (the table's mass at m_Z/2): two put-ins; even then 3 is only reached at
  finite G as a non-whole count tuned to the target (a fit), never as a plateau;
- a plateau of 3 = one conjugate pair + the lighter k = 0 member, 15(2 - sqrt2) (the heavier, 15(2 + sqrt2), is
  3 + 2 sqrt2 = 5.83 times heavier and can sit above m_Z/2), needs exactly one conjugate pair below 15(2 - sqrt2)
  and every other pair above m_Z/2, with m_Z/2 between 15(2 - sqrt2) and the next level; the ring orbits do the
  opposite (they lower every pair together, as 1/G). So it would need a mass term that lifts three of the four conjugate pairs
  (the ten active states: 2 in k = 0, 2 in each of k = +-1, +-2) and not the fourth: a new concept, to be discussed, not added.

## Slips, limits

- The singular vectors are the table's column side (the left-handed inputs, mass_tables' convention); the count
  is invariant inside a degenerate level, checked by cutting only between levels.
- The modem's mass (216 for L, 36 for e, 900 for W) is the chronon's projection, not a measured particle mass; its use
  here is the brief's "mass law at the modem", compared with the Z built in the same units.
- Not in Lean. No record written (this repo's registry is the caller's).
