# Run 2317: the ring roots' own mass and the seesaw
Asked to proceed with run 2317 (12 Dec). Run 2316 left the neutrino with Dirac masses of the electron's size (15(2 +- sqrt2) at
the ends), paired with the ring roots. Measured neutrinos are lighter by many orders.
## Searched
registry/seen: "seesaw", "neutrino mass", "right-handed neutrino", "Majorana". Found CRY-157 (open: type-I seesaw
asymptotics among generation counts, old labels), CRY-349 (open target: Delta m^2_21 / Delta m^2_31 and the scale),
CRY-1203 (a root's two hands are a vector-like pair: which blocks are masses is not given by the roots alone). New
here: the ring roots as the neutrino's partners in the one label set, with the lifted tick.
## What is tested
Neutral fermions: nu = L(0) (10 roots), N = ring (20 roots). Standing: the doublet (neutral L and Lbar, amplitude g)
and a ring orbit of S^6 (amplitude G; the ring orbits are the only orbits the full tick keeps, run 2315). The 30 x 30
day on nu + N, split into blocks nu x nu, nu x N, N x N, and its singular values as G/g grows.
Seesaw means: 10 states of size ~ G (heavy) and light states falling as g^2/G (slope -1 in log-log).
## Predictions
R1. With the doublet alone, nu x nu and N x N are zero: pure Dirac (seen in run 2316), no light state.
R2. Signed stillness is empty: M v = 0 for every standing set (antisymmetry), so it selects nothing.
R3. A ring orbit standing fills N x N (ring + ring = ring) and also nu x nu (ring + L(0) = L(0): a family hop), both
    of size G. Then the would-be light states also get a mass of size G and the seesaw FAILS, unless the hops cancel
    over a day. Confidence low either way.
R4. The ring orbit also hops the charged leptons and quarks between families (run 2315): a source of family mixing.
    Recorded here, measured only by block norms.
## Results (`out.txt`, `check.txt`; tests/test_masses.py::test_the_ring_gives_the_neutral_sector_a_seesaw)
- R1 HELD: the doublet alone gives only nu x N (|.| = 116); nu x nu and N x N are zero.
- R2 HELD (by algebra): M v = 0 for every standing set in the signed count; stillness selects nothing. The selection
  of run 2315 by stillness rested on the unsigned count, already withdrawn.
- R3 FAILED: one ring orbit at weight G gives the 30 x 30 neutral day 22 states of size ~G and 8 light ones: 2 exact
  zeros and 6 that fall exactly as 1/G (G = 10, 100, 1000: 0.571, 0.0573, 0.00573; then 1.445 x2, 2.10 x2, 3.77 at
  G = 10, each /10 per decade): the type-I seesaw shape m_light ~ m_D^2 / M. The ring's family hops on nu did not
  spoil it: the ring orbit's day has an 8-dimensional kernel on nu + N, and the light states sit there at second
  order. The four ring orbits differ only in the middle values; all four standing at once leave 2 zeros and 2 falling.
  Light values times G (one orbit, G = 1000): 5.73, 14.55 x2, 21.52 x2, 39.27 (digits only; not compared with
  measurements).
- R4 and the check: in every charged table (e + L(-1), d + Q(-1/3), u + Q(2/3)) the ring orbit's day has NO kernel:
  every state there grows as G. Read as masses, a heavy ring would make every charged lepton and quark heavy.
## Reading
The seesaw shape is the neutral sector's alone, and it holds only if the same-name blocks are read the textbook way:
on a neutral field (nu, N) a same-name pairing can be a Majorana mass; on a charged field it cannot (it would carry
charge 2), so there it is a family hop (kinetic mixing), not a mass. With that reading: the charged masses keep their
run 2316 values for any G, the ring's hops on them are family mixing, and the neutrinos are light by the seesaw.
Without it the ring cannot be heavy. Which pairings are masses is the question CRY-1203 left open (a root's two hands
are a vector-like pair). The one way forward: give the machine's hand, so that a mass pairs opposite hands and a hop
one hand, and check that it makes this split.
Light-state count: one orbit gives 8 light (2 massless), all four orbits 4 (2 massless); three light neutrinos are
observed. Not settled here.
Ported 13 Dec: the logic now lives in physics.particles.feynman.standing_orbits and physics.particles.masses (standing_doublets, ring_orbits, mass_tables, dirac_masses, seesaw_*) (tests in tests/test_masses.py).
(Their scripts imported _six_orbits from tests/test_masses.py, now feynman.standing_orbits: they ran on the commit their notes name.)
