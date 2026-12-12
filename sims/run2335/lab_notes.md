# Run 2335: let the protons go
Tom: "you placed 2 protons and held them at the distance R apart. Did you ever let go? Because it needs to be stable
without being held." In run 2334 they were held: E(R) is the electrons' energy at fixed R. A minimum is a place with no
force, -dE/dR = 0, and a pull back from both sides; it is not yet stability. Let go, the protons move with their mass,
and in quantum mechanics they cannot rest at the bottom: the molecule holds only if its lowest vibration fits in the well.
## Searched
registry 'vibration molecule', 'Born Oppenheimer' (none); 'proton mass ratio': CRY-346 (m_e/m_p an open target).
config: mass_ratio_mp_me = 1836.15, put in.
## Method
The protons move on E(R) from run 2334 (singlet, axis points, cubic spline), reduced mass mu = m_p/2 = 918.08 m_e (the
put-in ratio). Units: a stands for the Bohr radius and |e_1s| for half a Hartree (the net's hydrogen sets both). Holding
the protons while the electrons settle (Born-Oppenheimer) is accurate to order m_e/m_p; it is an approximation, counted.
- classical: released at rest at R = 1.2 a, R'' = -(1/mu) dE/dR, integrated.
- quantum: -(1/(2 mu)) u'' + E(R) u = W u for J = 0 on R in [0.53, 5.35] a; levels below the dissociation limit 0.
## Predicted
L1. Released, the protons swing between two turning points about R_e and do not fly apart.
L2. The ground vibration lies far below the limit: zero-point energy near 0.02 |e_1s| (measured: 2179 cm^-1 = 0.020
    |e_1s|) against a well of 0.19: bound when let go.
L3. The well is shallower than the measured (0.19 against 0.35), so its vibration is softer: omega_e below the measured
    4401 cm^-1, between 3000 and 4400; fewer bound levels than the measured 15, between 8 and 13.
## Results (molecule.let_go; test_molecule.test_let_go_the_protons_swing_and_stay_bound)
- L1 HELD: released at rest at 1.2 a, the protons swing between 1.200 and 1.898 a (R_e = 1.48 a) and stay.
- L2 HELD: 9 bound vibrational levels; zero-point 0.0165 |e_1s| = 1812 cm^-1 (measured 2179), D_0 = 0.176 |e_1s|.
  Let go, the molecule holds by a wide margin.
- L3 HELD: omega_e = 3789 cm^-1 (measured 4401), softer as predicted; 9 levels against 15, in the predicted band.
  First gaps 3365, 3096, 2832 cm^-1 (measured 4161, 3926, 3696): the levels close up toward the top, as a real
  anharmonic well does.
## Limits
Born-Oppenheimer (protons held while the electrons settle, good to m_e/m_p); J = 0 only; m_p/m_e put in; the curve's
tail past 4.3 a carries the box's images (+0.004), which touches only the top levels. The shallow depth is run 2334's.
