# Run 1971: the first atom's states in a form a page can draw. Predictions, before running (7 Dec 2026)

Searched first: CRY-1569 (run 1933: hydrogen's shells on the net; levels and shell sizes), CRY-1631 (run 1964: the driven atom, the dipole rule), CRY-1246. On file: levels, multiplicities and cubic labels. Not on file: the states themselves, sorted into s, p, d by the net's own mirrors, for drawing.

Set-up: run 1933's atom unchanged (imported): H = [omega(k) - m] - g K on the body-centred cubic sites of a periodic box, m = pi/4, a_B = 4 links, box L = 64; the 14 lowest states.

P1. The levels reproduce `sims/run1933/res_L64_a4.json` to 1e-6.
P2. The three mirrors x -> -x, y -> -y, z -> -z (symmetries of the net) sort the 14 states by their signs: shell 1: one state (+++); shell 2: one (+++) and three with exactly one minus (the 2p along x, y, z); shell 3: one (+++), three with one minus (3p), three with two minuses (xy, yz, zx) and two more (+++) (the other two of the five 3d). So 1, 1 + 3, 1 + 3 + 5.
P3. <2p_z| z |1s> is not zero; <2s| z |1s> = 0 to 1e-10 (the mirror): only the mix 1s + 2p has a moving centre.
P4. Within a radius of 16 links: more than 0.99 of the norm of 1s and of the 2p, more than 0.95 of the 2s, less for the third shell (I guess 0.6 to 0.9).
P5. A mix of two states with energies E_a, E_b has a density that repeats with period 2 pi/|E_a - E_b| ticks; for 1s + 2p that is about 160 ticks (run 1964: 2p - 1s = 0.0394).
