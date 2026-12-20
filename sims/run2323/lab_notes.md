# Run 2323: the swap sign from the sixteen's fermion modes and each place's parity
The aim: move psi(x2, x1) = -psi(x1, x2) (physics.config law_pauli_antisymmetry, borrowed) to found, for the electron
cloud. New relative to run 2322 (not a grading of E8's bracket), CRY-766 (two fermion modes on one sixteen, Lean),
CRY-785 and CRY-2043 (the exchange rule at two places pins only the spin part and has no same-spin pairs).
## Searched
As run 2322; plus the Lean file of CRY-766 (Physics/SpaceTime/PauliOnTheSixteen: modeA = (hatT2 + i hatT3)/2, modeB =
(hatT0 hatT2 + i hatT1 hatT3)/2 on Weil16's Basis B) and the walkers' guide (physics.matter.manybody._psi_t_1e_he_li:
the signs of the triplets and singlets written by hand).
## Put in for this run
- Each place of the net carries one sixteen with its two modes; the two modes read as the electron's two spin states (a
  reading, CRY-785's second factor).
- The places are taken in one fixed order (Jordan-Wigner); the parity of a place is (-1)^(N_A + N_B), the hand of run
  2319 at that place.
## Predicted
F1. On the sixteen, modeA and modeB satisfy the full CAR with each other ({a, b} = {a, b^dagger} = 0), and the place's
    parity (1 - 2 n_A)(1 - 2 n_B) anticommutes with both modes (expected: it equals Weil16's matter parity P_F up to sign).
F2. With c_(x,s) = (prod_(y<x) P_y) m_(x,s), the modes at different places anticommute exactly: {c_(x,s), c_(y,t)^dagger}
    = delta_xy delta_st, {c, c} = 0, checked on nets of 2 and 3 places (16^3 = 4096 states).
F3. For electrons put in spin-orbitals by these modes, the amplitude <vac| c_(xN,sN) .. c_(x1,s1) |Phi> equals the
    determinant det[phi_k(x_j) delta(s_j, sigma_k)] on random orbitals: the Slater determinant, with
    amplitude(x2 s2, x1 s1) = -amplitude(x1 s1, x2 s2) for every spin, same-spin pairs included (CRY-2043's gap).
F4. The singlet (1s up 2s down - 1s down 2s up) gives a spatially symmetric amplitude, the triplet an antisymmetric one;
    the walkers' guide rebuilt from this function equals the hand-written guide on every configuration (to 1e-12), so
    helium's and lithium's energies stay those of runs 2264 and 2270 (Li 2S -20.238 +/- 0.009 Ry, He 1s2s 3S -4.863 +/-
    0.002 Ry at alpha = 0.10).
F5. Not found here: why the places are ordered (the put-in above), and why a place's two modes are spin.
## Results (physics.quantum.fermions; tests/test_fermions.py; run.py, out.txt)
- F1 HELD with one slip: modeA and modeB (from Weil16's integer matrices) satisfy the full CAR, also with each other
  ({a, b} = {a, b^dagger} = 0, error 0.0); the place's parity (1 - 2 n_A)(1 - 2 n_B) anticommutes with both. Slip: it
  is NOT Weil16's matter parity P_F (it differs from P_F and from -P_F): the expectation was wrong.
- F2 HELD exactly: on three places (4096 states) {c_(x,s), c_(y,t)^dagger} = delta delta and {c, c} = 0 (error 0).
- F3 HELD: <vac| c .. c |Phi> from the modes equals det[phi_k(x_j) delta(s_j, sigma_k)] (1e-10, random orbitals);
  swapping two electrons flips it for every spin; two same-spin electrons at one place give 0.
- F4 HELD: the walkers' guide (matter.manybody._psi_t_1e_he_li) now calls fermions.amplitude for every signed state
  (He 1s2s and 1s2p triplets and singlets, Li 2S, 2P, 4S); on 5,000 random configurations a state it equals the old
  hand-written guide to 6e-16, so the walks, and helium's and lithium's energies and clouds, are those of runs 2264 and
  2270 unchanged. Triplets and same-spin pairs flip under the swap, singlets and the bosonic three do not.
- Ledger: law_pauli_antisymmetry moved from borrowed to found (found_by test_fermions); borrowed 9 -> 8, found 1 -> 2.
## What is put in, and what is open (F5)
- Put in: one order of the places (Jordan-Wigner). Read: a place's two modes as the electron's spin up and down.
- Not shown: why the places are ordered; why a place's two modes are spin; feynman_kac's exact two-electron grid sectors
  still state the consequence (singlet spatially symmetric, triplet antisymmetric) directly rather than calling the
  modes.
## Added the same day: the put-in and the reading as code
- The order of places is put in as the machine's counting order (fermions.machine_order; config place_order, kind 'put
  in'). Every one of the 6 orders of three places gives the same amplitudes (difference 0.0): the put-in carries no
  number.
- The spin reading is code (fermions.place_spin, net_spin): S+ = up^dagger down, S- = down^dagger up, S_z = (n_up -
  n_down)/2 close as su(2) exactly; S^2 = 3/4 on a singly occupied place, 0 on an empty or full one; two electrons put in
  by the modes as the triplet have S^2 = 2, as the singlet 0. What is left of the reading: that this su(2) is the spin
  that turns with space (the chronon's quarter turns), not shown.
