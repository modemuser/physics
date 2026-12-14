# Run 2466: quantum and statistical views of gravity

Searched first:
- `python3 scripts/registry.py find CRY-1205` (walk fall law `v^2 = 1 - sin^2 m / sin^2(m N_0/N)` and turn-back `m/(pi - m)`).
- `python3 scripts/registry.py find "S_eq_area_div_four"` (`CRY-870` `dS/dM = 8 pi M` with `T_H = 1/(8 pi M)` hypothesis -> `S = A/4`).
- `python3 scripts/seen.py CRY-1371` (`CRY-1355`, `CRY-1371`, `CRY-1373`, `CRY-1386`: Fierz-Pauli trace subtraction `-1` not derived from `alpha + omega = 1`).
- `python3 scripts/seen.py base_layer_potential` (`thermo.information.base_layer_potential`, `CRY-NEW-17`).

Predictions written before running:
1. Gravity (quantum):
   - On the four-link walk (`cos w = cos m cos q`, `q = kx/2`, `dictionary.walk_omega`), a falling body with conserved far frequency `w = m N_0 / N` has local speed `(v/c)^2 = (dw/dq)^2 = 1 - sin^2 m / sin^2(m N_0/N) = (1 - (N/N_0)^2)(1 - m^2/3) + O(m^4)`, approaching Einstein's `1 - (N/N_0)^2` as `m -> 0`, and turns back at `N / N_0 = m / (pi - m)` (`u_turn = 1 - 2 m / pi < 1` at `N_0 = 1`, strictly outside the horizon).
   - OWED (`CRY-1371`): the spin-2 Fierz-Pauli trace subtraction `c = 1` in `2 Tr(eta dPsi eta dPsi) - c (Tr eta dPsi)^2` (giving monopole `(1 - c)/9 * T^2 = 0`) does NOT follow from `alpha + omega = 1` (4D trace removal `c = 1/2` leaves `(1/18) T^2`, Euclidean `c = 0` leaves `(1/9) T^2`).
2. Gravity (statistical):
   - From `N^2 = 1 - 2M/R`, surface gravity `kappa = (1/2) d(N^2)/dR|_{2M} = 1/(4M)` and horizon area `A = 16 pi M^2`. Taking the Hawking temperature `T_H = kappa/(2 pi) = 1/(8 pi M)` (`CRY-870` put-in hypothesis), integrating `dM = T_H dS` gives `S = 4 pi M^2 = A/4`, beside Tolman `T N = T_inf`.
   - OWED (`CRY-NEW-17`): `thermo.information.base_layer_potential` gives `V_free = -H_p (eps_loc - eps)`, which depends on the particle's phase entropy `H_p` (`0` for `W`, `log2 5` for `e`/`p`, `log2 20` for `nu`), violating the equivalence principle.

Results (all 4 new tests in `tests/spacetime/test_gravity.py` passed after initial `AttributeError`):
- `test_CRY_NEW_273_gravity_quantum_walk_fall`: `sympy` exact + finite-difference match with `dictionary.walk_omega` gives `(v/c)^2 = 1 - sin^2 m / sin^2(m N_0/N) = (1 - (N/N_0)^2)(1 - m^2/3) + O(m^4) -> 1 - (N/N_0)^2`; turns back at `N/N_0 = m/(pi - m)` (`u_turn = 1 - 2m/pi` strictly inside `(0, 1)`).
- `test_owed_no_spin2_graviton_from_trace`: exact `sympy` check of `CRY-1371` shows the monopole average `(1 - c)/9 * T^2` vanishes iff `c = 1` (Fierz-Pauli), whereas 4D trace removal `c = 1/2` leaves `T^2/18` and Euclidean `c = 0` leaves `T^2/9`.
- `test_CRY_NEW_274_gravity_statistical_horizon`: `sympy` exact + `Fraction` checks: `N^2 = 1 - 2M/R` gives `kappa = 1/(4M)` and `A = 16 pi M^2`; with `T_H = kappa/(2 pi) = 1/(8 pi M)` (`CRY-870` put-in), `dM = T_H dS` integrates to `S = 4 pi M^2 = A/4`, beside Tolman `T N = T_inf`.
- `test_owed_entropic_base_layer_violates_equivalence`: `thermo.information.base_layer_potential` scales with phase entropy `H_p` (`W: 0`, `e, p: log2 5`, `nu: log2 20`), not mass.
- `tests/test_sides.py`: ok.
- Classification: `gravity/quantum` (derived from `dictionary.walk_omega` and put-in `N, psi^2`), `gravity/statistical` (derived from `N^2 = 1 - 2M/R` and `T_H = 1/(8 pi M)` put-in of `CRY-870`).
