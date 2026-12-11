# G4 — GenerationsAsTurns (pre-run prediction)

## Hypothesis & Prediction (written BEFORE running)
Test two structural routes for three generations as turns:
1. **Reading A (`ring of 5 turned by tick's clock of 5` vs `E9 coil level`):**
   - In E8 (`W_8`), `W^6` (`clocks_mul_eq_W`, `TickIsThreeClocks`) acts as an order-5 rotation on two 2D five-planes (`im P_5`, trace 4) and leaves `24` (`20` roots in `im P_5`) with fixed `W^6` action splitting `Z_5` orbits (lengths `5` or `1`, e.g. 4 orbits of 5 among the 20 moving `P_5` roots + `A_4` arm).
   - Lift to the affine E9 coil (`M3`: `s_9` + E8, null radical `delta = theta + alpha_0`, Kac labels `[1, 2, 3, 4, 6, 5, 4, 3, 2, 1]`? Wait: Bourbaki E8 extended `[1, 2, 3, 4, 6, 5, 4, 3, 2]` with `alpha_0` weight `1` -> exact null vector `c_delta = (1, 2, 3, 4, 6, 5, 4, 3, 2)^T` in extended basis `(-theta, alpha_1..alpha_8)`): under the E9 turn `T_9 = s_0 c_8` (or affine shift by `delta`), **projecting modulo `delta` (`E9 -> E8`) collapses the level shift `k * delta` (`<k * delta, x> = 0`), IDENTIFYING states that differed only by coil level** unless distinguished by an affine level modulo `3` or `5` before projection! Meanwhile on the `E8` ring of `5` turned by `W^6`, **anomaly-free `Z_5` subsets of 3 places** out of `{0,1,2,3,4}` correspond to charge/level-3 sub-selections!
2. **E7 turn of order 12 (`SevensTurnKeepsThree` / Weyl element of `E_7`):**
   - Recall in Bourbaki `E_7`, Coxeter number is `h(E_7) = 18` (`c_7^18 = 1`), and dropping/reflecting one node or turning the `E_7` complement of `alpha_8` / `su(3)` vs `SO(12)` subdiagram produces Weyl turns of order **`12`** (check the exact E7 sub-turns inside `E8` / `E7` Coxeter subsets + `Z_3` sub-orbits of size `3`!).
   - Compare against a random Weyl-element null check (how often a random product of `E_7` simple reflections/commutants has order `12` with three `4`-cycles vs one `12`-cycle on `72` E7 roots).
