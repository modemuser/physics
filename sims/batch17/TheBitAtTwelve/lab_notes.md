# B12 `TheBitAtTwelve` — Lab Notes

## Setup & Questions
- Spine section: `Two counts` (`CRY-1171`, `CRY-1194`, `B5`, `A7`).
- Compile one verified, self-contained summary script and ledger at `E_12`:
  1. The closing root `gamma` (`theta_8 + n_j` / highest root of `E_8` vs complement `E_12` link roots `n_0..n_3` and closing node `s_11`), and `det C_12 = -3`.
  2. The hub-less turn `H_12` (removing the hub node `3` / taking the bipartite or hub-less Coxeter cycle in `E_12`, order `18 = lcm(2, 3, 9)`, `9` objects on the arm ring, plus the `E_12` rings of `9`).
  3. The four outward ticks `T_0..T_3` on `E_12` (`T_j a = W a + g(a) n_j`): verify across all `240` `E_8` roots and all `j = 0..3` that uniform background bit share is `114/240 = 19/40 = 0.475` (`alpha = 21/40`, `u = -1/20`) and mean `g^2` is `120/240 = 1/2` (`u = 0`).
  4. The rings of nine (`p = 9` subblock of `H_12`, and `E_12` root orbit/ring lengths divisor `9`): verify `omega_4 = (2/9)(rho - rho_L)`, `||eps_5 - theta||^2 = 2/9`, and `alpha * omega = 2/9` at thirds `(1/3, 2/3)` occurring at `E_12` rings of nine (cross-checked against `A7` and `B5`).

## Predictions (written BEFORE running `run.py`)
1. `H_12` has exact order `18 = lcm(2, 3, 9)`, fixes one timelike vector of norm `-18`, and cycles `9` objects of the arm ring (`5 + 4`) with Gram `delta_ab - 1/9` (`eps_5 - theta` squared norm `= 2/9`, matching Lean `A7`).
2. Each of the four ticks `T_0..T_3` writes bit `g(a)` to link `n_j` (`114/240 = 19/40` nonzero bits -> `(alpha, omega) = (21/40, 19/40)`, `sum g^2 / 240 = 120/240 = 1/2`), identical across `j = 0, 1, 2, 3`.
3. Over `E_12`'s `9`-element `H_12^2` ring (Wait: `H_12^2` has order `9`, `H_12` order `18`!), `sum_{t=0}^8` gives the `1/3, 2/3` partition whose share product `alpha * omega = 2/9` matches `||eps_5 - theta||^2 = 2/9`.

---
## Results / Slips / Limits (recorded after run `exit 0`)

- **`E_12` structure (`det C_12 = -3`):** Closing root `gamma_A8 = -(alpha_4 + ... + alpha_11)` has `norm^2 = 2`. Hub-less turn `H_12` has exact order `18 = lcm(2, 3, 9)` and unique fixed vector `[6, 9, 12, 18, 16, 14, 12, 10, 8, 6, 4, 2]` of squared norm `-18`.
- **Arm ring of nine & `||eps_5 - theta||^2 = 2/9`:** The `9` `A_8` arm objects `eps_1..eps_9` (`Gram = I - J/9`) are cycled monotonically by `H_12` (`[8, 0, 1, 2, 3, 4, 5, 6, 7]`). Specifically `eps_5` splits as `(eps_5)_E8 - 1/9 (n_0 + n_1 + n_2 + n_3)` with **`||(eps_5 - theta)||^2 = 2/9`** exact (`eps_1..4` have `20/9`, `eps_6..9` have `38/9`; `||(eps_5)_E8 - theta||^2 = 10/27` because `||-theta/9_perp?||` = `-12/81 = -4/27` link norm subtracts). Matches Lean `A7` (`TheArmsObjectIsTwoNinths.lean`).
- **Four outward ticks `T_0..T_3` on `E_12`:** Identically for every `j = 0, 1, 2, 3`, `114/240 = 19/40` roots carry a nonzero bit (`alpha = 21/40`, `u_plain = -1/20`), and `mean(g^2) = 120/240 = 1/2` (`u = 0`).
- **Rings of nine (`p = 9`):** Thirds `(3/9, 6/9) = (1/3, 2/3)` give `alpha * omega = 2/9` identically; `p = 7` gives `10/49 = 0.20408` and `p = 10` (`E_13`) gives `21/100 = 0.21000`. All predictions confirmed.
- **Slip/Limit:** `B12` collects exact Cartan/tick arithmetic at `E_12`; dynamical interpretation of `2/9` as a Koide radian angle remains a put-in (`A7`, `B15`).
