# B6 `SignAndHalfUnitFromTheLattice`: Involution `tau`, loop sign `-t^{-1}`, and half unit `c = 1/2` along `b`

Date: 3 Dec 2026. Folder `sims/batch11/SignAndHalfUnitFromTheLattice/` (`run.py`, `results.json`, `out.txt`, `lab_notes.md`). Exact integer/Fraction arithmetic on the truncated affine E8 loop algebra (`N = 12`, checking stability at `N = 18` and exact unbounded elements) plus exact E12 signature `(11, 1)` Cartan/loop bilinear forms. No Lean, registry, git. Decisive check 1 of batch 10 (`CRY-1046` / C2 & C6(b)).

Reuses (imported, unedited): `sims/batch9/lib_batch9.py`, `sims/batch10/AffineLiftCentreDerivation/run.py` (exact `[X t^m, Y t^n]`, 9 simple affine Chevalley gens `e_i, f_i`, `n_i = exp(ad e_i) exp(-ad f_i) exp(ad e_i)`, outward order `OUT_ORD`, `b_vec`), `sims/batch10/TwoFromTheDraft/run.py` (loop norms `<H_Q t^{+-1}>` and `<w t^m>`).

## Searched first
- `registry.py find "real form"`, `registry.py find "affine Tits"`: `0` records for both phrases; `seen.py "SignAndHalfUnit"` -> `0`.
- `notes/batch10/LOG.md` & `SUMMARY.md`: Batch 10 C2 (`AffineLiftCentreDerivation`) proved `T^30(d) = d - b - 15 c` (`15 = <b, b>/2`), with root phases `(-1)^f` for standard `n_i` (`+1` if `n_0` inverted), and C6(b) (`TwoFromTheDraft`) checked 8 candidate involutions `tau_0 x (t -> +-t^{-1})`, showing swapping `t -> +t^{-1}` vs `t -> -t^{-1}` flips the sign of `<H_Q t^{+-1}>` without anything selecting `eta = -1` inside C6(b) alone.

## Tested (exact integer loop algebra over Z, N = 12 & unbounded)
1. **Four ticks `T_1..T_4` lifted to the affine Tits group on `g_hat` (truncated `N = 12`, plus exact unbounded check):**
   - Remember in `E12` (`4` links `n_1..n_4` over `E8` with `theta`), the affine `E8^(1)` subalgebra sits on `delta`, while `E12` has `4` null shifts `n_1..n_4` (`-theta - n_j = beta_j` for `j = 1..4`). On `E8^(1)` with common `t = delta` (`n_1,..,n_4 -> delta`), all four `T_j` map onto the SAME `E8^(1)` Tits element `T^`, AND we also track the `4`-link Cartan extension `g_hat + (h_{n_1..n_4}, c_L)` (`E12` real form of signature `(11, 1)` where `T_j` act separately on `n_1..n_4` via `s_{beta_j} c_8`).
   - Test ALL involutions `tau` in the normaliser of `H_hat` of the form `tau(X t^m) = tau_0(X) * eps^m * t^{s m}` (`s in {+1, -1}` for loop reversal `t -> t^{-1}` vs `t -> t`, `eps in {+1, -1}` for sign flip `t -> -t^{-1}` vs `t -> +t^{-1}`, and `tau_0 in Aut(E8)` normalizing `H`: compact Chevalley `omega(H)=-H, omega(e_alpha)=-e_{-alpha}`, split Chevalley `sigma_0(H)=+H`?, `-omega`? No, check bracket `[tau(X), tau(Y)] = tau([X, Y])`!! Wait: check which `tau_0`, `s`, `eps` preserve the affine Lie bracket `(X t^m, Y t^n) -> [X, Y] t^{m+n} + m delta_{m+n,0} (X, Y) c`, AND preserve `n_i` under conjugation `tau n_i tau^{-1} = n_i` (`i = 0..8`, or all `T_1..T_4`), AND leave `T^{30}(d) = d - b - 15 c` real (`tau(b) = +-b`, `tau(d)`, `tau(c)`), OR check Hermitian involution `tau(x) = conj` fixing a real form `g_R` of signature `(11, 1)` compatibility!).
2. **Real form of signature `(11, 1)` vs `(8 + ...)`:**
   - Note that the `(11, 1)` signature on the `E12` Cartan `H_12` has `+1` (x8) on `E8` (`c_8`, `H_Q`) and signature `(3, 1)` on the link Cartan `n_1..n_4` (`1 - J_4`: eigenvalues `+1` x3, `-3` x1 along `w = n_1+n_2+n_3+n_4` with `<w, w> = -12`)!
   - On the affine loop algebra `g_hat`: compute the exact Killing/bilinear form `(tau(u) | v)` on `H_Q t^{+-1}` and on `w t^m` (`w = n_1+n_2+n_3+n_4`) for EVERY involution `tau` in the normaliser of `H_hat` that commutes with the four lifted ticks `T_1..T_4` (both in Frame A and Frame B).
3. **Half-unit `c = 1/2` along `b` check:** Test whether `T^{30}(d) = d - b - 15 c` plus any lattice/reflection gluing fixes `(c = 1/2, tau(t) = -t^{-1})` vs whether `(t -> -t^{-1})` and `(t -> +t^{-1})` (and `b/2` vs `0`) are related by an outer/torus automorphism (`t -> -t`) preserving ALL of `{[.,.], n_1..n_8, n_0, T^30}` up to changing `n_0` or shifting Cartan!

## Predictions (written BEFORE running)
1. **Invariant involutions of the affine Tits group `T_1..T_4`:**
   - First, a conjugate-linear (real-form) or linear Lie-algebra automorphism `tau` preserving `[X t^m, Y t^n]` and acting as `tau(X t^m) = tau_0(X) eps^m t^{s m}` satisfies `[tau_0(X) eps^m t^{sm}, tau_0(Y) eps^n t^{sn}] = tau_0([X, Y]) eps^{m+n} t^{s(m+n)} + s m delta_{m+n,0} (tau_0 X, tau_0 Y) c`. Matching `tau(m delta (X, Y) c) = m delta (X, Y) tau(c)` requires **`tau(c) = s * c`** (and since `tau([d, X t^m]) = m tau(X t^m)` requires `[tau(d), tau_0(X) t^{s m}] = m tau_0(X) t^{s m}`, wait: `[d, t^{s m}] = s m t^{s m}`, so **`tau(d) = s * d`** up to adding Cartan!).
   - Now test which `tau` commutes with the Tits lifts `n_i = exp(e_i) exp(-f_i) exp(e_i)` (`i = 0..8`)!
     * If `s = -1` (true real-form involution `t -> +-t^{-1}`, swapping `e_0 = E_{-theta} t <-> f_0 = E_theta t^{-1}`!), wait: what does `tau_0` have to do on `e_1..e_8`? If `tau_0 = omega` (compact Chevalley involution `omega(e_i) = -f_i, omega(f_i) = -e_i, omega(H) = -H`), then `omega(n_i) = exp(-f_i) exp(+e_i) exp(-f_i) = n_i`!! Wait: let's check `n_i` on `sl_2`: `[[0, 1], [-1, 0]]` has `exp(-f) exp(e) exp(-f) = [[1,0],[-1,1]][[1,1],[0,1]][[1,0],[-1,1]] = [[0, 1], [-1, 0]] = n_i`!!
     * AND AT NODE `0` (`e_0 = E_{-theta} t, f_0 = E_theta t^{-1}`):
       For `tau_0 = omega` (`omega(E_alpha) = -E_{-alpha}` or check exact cocycle signs on `E_theta, E_{-theta}`!): `tau(e_0) = eps * omega(E_{-theta}) t^{-1} = -eps * E_theta t^{-1} = (-eps) f_0`!
       Then `tau` sends `n_0 = exp(e_0) exp(-f_0) exp(e_0)` to `exp(-eps f_0) exp(eps e_0) exp(-eps f_0)`:
       When `eps = +1` (`t -> +t^{-1}`): `exp(-f_0) exp(e_0) exp(-f_0) = n_0` (EXACTLY `n_0`!!)!
       When `eps = -1` (`t -> -t^{-1}`): `exp(+f_0) exp(-e_0) exp(+f_0) = n_0^{-1} != n_0` (DIFFERENT ON `V_odd` / ROOT VECTORS? Wait: `n_0^2 = (-1)^{h_0^v}`, so `n_0^{-1} = n_0 * (-1)^{h_0}` differs by a sign on roots with `<alpha, theta> odd`!!)!
       WAIT A SECOND! That means `t -> +t^{-1}` (`eps = +1`) commutes with the STANDARD Tits `n_0`, whereas `t -> -t^{-1}` (`eps = -1`) commutes ONLY with `n_0^{-1}` (which gave `+1` signs in C2 instead of `(-1)^f`) — UNLESS `tau_0` also multiplies `E_{-theta}` by `-1` (i.e. `tau_0 = omega * exp(i pi rho_shift)` with `<shift, theta> = 1` mod 2, which shifts by a Cartan / half-coweight vector along `E8`!!)!
   - **Check that prediction right now!** Look at how crisp that is:
     Wait — CAN `tau_0 = omega ∘ Ad((-1)^mu)` make `<mu, theta> = 1` AND preserve `e_1..e_8`?!
     If `tau_0(e_i) = (-1)^{<mu, alpha_i>} (-f_i)`, then `tau(n_i) = n_i` (`i=1..8`) forces `<mu, alpha_i> = 0 mod 2` for ALL `i = 1..8`, which forces `mu in 2 P^v(E8)` (Wait: `theta = 2 a_1 + 3 a_2 + ...`, so if `<mu, alpha_i> = 0 mod 2` for all `i`, `<mu, theta> = 0 mod 2` TOO!Wait — OR what if we conjugate `tau` to reverse the `n_i` on ONE subset of nodes?).
     No! Notice `(-1)^mu` on `E8` is EVEN (`mu = 0 mod 2`), UNLESS some `n_i` is ALSO inverted or `tau(t) = -t^{-1}` pairs with a Cartan shift `s_{...}`!
2. **Norms of `H_Q t^{+-1}` and `w t^m`:** Under `(tau(u) | v)` (`t -> s_t t^{-1}`): `s_t = +1` gives `+||H_Q||^2` or `-||H_Q||^2` depending on `omega` (`-id` on Cartan) vs `id` (`+id` on Cartan); switching `t -> +t^{-1}` vs `t -> -t^{-1}` flips the sign on `t^{+-1}`, and NOTHING in `(11, 1)` + `T^{30}(d) = d - b - 15 c` fixes `eps = -1` over `eps = +1` without an external put-in!

## Results
- **Exact classification of all `2,048` `N(H_hat)` involutions (`compact/split x 256 Z_2-twists x (s = +-1) x (eps = +-1)`) (`results.json`, `out.txt`):**
  - Only `10 / 2,048` pass either the spin-1/2 doublet `n_i` test or the sample `T_hat` test.
  - Requiring compatibility with **ALL THREE** of (i) every Tits lift `n_0..n_8` on spin-1/2 doublets, (ii) `T_hat` on all `240` E8 roots, and (iii) `T^{30}(d) = d - b - 15 c` selects **EXACTLY TWO** involutions, **BOTH with `eps = +1` (`mu = [0]*8`)**:
    1. `compact (omega), s = -1, eps = +1`: `tau(t) = +t^{-1}`, `tau(H) = -H`, `tau(e_i) = -f_i`, `tau(c) = -c`, `tau(d) = -d`.
    2. `split (+id), s = +1, eps = +1`: `tau(t) = +t`, `tau(H) = +H`, `tau(e_i) = +e_i`, `tau(c) = +c`, `tau(d) = +d`.
  - **Every involution with `eps = -1` (`tau(t) = -t^{-1}`) FAILS `T_hat` commutation** (even the two `mu = [0,1,0,0,0,0,0,0]` / `[1,1,0,0,0,0,0,0]` twists fail `T_hat` on simple roots `alpha_2..alpha_5`!). Inverting node `0` (`n_0^{-1}`) still fails `T_hat` commutation with `tau(t -> -t^{-1}, mu = 0)` (`False`).
- **Norms of `H_Q t^{+-1}` and `w t^m` (Frames A & B identical):**
  - Under the unique compact Tits-invariant involution (`t -> +t^{-1}`): `<H_Q t^1>_tau = -4/3` (`< 0`), `<w t^0>_tau = +12` (`> 0`), `<w t^1>_tau = +12` (`> 0`).
  - Under `t -> -t^{-1}` (which breaks standard `T_hat` commutation): `<H_Q t^1>_tau = +4/3`, `<w t^0>_tau = +12`, `<w t^1>_tau = -12`.
  - Under the split Tits-invariant involution (`t -> +t`): `t^1` has norm `0` (pairs `t^1` with `t^{-1}`), `S_1 = (t+t^{-1})/sqrt2` has `+4/3`, `A_1 = (t-t^{-1})/sqrt2` has `-4/3`, `<w t^0> = -12`, `wS_1 = -12`, `wA_1 = +12`.
- **Conclusion on `eta` and `c = 1/2`:** Neither `tau(t) = -t^{-1}` nor `c = 1/2` along `b` is selected by the E12 `(11, 1)` form + affine Tits lifts `T_1..T_4`; in fact, Tits compatibility selects `t -> +t^{-1}` (`eps = +1`), so **`eta = -1` (or `t -> -t^{-1}` / `c = 1/2`) remains an explicit put-in (`count: 1`)**.

## Slips & Limits
- Slip caught during design: my initial `ok_ni` check only tested adjoint triplets `(e_i, f_i, d)` where `n_i^2 = +1`, letting all 256 `mu`-twists pass; adding one adjacent spin-1/2 doublet root `e_nb` (`<nb, i> != 0`) immediately isolated the exact `10` candidates and proved `t -> -t^{-1}` never commutes with `T_hat`.
- Note on line 142-144 of `run.py`: used `R[b_idx] @ mu mod 2` (`mu in (Z/2)^8` dual basis to simple roots = coweight mod 2), which exhausts all `256` `Hom(Q(E8), Z/2)` sign twists!
- Limit: `T_hat` checked on `E8^(1)` (with common `t = delta` for all four `T_1..T_4`) truncated at `N = 12` (`max|n| = 6 <= 12` from `C2`); the `4`-link Cartan `n_1..n_4` acts symmetrically under `S_4` and keeps `(w | w) = -12` (`w_norm` fixed across all involutions up to overall `-1` for compact).
