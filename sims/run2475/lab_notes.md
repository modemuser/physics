# Run 2475: the elements in holons, waves, projection, lens, statistical and Newtonian views

Searched first:
- `python3 scripts/registry.py find "Thomas-Fermi" elements shells` (`CRY-2000`, `CRY-NEW-119`).
- `python3 scripts/seen.py "chi_slope_at_zero" "closed_shells"` (checked `atoms/measured.py`, `atoms/field/screened.py`).

Predictions written before running:
1. Owed in holons (`THINGS["the elements"]["holons"]`, `CRY-NEW-301`, stays grey):
   - Any neutral element `Z(p + e) + N n` can be formed from `seesaws` roots with `Q = 0` and `E = 15(2Z + N)`, but bare holon slots are 10 identical slots with no periodic shell closures `[2, 10, 18, 36, 54, 86]` and no multi-electron `Places` shell binding.
2. The elements in the waves (`THINGS["the elements"]["waves"]`, `CRY-NEW-302`):
   - For `Z(p + e) + N n` on all neutral elements, `Q = -f/6 + s2/30 = 0`, `f = -3N`, `s2 = -15N` (since `p+e` has `f=0, s2=0` while `n` has `f=-3, s2=-15`).
3. The elements in projection (`THINGS["the elements"]["projection"]`, `CRY-NEW-303`):
   - `E_e = 12Z + 9N`, `E_o = 18Z + 6N`, `B = 15(2Z + N)`, `Bu = 3(N - 2Z)`, `u = (N - 2Z)/(5(2Z + N))` (`u = -1/15` at `N = Z`).
4. Owed at the lens (`THINGS["the elements"]["lens"]`, `CRY-NEW-304`, stays grey):
   - Single-root lens weights `focus_weight(d, y)` carry no Rydberg scale, no multi-electron screening, and no noble-gas closures.
5. The elements, statistical view (`THINGS["the elements"]["statistical"]`, `CRY-NEW-305`):
   - Thomas-Fermi statistical atom (`atoms.field.screened`) gives `E_TF(Z) = (3/(7 B0)) chi'(0) Z^(7/3)`, tracking exact `hartree_fock.solve` across He, Be, Ne, Ar with `|E_TF / E_HF| -> 1` from above as `Z` grows (overbinding ~20-35% at low `Z`, narrowing with `Z`), while `atoms.measured.closed_shells()` gives `[2, 10, 18, 36, 54, 86]` from NIST.
6. The elements, Newtonian view (`THINGS["the elements"]["newton"]`, `CRY-NEW-306`):
   - SymPy coordinate scaling `r -> lam r` proves classical bare Coulomb `V = -Z/r1 - Z/r2 + 1/r12` scales as `1/lam -> -oo` as `lam -> 0^+` (no classical ground state), whereas the Thomas-Fermi screened potential `Phi(r) = (Z/r) chi(r/b)` (`atoms.field.screened`) decays faster than `1/r` (`x^3 chi(x) -> ~144`, neutral far-field screening).

Results:
- Observed initial `ImportError` before creating `atoms/element_views.py`, `np.bool_` vs Python `bool` identity check in `test_owed_elements_at_the_lens`, and `x^3 chi(200) = 116.0 < 120` vs `x^3 chi(1000) = 135.1 > 120`.
- All 6 tests in `tests/atoms/test_element_views.py` pass.

