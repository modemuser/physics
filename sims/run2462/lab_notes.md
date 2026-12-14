# Run 2462: gravity in the holon, the waves, the four-link screen and the lens

Searched first:
- `python3 scripts/registry.py find gravity` (400 records; `CRY-188` Schwarzschild from the shares, `CRY-083` Newton, `CRY-069` Einstein at rest, `CRY-160` equivalence).
- `python3 scripts/registry.py find "harmonic_bcc"` (`CRY-NEW-17` base-layer field on BCC).
- `python3 scripts/seen.py Schwarzschild` (393 lines).
- `python3 scripts/seen.py green_table` (`spacetime.net.green_table`).

Predictions written before running:
1. Holon (`E8`) — OWED:
   - Tick-count excess `(Q - E_0)/30` is negative on 120 roots, zero on 52, positive on 68 (aggregate `-12`). Seesaw excess `(E_e - E_o)/E` vanishes on 128 rest roots and flips sign under one tick `W`. Neither supplies an unsigned `1/r` potential or ties root mass/energy (`{6, 12, 14, 15, 19, 20, 30}`) to the parameter `M` in `gravity.clock(M, rho)`.
2. Waves (modulation) — OWED:
   - The four clocks exhaust E8's rank (`1 + 1 + 2 + 4 = 8`), vanish on massive root classes (`b_1=0` on 28, `b_2=0` on 126, `b_3=0` on 72, `b_5=0` on 20), and sum to `sum b_d = 2` on every root; `tick_forms(+1)` has dimension 5 (scalar clock-plane forms only). No spatial excess `u` comes from the waves alone.
3. Screen (`E12` four null links) — FILLED (rests on put-in harmonic excess and metric reading):
   - On the four-link BCC net, the walk Green function `G_box` obeys the Poisson equation `(1 - P) G_box = (pi/2)(delta_0 - 1/N)`, and `u(x) = (M/2) G(x)` reproduces `M/(2r)`, `N = (1-u)/(1+u)`, `psi^2 = (1+u)^2` on the four links.
   - OWED on `Places`: two bodies added to `modem.places.Places` (e.g. an electron and a quark) do not deflect each other over a year (zero spatial momentum, zero drift).
4. Lens (observer depth `y`) — FILLED (rests on put-in `u = M/(2 rho)`):
   - `y(rho) = artanh(M/(2 rho)) = -(1/2) ln N`, with exact rational carrier focus weights `w_2 = 1 - u^2`, `w_3 = (1 - u^2)^3`, `w_5 = (1 - u^2)^5`. At the horizon `rho -> M/2` (`y -> inf`), `w_d -> 0` for all `d > 1`, leaving only the steady backlight `w_1 = 1`.

Results (`tests/spacetime/test_gravity.py` passed after initial `AttributeError`):
- `test_owed_gravity_in_the_holon`: `(Q - E_0)/30` is negative on 120 roots, zero on 52, positive on 68 (aggregate `-12`); `(E_e - E_o)/E` vanishes on 128 rest roots and flips sign every tick; root energies `{6, 12, 14, 15, 19, 20, 30}` do not feed `gravity.clock(M, rho)`. Cell left open (`None`).
- `test_owed_gravity_in_the_waves`: the four clocks exhaust E8's rank (`1 + 1 + 2 + 4 = 8`), vanish on `{1: 28, 2: 126, 3: 72, 5: 20}` roots, and sum to `2` identically; `tick_forms(+1)` has dimension 5. Cell left open (`None`).
- `test_CRY_NEW_263_gravity_on_the_four_link_screen`:
  - `gravity.net_green_box(32)` satisfies `(1 - P) G_box = (pi/2)(delta_0 - 1/n)` to `2.2e-16` everywhere on `net.box(32)`.
  - `gravity.net_excess(0.2, 128)` obeys `|u_net / (M/(2r)) - 1| < 1/r^2` (worst on axis at `(12, 0, 0)`: `3.28e-3 < 1/144`), matching `N` and `psi^2` to `1e-4`. Rests on put-in mass `M`, harmonic `G`, and metric reading.
- `test_owed_places_have_no_gravitational_backreaction`: two bodies (`e` and `Q`) in `modem.places.Places` show zero spatial energy move and zero deflection over a year (120 ticks).
- `test_CRY_NEW_264_gravity_at_the_lens`:
  - Exact symbolic & rational check: `y = artanh(M/(2 rho)) = -(1/2) ln N`, `N = e^{-2y}`, `psi^2 = (1 + tanh y)^2`, and carrier focus weights `w_d = prod_{p|d} (1 - u^2)^{m_p/2}` with `m_p = lowest_harmonic(p)` (`2, 6, 10`, so exponents `1, 3, 5`; note `w_2 = 1 - u^2`, whereas `lens.py` line 6 wrote `m_d = 2d` while line 88 uses `{2: 2, 3: 6, 5: 10}`). At the horizon `rho -> M/2`, all `w_d -> 0` for `d > 1` and only the steady backlight `w_1 = 1` survives.
- Side check (`tests/test_sides.py`): ok (`spacetime.gravity` reads only `spacetime.net`, `modem.projection`, `modem.modulation`).
