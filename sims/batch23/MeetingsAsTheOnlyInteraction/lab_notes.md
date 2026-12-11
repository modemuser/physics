# Lab Notes — NEW W1: MeetingsAsTheOnlyInteraction

- Search before compute: `.venv/bin/python scripts/registry.py find meeting creates place interaction` (`CRY-666`, `CRY-1390`) and `seen.py active mass rest mass` (`CRY-582`, `BOD-012`, `CRY-1390`).
- Question & prediction: Starting from a completely flat chain (`n_p(j, 0) = S = 8`, NO pre-written `1/r` table) with strict **1 place per tick** and **no waits**:
  1. When Body H emits causal place growth at 1 place/tick (`t >= d * S`) using a `1/r` spherical attenuation envelope, test body L (`j_L0 = 100, d0 = 40`) sits still before causal arrival (`t < 320`) and approaches afterward iff its mass coin `C(m_L)` acts at joins only.
  2. When BOTH bodies (`q1=20, m1=0.35` and `q2=10, m2=0.25`) are free dynamic join-meeting walkers sourcing places mutually, both accelerate toward each other (`dx1 > 0, dx2 < 0`).
  3. Under strictly local nearest-neighbor ambient diffusion with **ZERO `1/r` formula** (`3b`), ambient density grows places across links (`np(j1)=18, np(j2)=11`) and pulls Body 2 inward (`dx2 < 0`), whereas strictly on-site growth without transport (`3a`) only builds a local spike (`np(j1)=19, np(j2)=8`) and scatters outward (`+2.34`).
- Implementation: [run.py](file://<local-path>). Adding a place splits the link's midpoint slot isometrically by `(1/sqrt(2), 1/sqrt(2))`, keeping Hilbert-space norm conserved (`max_norm_err <= 2.08e-13`) with zero renormalization while link creation itself is irreversible (`n_p` never decreases).
- Observed output ([out.txt](file://<local-path>), `1.45s`):
  - Test 1 (causal 1/r front): `q_H=0` control `dx(2200) = -0.0444`; `q_H=8, 16, 24` have `|dx(150)| <= 0.0011` (pre-arrival), then `dx(600) = -3.93, -4.32, -4.80`, `dx(1200) = -17.80, -17.41, -17.96`; `[every_place]` (`joins=False`) stays near `0` (`dx(1200)=+0.1605`).
  - Test 2 (two free bodies, `d0 = 50`): `t=200` `sep=49.9843`, `t=800` `sep=49.0303`, `t=1400` `sep=47.0017`, `t=2200` `dx1=+0.9842`, `dx2=-7.1989`, `sep=41.8169`, `norm_err=7.44e-15`.
  - Test 3 (`L=280, j1=100, j2=135`, zero `1/r` formula): `3.0 flat` `dx2(1400)=+0.0001`; `3a on-site` `dx2(1400)=+2.3431` (`np(j1)=19, np(j2)=8`); `3b local ambient diffusion` `dx2(1400)=-14.7166` (`np(j1)=18, np(j2)=11`).
- Prediction verdict: Confirmed. Adding a place is irreversible (non-unitary on the combined state+graph if graph entropy isn't reversed), though fixed-state norm is preserved identically at each isometric split.
