# D2 Lab Notes

Script: `sims/batch29/D2/run.py` -> `sims/batch29/D2/out.txt` (exact enumeration on `src/python/physics/`).

Prediction check:
- Initial script hit `AssertionError` (`assert len(vals) == 1`) on `M2-A6b` `d`-channel because `t_h^{exact}` takes 3 colour-dependent ticks per place in `d` and multiple ticks per pair in `u`! Fixed `D2/run.py` to record full tuples cleanly without erasing the colour split.
- Predictions held:
  - `M1-B1b x C1/C2`: rank `3`, `0` zeros, `3`-fold degenerate in every sector (`realistic_shape=False`).
  - `M1-B9 x C8`: rank `3`, `0` zeros, `3` distinct values per sector (`72,216,432; 32,96,192; 8,24,48`), `realistic_shape=True` in shape only (fails `u < d` and requires changing link count per generation).
  - `M1-B1a x C2`: `e` 3-fold degenerate `(238,238,238)`, while `u, d` split across 3 colours (`-2,22,142`; `-2,70,238`) with one negative `m^2`, identical across generations `1..3`.
  - `M2-A6b x C1`: `0` zeros, `e=(10,8,7)`, while `d` and `u` vary by colour and place/pair (`d`: `(8,28,48),(32,52,72),(7,44,64)`), violating colour blindness.
  - `CRY-1626/1629` baseline: `M_u` rank `2`, `1` zero, `2`-fold degenerate `(r,r,0)`; `M_d = M_e` rank `3`, `0` zeros, `3`-fold degenerate `(h,h,h)`.
