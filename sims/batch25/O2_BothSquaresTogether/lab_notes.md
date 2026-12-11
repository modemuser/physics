# O2 Both squares together: lab notes

Prediction before run:
- Splitting `<s1, s2> x <C4>` (16 numbers per root) into position rows (`L2` latch at fixed `C4^c`) and generation columns (`C4` at fixed latch) produces zero light-like roots along rows, columns, or sums.

Observed output (`run.py`, exit 0):
- 960 latch rows (`240 x 4`): `time_like: 576, space_like: 224, at_rest: 152, zero: 8, light_like: 0`.
- 960 `C4` cols (`240 x 4`): `time_like: 528, space_like: 192, at_rest: 224, zero: 16, light_like: 0`.
- Marginal sums over `C4` (240 latch 4-tuples): `time_like: 144, at_rest: 48, space_like: 36, zero: 12, light_like: 0`.
- Marginal sums over latch (240 `C4` 4-tuples): `time_like: 156, space_like: 44, at_rest: 36, zero: 4, light_like: 0`.
- Total light-like slices: `0`.
