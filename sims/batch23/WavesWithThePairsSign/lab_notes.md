# Lab Notes — B3: WavesWithThePairsSign

- Question & prediction: On `H = (chi o chi' + chi' o chi)/2` built from light-like `chi = (|p|, p)` and its mirror `chi'` (`T-mirror (-|p|, p)`, `P-mirror (|p|, -p)`, `PT-mirror (-|p|, -p)`), test in SymPy whether the Hinge's time-reversed mirror supplies the `-1` / `-1/2` trace sign of Fierz-Pauli (`2 H:H - c (Tr H)^2`, `H_bar = H - (1/2) eta Tr H`).
- Implementation: [run.py](file://<local-path>).
- Observed output ([out.txt](file://<local-path>)):
  - `T-mirror`: `Tr(eta H) = -2 |p|^2`, `H:H = 2 |p|^4`, `2 H:H - c (Tr H)^2 = 4(1 - c) |p|^4`, `Tr(H_bar) = +2 |p|^2`.
  - `P-mirror`: `Tr(eta H) = +2 |p|^2`, identical `H:H` and `2 H:H - c (Tr H)^2 = 4(1 - c) |p|^4`.
  - `PT-mirror`: `H = -chi o chi` is collinear rank-1, `Tr = H:H = 0` identically.
- Prediction verdict: Confirmed — the time-reversed mirror flips the linear sign of `Tr(eta H)` (`-2 E^2` vs `+2 E^2`) without determining the `-1/2` / `-c` trace coefficient by itself; getting `c = 1` still requires imposing `2 H:H - c (Tr H)^2 = 0` on null pairs as an extra postulate.
