# O3 Position and charge one count: lab notes

Prediction before run:
- Reading `(p_1, p_2, p_3)` in the `E3 = A2 x A1` inverse Cartan metric `C_E3^{-1}` places quarks on equilateral triangles (`d^2 = 2`) in `(p_1, p_3)` at fixed `p_2`, and the 6 nonzero gluons on a regular hexagon (`r^2 = 2`, adjacent `d^2 = 2`) at `p_2 = 0`.

Observed output (`run.py`, exit 0):
- Metric `C_E3^{-1} = [[2/3, 0, 1/3], [0, 1/2, 0], [1/3, 0, 2/3]]`.
- Quark colour triplets (`d, d^c, u, u^c`): 3 points per weak component (`p_2 in {-1, 0, 1}`), squared radius `2/3`, pairwise squared edge `2.0`.
- Gluons: 6 points at `p_2 = 0` (`(+-2, 0, -+1)`, `(+-1, 0, +-1)`, `(+-1, 0, -+2)`), squared radius `2.0`, adjacent edge `d^2 = 2.0`, all pairwise `d^2 in {2.0, 6.0, 8.0}`.
- Leptons (`e, nu, e^c, nu^c`): 1 point per species (`(0, +-1, 0)` or `(0, 0, 0)`), `room_carrier` collapsed to `(0, 0, 0)`.
