# Run 2073 Lab Notes: E18 Slope c, 5=3+2 vs 2pi/9 Phase Shift, & Mt Check
- Setup: `lam18=1.31591443`, `dL23=0.86004180`, `M1=M2^(1+lam18)`, single-scale 2-loop SM RGE to `Mt` (all `Mt_max%` in `1.06%-2.27%`, dominated by `d`).
- Part 1 (`E18 Z10`): `5=3+2` (`Phi4X=25pi/48`) strongly beats `2pi/9+3pi/10` and `ln(2)+3pi/10`:
  - `2pi/9, 3pi/10`: `chi2=16.413` (`3p`, `Mt=2.27%`), `30.509` (`1p_15/28`, `Mt=1.52%`), `30.639` (`0p_15/28_5phi3`, `Mt=1.49%`), `max17=1.012-1.026`.
  - `ln(2), 3pi/10`: `chi2=17.125` (`3p`, `Mt=1.60%`), `20.879` (`1p_15/28`, `Mt=1.54%`), `21.382` (`0p_15/28_5phi3`, `Mt=1.49%`), `max17=1.012-1.022`.
  - `5=3+2 (Phi4X=25pi/48)`: `chi2=6.352` (`3p`, `Mt=1.41%`), `8.602` (`1p_s3/2p`, `Mt=1.34%`), `12.714` (`0p_s3/2p_59/8lnphi`, `Mt=1.21%`); free `Phi4X` gives `6.117` (`4p`, `Mt=1.06%`), `8.424` (`2p_s3/2p`), `12.324` (`1p`).
- Part 2 (`0.018` shift `(3/5-d, 2/5+d)`): `E18` halves the shift vs `5pA`: `d_obs(E18)=-0.008149` (`0.5919, 0.4081`) vs `d_obs(5pA)=-0.018049` (`0.5820, 0.4180`).
  - Failed on `E18`: `1/54..1/56` overshoot (`chi2=6.35 -> 9.07-9.74`); instead `d=(3/8)*alpha_2(1e16)=0.008222` drops `E18` `chi2` `6.351 -> 3.882` (`Mt=1.52%`).
  - On `5pA`: `d=1/55`, `1/54 (Q_d^2/6)`, `1/56 (1/(4*xiu))`, `(3/8)/M2`, `1/(18*pi)` all drop `chi2` `14.756 -> 2.718-2.730` (`Mt=1.62-1.63%`); `alpha_GUT` shifts undershoot (`4.24-6.37`).
- Part 3 (spectral audit): `ln(M2)=3.05208` hits `76/7*ln(lam38)=3.05279 (+0.023%)`; `ln(M1)=7.06835` hits `9/4*pi=7.06858 (+0.0033%)`; `c_norm=3.54876` hits `59/8*ln(phi)=3.54894 (+0.0051%)`.
