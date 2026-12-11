# Run 2068 Lab Notes — E18 Z10=(1+lam18) Across 5p->2p, Mt RGE, ln(M2)/c Audit
- **(a) Coxeter step exponent `1 + lam_N` (`N=10..38`)**: E18 uniquely hits Nature `ln(1175.821)/ln(21.1925) = 2.315173`: `E17=2.312773 (-0.002400)`, `E18=2.315914 (+0.000741)`, `E19=2.318198 (+0.003024)`, saturating at `E38=2.324689 (+0.009516)`.
- **(b) Exact `Z10 = exp(-c*(k_-(E18)-L3))` (`M1=M2^(1+lam18), dL23=0.86004180`) fits**:
  - `5p`: `chi2=3.739 (/12=0.312)`, `max17=1.0140`, `M2=21.15926`, `c=3.54875`, `xiu=13.9836`, `c25=0.53594`, `Mt_max%=1.77%` (`e=+0.01%`).
  - `4p`: `c25=15/28 -> chi2=3.743 (/13=0.288), max17=1.0150, Mt_max%=1.73%`; `c25=sqrt3/(2*phi) -> chi2=3.770, max17=1.0169, Mt_max%=1.64%`.
  - `3p (+xiu=14)`: `15/28 -> chi2=3.837 (/14=0.274), M2=21.15892, c=3.54874, Mt_max%=1.55%`; `sqrt3/(2*phi) -> chi2=4.050, Mt_max%=1.34%`.
  - `2p (au,ad free)`: `c=59/8*ln(phi)=3.54894` (`+0.005%` of `c_ref`) gives `chi2=4.078 (/15=0.272), max17=1.0141, Mt_max%=1.52%` (`15/28`) and `chi2=4.413, Mt_max%=1.30%` (`sqrt3/2phi`).
- **(c) Clean multiples**: `ln(M2)_ref=3.053649`: `55/8*phi*ln(lam18)=3.053887 (+0.008%)`, `89/8*ln(lam18)=3.054166 (+0.017%)`. `c_ref=3.548756`: `59/8*ln(phi)=3.548937 (+0.005%)`, `101/8*ln(lam38)=3.549868 (+0.031%)`.
- **Failed predictions**: Rational `k` in `M2=lam18^k` (`q<=12`) fails `mu/e` at 2p (`k=89/8: chi2=39.13, mu/e +6.13s`; `k=100/9: chi2=27.56, mu/e -4.23s`). `5*phi^3` (`chi2=12.05, mu/e +3.18s`), `c=101/8*ln(lam38)` (`chi2=11.44, mu/e +3.08s`), `c=71/20` (`chi2=13.30`), `c=32/9` (`chi2=271.6`) all fail `0.05%` `mu/e`.
- **Takeaway**: `M1=M2^(1+lam18)` replaces `phi^2*M2^2` seamlessly down to `3p` (`chi2=3.84`) and `2p` (`chi2=4.08` at `c=59/8*ln(phi)`), passing 2L `Mt` RGE at `<1.8%` max mass error.
