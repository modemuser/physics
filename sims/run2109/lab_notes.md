# Run 2109 Lab Notes — Item 3C: Stage 3 Action Geometry under rho & E_n -> E_inf

Pre-run predictions: (P1) 2p (B,Phi) near (10/cos(d), pi/2+d) <1s, chi2~7.2-7.5; (P2) 1p delta within <0.5s of (g2^2+g3^2)/8 and >2s from g3^2/4, g2^2/4; (P3) 10/cos(d) beats cosh/exp/B=10; (P4) r_M within <0.5s of phi^2; (P5) P_n==Q_n exact for n=10..25 and (rho-lam_n)*rho^n -> rho^2*(rho^3+rho^2-1)/(3*rho^2-1).
1. 2p (B, Phi) under rho=1.3247179572447461: B_opt=10.026643+-0.002573 (B0=10.024081, -1.00s), Phi_opt=93.8857+-0.1341 deg (Phi0=93.9723, +0.65s), chi2_2p=5.6072, max17=1.0172x, corr=-0.0975, Dchi2(2p->0p)=1.2951.
2. 1p delta under rho: delta_opt=0.069392+-0.001888 rad (3.9759+-0.1082 deg), chi2_1p=6.9131; (g2^2+g3^2)/8=0.069330 (-0.033s, chi2=6.9142); g3^2/4 (+0.206s, chi2=6.9555); g2^2/4 (-0.271s, chi2=6.9862).
3. Tilt discriminator: 10/cos(d) (chi2=6.9142), 10*exp(d^2/2) (6.9284), 10*cosh(d) (6.9428) are near-degenerate (Dchi2=0.029); QFT 1L c=0.75 hits B=10.026377 (chi2=6.0313), while c=0.5 (18.18), c=1.0 (17.60), c=2.0 (300.99), c=4.0 (2005.67) and exact B=10 (113.65 at Phi0, 956.99 at pi/2) fail strongly.
4. 1D r_M=M1/M2^2: r_M_opt=2.619707+-0.001290 (chi2=5.2353, max17=1.0171x), phi^2=2.618034 pull=-1.297s.
5. Exact Coxeter poly: P_n(x)==Q_n(x) coefficient-by-coefficient for ALL n=10..25 (max round err 3.18e-11); n=38 Q_38 root matches _salem(38)=1.324688951067712 (diff 0.00).
6. Asymptotics: (rho-lam_n)*rho^n converges to C = rho^2*(rho^3+rho^2-1)/(3*rho^2-1) = rho^6/(3*rho^2-1) = 1.267240013932 (ratio/C=1.00000251 at n=60), refuting the inverted denominator form 0.411495588663.
7. Failed predictions: (P1) chi2_2p=5.6072 is lower than predicted 7.2-7.5; (P2) 1p delta cannot resolve g3^2/4 (+0.21s) or g2^2/4 (-0.27s) from (g2^2+g3^2)/8 (>2s failed); (P4) phi^2 pull is -1.297s (>-0.5s predicted).
8. Algebraic summary: (rho, phi) satisfies x^3-x-1=0 (disc -23) & x^2-x-1=0 (disc +5); B0=10 & 1-Higgs SM boundary remain empirical/assumed.
