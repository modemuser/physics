# Run 2086 Lab Notes — Complex Part-2 Tower Weights vs Part-3 Phases
- Baselines intact (cond<1e8): 5p_A chi2=2.714 (chg=2.226, pmns=0.488), max17=1.0125x; 4p chi2=4.609 (chg=4.173, pmns=0.436), max17=1.0184x.
- Test 1 (complex c25 in H_nu only, a_u=a_d=a_l=0): th25=0 gives chi2=47437.27 (t/c -113.7s). 24-pt scan + refine gives chi2=14501.66 (chg=7923.72, pmns=6577.94), max17=5.2903x, worst tau/b (+57.64s) at |c25|=0.47992, th25=+0.8171pi, M2=23.0080, xiu=8.3428.
- Test 2a (complex th_nu, th_u, th_d on (c25,-1/3,1/8), a=0): FAILS (chi2=13815.72, max17=5.4957x, tau/b +57.19s), eff Schur Frob=[+0.777,-0.671,-0.469]pi, (22)=[0,+0.5,+0.5]pi.
- Test 2b (+complex cl18): FAILS (chi2=10333.90, max17=4.4410x, b/s +97.89s), eff Schur Frob=[+0.718,-0.608,-0.404]pi, (22)=[-0.5,+0.5,-0.5]pi.
- Test 2c/2d (free |cu|,|cd| / +cl18, a=0): STILL FAILS (chi2=3006.35 / 1386.57, max17=1.8205x / 1.7442x, worst d_ckm -25.4s / -23.6s), eff Schur Frob ~0 (<0.09pi).
- Test 3 (th25 alongside 5p_A): chi2=2.679 (Dchi2=-0.035), chg=2.170, pmns=0.510 (degrades slightly from 0.488), max17=1.0123x, th25=-0.0005pi, au=-0.5209pi (away from -0.5pi), ad/al=1.3977 (slightly closer to 1.5 from 1.3916).
- Test 3 (th25 alongside 4p): chi2=4.523 (Dchi2=-0.086), chg=3.914, pmns=0.609 (degrades from 0.436), max17=1.0181x, th25=-0.0008pi, au=-0.5221pi, ad/al=1.3724 (from 1.3624).
- Prediction check: Test 1/2 failure confirmed (even 2a/2b stayed >10^4; 2c/2d improved to 3006/1387 but failed d_ckm); Test 3 confirmed th25~0 is redundant (PMNS degrades slightly).
- Verdict: Complex Part-2 tower weights CANNOT replace Part-3 Schur phases (a_u, a_d, a_l); Part 3 phases are irreducibly Schur-level.
