# run 1746 A(ii) addendum: spherical light wave psi = e^{ik r}/r; P = psi^2 = e^{iKr}/r^2 (K=2k). Radial wave law: u=rP obeys u''+K^2 u=0. Residual of P and what the law then does to it.
import numpy as np
for Kr0 in (1e2,1e4,1e6,1e9):
    r0=1.0; K=Kr0/r0
    # u_P(r) = e^{iKr}/r ; match u_true = A e^{iKr}+B e^{-iKr} at r0 (value, derivative)
    u0=np.exp(1j*K*r0)/r0; du0=(1j*K-1/r0)*np.exp(1j*K*r0)/r0
    A=(u0+du0/(1j*K))/2*np.exp(-1j*K*r0); B=(u0-du0/(1j*K))/2*np.exp(1j*K*r0)
    res_rel=2/(Kr0)      # |(lap+K^2)P| / (K^2 |P|) analytic: |-2iK r^-3 + 2 r^-4| / (K^2 r^-2)
    row=[]
    for rr in (2.0,10.0,100.0):
        uP=1/rr; ut=abs(A*np.exp(1j*K*rr)+B*np.exp(-1j*K*rr)); row.append((rr,uP/ut))
    print('K r0=%g: relative wave-law residual of P at r0 = 2/(K r) = %.1e ; amplitude (1/r^2 shape) / (law-evolved amplitude) at r/r0 = '%(Kr0,res_rel)+', '.join('%g: %.4f'%x for x in row),'  (|B/A|=%.1e: incoming part)'%(abs(B/A)))
