import numpy as np, json
from scipy.optimize import brentq, fsolve
rng=np.random.default_rng(1728)
me,sme=0.51099895000,0.00000000015
mm,smm=105.6583755,0.0000023
TAUS={'tau 1776.86(12) PDG2022':(1776.86,0.12),'tau 1777.09(14) Belle II (recalled, quad-summed 0.08,0.11)':(1777.09,0.14),'tau 1776.93(9) PDG2024 (recalled, unsure)':(1776.93,0.09)}
def f(d,a=np.sqrt(2),j=0): return (1+a*np.cos(d+2*np.pi*j/3))**2
# order: find which j labels (e,mu,tau) at delta~2/9 with a=sqrt2
d0=2/9
vals=[f(d0,j=j) for j in range(3)]
order=np.argsort(vals)  # j of e, mu, tau
print('f at 2/9 per j',vals,'order e,mu,tau j=',order)
je,jm,jt=order
def ratio_mu_e(d,a=np.sqrt(2)): return f(d,a,jm)/f(d,a,je)
out={}
# (a) delta from mu/e
R=mm/me; sR=R*np.hypot(smm/mm,sme/me)
da=brentq(lambda d:ratio_mu_e(d)-R,0.2,0.25)
h=1e-7
dlnR_dd=(np.log(ratio_mu_e(d0+h))-np.log(ratio_mu_e(d0-h)))/(2*h)
sda=sR/R/abs(dlnR_dd)
print('mu/e=%.7f +- %.2e'%(R,sR)); print('(a) delta=%.10f +- %.2e ; 2/9 - delta=%.4e ; rel shortfall=%.4e +- %.1e'%(da,sda,d0-da,(d0-da)/d0,sda/d0))
print('dlnR/ddelta at 2/9 = %.3f ; dR/ddelta=%.1f'%(dlnR_dd,dlnR_dd*R))
out['a']=dict(delta=da,sd=sda,short=(d0-da)/d0,short_sd=sda/d0,dlnR_dd=dlnR_dd,R=R,sR=sR)
# mu/e at exactly 2/9
print('mu/e at 2/9 exact form: %.6f ; measured %.6f ; diff rel %.3e = %.0f sigma'%(ratio_mu_e(d0),R,ratio_mu_e(d0)/R-1,(ratio_mu_e(d0)-R)/sR))
for name,(mt,smt) in TAUS.items():
    print('\n===',name)
    # (b) fit M,delta to 3 masses: weighted chi2 with 1 dof
    m=np.array([me,mm,mt]); s=np.array([sme,smm,smt])
    from scipy.optimize import least_squares
    def res(p):
        M,d=p
        return [(M*f(d,j=j)-mi)/si for j,mi,si in zip([je,jm,jt],m,s)]
    r=least_squares(res,[m[0]/f(d0,j=je),d0],xtol=1e-15,ftol=1e-15,gtol=1e-15)
    J=r.jac; cov=np.linalg.inv(J.T@J); chi2=2*r.cost
    print('(b) 2-param fit: delta=%.10f +- %.2e  chi2=%.3f (1 dof)'%(r.x[1],np.sqrt(cov[1,1]),chi2))
    # predicted tau from e and mu with exact form
    M=me/f(da,j=je); pt=M*f(da,j=jt)
    # error on pred tau via MC
    mc=[]
    for _ in range(4000):
        e_=rng.normal(me,sme); m_=rng.normal(mm,smm)
        d_=brentq(lambda d:f(d,j=jm)/f(d,j=je)-m_/e_,0.2,0.25); mc.append(e_/f(d_,j=je)*f(d_,j=jt))
    print('    m_tau predicted from e,mu, exact Koide form: %.4f +- %.4f (MC); measured %.2f +- %.2f : %.2f sigma'%(pt,np.std(mc),mt,smt,(pt-mt)/np.hypot(smt,np.std(mc))))
    # Q
    Q=(me+mm+mt)/(np.sqrt(me)+np.sqrt(mm)+np.sqrt(mt))**2
    dQ=abs((Q-2/3))
    # Q error via MC
    qs=[]
    for _ in range(20000):
        a_,b_,c_=rng.normal(me,sme),rng.normal(mm,smm),rng.normal(mt,smt)
        qs.append((a_+b_+c_)/(np.sqrt(a_)+np.sqrt(b_)+np.sqrt(c_))**2)
    qs=np.array(qs); print('    Q=%.8f +- %.2e ; Q-2/3=%.2e'%(Q,qs.std(),Q-2/3))
    # (c) free amplitude: a^2=6Q-2 ; sqrt m = mu(1+a cos(delta+2pi j/3))
    sol=[]
    for k in range(20000):
        a_,b_,c_=rng.normal(me,sme),rng.normal(mm,smm),rng.normal(mt,smt)
        x=np.sqrt([a_,b_,c_]); xs=dict(zip([je,jm,jt],x))
        mu_=sum(x)/3
        # sqrt m_j/mu -1 = a cos(d+2pi j/3): use Fourier: sum_j (x_j/mu) e^{-i 2pi j/3} = a*(3/2) e^{i d}... 
        z=sum(xs[j]/mu_*np.exp(-2j*np.pi*j/3) for j in range(3))
        # cos(d+th)=Re(e^{i(d+th)}); sum_j cos(d+th_j) e^{-i th_j} = 3/2 e^{i d}
        zz=z/1.5
        sol.append((abs(zz),np.angle(zz)))
    sol=np.array(sol)
    # nominal
    x=np.sqrt(m); xs=dict(zip([je,jm,jt],x)); mu_=sum(x)/3
    z=sum(xs[j]/mu_*np.exp(-2j*np.pi*j/3) for j in range(3))/1.5
    print('(c) free a: a=%.8f +- %.2e (sqrt2=%.8f; %.2f sigma) ; delta=%.8f +- %.2e ; 2/9-delta=%.3e (%.2f sigma) ; rel shortfall %.3e +- %.1e'%(abs(z),sol[:,0].std(),np.sqrt(2),(abs(z)-np.sqrt(2))/sol[:,0].std(),np.angle(z),sol[:,1].std(),d0-np.angle(z),(d0-np.angle(z))/sol[:,1].std(),(d0-np.angle(z))/d0,sol[:,1].std()/d0))
    out[name]=dict(chi2=chi2,delta_b=r.x[1],pred_tau=pt,Q=Q,a=abs(z),a_sd=sol[:,0].std(),delta_c=float(np.angle(z)),delta_c_sd=sol[:,1].std())
json.dump(out,open('masses.json','w'),indent=1,default=float)
