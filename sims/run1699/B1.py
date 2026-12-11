# run 1699 task B1: the two-point function of a field obeying the net's rule in time: exact closure on the doubled space,
# and which pair-labelled products obey the rule in time (the equal-sharing fibre only).
import os,sys,json
os.environ['OMP_NUM_THREADS']='2'
sys.path.insert(0,'<local-path>')
import numpy as np
from lib90 import theta
rng=np.random.default_rng(1)
out={}
# ---- part 1: leapfrog on a periodic box (integer lattice n=2x, hops (+-1,+-1,+-1), M = Cx Cy Cz, cos w = prod cos kappa)
Lb=8
def C(psi,ax): return 0.5*(np.roll(psi,1,ax)+np.roll(psi,-1,ax))
def M(psi,axes=(0,1,2)):
    for a in axes: psi=C(psi,a)
    return psi
# state: complex field (psi_{t-1}, psi_t); rule: psi_{t+1} = 2 M psi_t - psi_{t-1}  (second difference in tick = 2(M-1) psi)
p0=rng.normal(size=(Lb,)*3)+1j*rng.normal(size=(Lb,)*3); p1=rng.normal(size=(Lb,)*3)+1j*rng.normal(size=(Lb,)*3)
p2=2*M(p1)-p0
# two-point object rho_ab(x,y)=psi_a(x) conj psi_b(y), arguments x,y as 3-index each -> (Lb^3,Lb^3)
def rho(a,b): return np.einsum('x,y->xy',a.reshape(-1),b.conj().reshape(-1)).reshape((Lb,)*3+(Lb,)*3)
def Mx(r): return M(r,(0,1,2))
def My(r): return M(r,(3,4,5))
r_tt=rho(p1,p1); r_t1=rho(p1,p0); r_1t=rho(p0,p1); r_11=rho(p0,p0)
# closure: rho_{t+1,t+1} = 4 Mx My rho_tt - 2 Mx rho_{t,t-1} - 2 My rho_{t-1,t} + rho_{t-1,t-1}
pred=4*Mx(My(r_tt))-2*Mx(r_t1)-2*My(r_1t)+r_11
out['closure_error_doubled_space']=float(np.abs(pred-rho(p2,p2)).max())
# rule in each argument separately for Phi(x,t;y,t')=psi(x,t) conj psi(y,t'): box-level check
Phi_next_x=2*Mx(rho(p1,p1))-rho(p0,p1)        # = rho(p2,p1)
out['rule_in_x_error']=float(np.abs(Phi_next_x-rho(p2,p1)).max())
# equal-time object alone: second difference in tick of rho_tt against Mx+My (what a 'rule in each argument' would need at equal time)
sd=rho(p2,p2)-2*r_tt+r_11
cand=2*(Mx(r_tt)-r_tt)+2*(My(r_tt)-r_tt)       # sum of the two rules
out['equal_time_rule_residual_rel']=float(np.linalg.norm(sd-cand)/np.linalg.norm(sd))
# diagonal (equal place) restriction  n(x)=|psi|^2: does it obey the net's rule?
def diag(r): return np.einsum('abcabc->abc',r)
n0=np.abs(p0)**2; n1=np.abs(p1)**2; n2=np.abs(p2)**2
res_n=n2-2*n1+n0-2*(M(n1)-n1)
out['density_rule_residual_rel']=float(np.linalg.norm(res_n)/np.linalg.norm(n2-2*n1+n0))
# product psi*phi of two solutions (both obey rule): obeys rule?
q0=rng.normal(size=(Lb,)*3)+0j; q1=rng.normal(size=(Lb,)*3)+0j; q2=2*M(q1)-q0
P0=p0*q0;P1=p1*q1;P2=p2*q2
res_p=P2-2*P1+P0-2*(M(P1)-P1)
out['product_of_two_solutions_rule_residual_rel']=float(np.linalg.norm(res_p)/np.linalg.norm(P2-2*P1+P0))
# ---- part 2: product of two plane waves, residual of the rule at the product's frequency, cube units, c=1/2
def Fs(k): return np.prod(np.cos(np.asarray(k)/2))
def w_s(k): return np.arccos(Fs(k))        # scalar net band
def th(k): return theta(np.asarray(k,float))   # V* triplet-type band phase (in [0,pi/2])
def resid(kfun,k1,k2,mode):
    K=np.asarray(k1)+np.asarray(k2)
    if mode=='pp':   Om=kfun(k1)+kfun(k2)
    else:           Om=kfun(k1)-kfun(k2); K=np.asarray(k1)-np.asarray(k2)
    return float(np.cos(Om)-Fs(K))       # rule in time at the pair's wavevector K needs cos Omega = F(K)
tab=[]
for name,d in [('z',(0,0,1)),('111',(1,1,1)),('123',(1,2,3))]:
    d=np.array(d,float);d/=np.linalg.norm(d)
    # a transverse unit vector
    tr=np.cross(d,[0.3,0.5,0.7]);tr/=np.linalg.norm(tr)
    for Kmag in [0.1,0.3,1.0]:
        K=Kmag*d
        for lam,kind in [(0,'q=0 (equal sharing)'),(0.1,'collinear q=0.1K'),(0.25,'collinear q=0.25K'),(0.1,'transverse |q|=0.1K'),(0.3,'transverse |q|=0.3K')]:
            q=lam*Kmag*(d if kind.startswith('collinear') or lam==0 else tr)
            k1=K/2+q;k2=K/2-q
            for fn,fname in [(w_s,'scalar net'),(th,'V* light theta')]:
                tab.append(dict(dir=name,K=Kmag,sharing=kind,band=fname,res_pp=resid(fn,k1,k2,'pp'),omega_pair=float(fn(k1)+fn(k2)),omega_s_K=float(w_s(K))))
out['product_table']=tab
# scaling exponents for collinear, along z: residual vs K
for fn,fname in [(w_s,'scalar net'),(th,'V* light theta')]:
    for name,d in [('z',(0,0,1)),('111',(1,1,1))]:
        d=np.array(d,float);d/=np.linalg.norm(d)
        Ks=np.array([0.05,0.1,0.2,0.4]);rs=[]
        for Kmag in Ks:
            K=Kmag*d;q=0.25*K;rs.append(abs(resid(fn,K/2+q,K/2-q,'pp')))
        sl=np.polyfit(np.log(Ks),np.log(np.array(rs)+1e-300),1)[0]
        out['collinear_q0.25K_exponent_%s_%s'%(fname.replace(' ','_'),name)]=[float(sl),[float(x) for x in rs]]
        rs=[]
        tr=np.cross(d,[0.3,0.5,0.7]);tr/=np.linalg.norm(tr)
        for Kmag in Ks:
            K=Kmag*d;q=0.25*Kmag*tr;rs.append(abs(resid(fn,K/2+q,K/2-q,'pp')))
        sl=np.polyfit(np.log(Ks),np.log(np.array(rs)+1e-300),1)[0]
        out['transverse_q0.25K_exponent_%s_%s'%(fname.replace(' ','_'),name)]=[float(sl),[float(x) for x in rs]]
# density-type (psi psi*) the same way: frequency w1-w2 at K=k1-k2
rs=[]
for kk in [0.1,0.3,1.0]:
    k1=np.array([0,0,kk]);k2=np.array([0.3*kk,0,0.2*kk])
    rs.append(resid(w_s,k1,k2,'pm'))
out['density_type_pm_residual_examples']=rs
json.dump(out,open('<local-path>','w'),indent=1)
for k,v in out.items():
    if k!='product_table': print(k,v)
for r in tab[:60]:
    if r['band']=='V* light theta' and r['dir'] in('z','111'): print(r)
