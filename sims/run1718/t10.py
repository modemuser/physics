exec(open('t6.py').read().split("print('X^2=1'")[0])
def PP(k): return np.block([[Pp1(k),Z],[Z,Pp2(-k)]])
def U(k): return np.block([[T1(k),Z],[Z,T2(-k)]])
from collections import Counter
for mu in (0.05,2/9,0.5):
    P0=PP(np.zeros(3)); Ph=P0@expm(1j*mu*X)
    ph=np.angle(np.linalg.eigvals(Ph)); 
    pred_0=mu; pred_1=np.arccos(-np.cos(mu)/2)
    tick=np.angle(np.linalg.eigvals(np.linalg.matrix_power(Ph,-3)))   # U_m := Ph^-3 (3 meetings, one per third)
    print('mu',round(mu,4),'P^ eigenphases (sorted, rounded)',sorted(Counter(np.round(np.abs(ph),6)).items()),' pred |phase| sector0',round(pred_0,6),' sectors +-1',round(pred_1,6))
    print('   tick rest phases = phase(Ph^-3):',sorted(Counter(np.round(tick,6)).items()),' pred 3mu=',round(3*mu,6),' pred 3*arccos(-cos mu/2)-2pi =',round(3*pred_1-2*np.pi,6))
# axis: P^ = P(k) e^{i mu X}: cos Omega = cos mu cos(phase of P(k)) ?
k=np.array([.3]*3); mu=0.2; Pk=PP(k); Ph=Pk@expm(1j*mu*X)
om=np.angle(np.linalg.eigvals(Ph)); ph=np.angle(np.linalg.eigvals(Pk))
print('axis: cos Omega = cos mu cos phi_P err',max(min(abs(np.cos(w)-np.cos(mu)*np.cos(p)) for p in ph) for w in om))
print('axis |[Ph, Ph^-3]|',abs(Ph@np.linalg.matrix_power(Ph,-3)-np.linalg.matrix_power(Ph,-3)@Ph).max())
