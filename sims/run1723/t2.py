import os,json,sys
sys.path.insert(0,'<local-path>'); sys.path.insert(0,'<local-path>')
os.chdir('<local-path>')
exec(open('t6.py').read().split("print('X^2=1'")[0])
from collections import Counter
def PP(k): return np.block([[Pp1(k),Z],[Z,Pp2(-k)]])
def Uf(k): return np.block([[T1(k),Z],[Z,T2(-k)]])
res={}
P0=PP(np.zeros(3)); Pi=inv(P0)
Xj=[np.linalg.matrix_power(P0,j)@X@np.linalg.matrix_power(Pi,j) for j in range(3)]
def cnt(ph): return sorted(Counter(np.round(ph,5)).items())
for mu in (2/9,2/27):
    r={}
    # (a) same meeting in every third: Ph = P e^{i mu X}; tick = Ph^-3
    Ph=P0@expm(1j*mu*X)
    tick_a=np.angle(np.linalg.eigvals(np.linalg.matrix_power(Ph,-3)))
    r['a same X: tick rest phases']=cnt(tick_a)
    pred0=3*mu; pred1=3*np.arccos(-np.cos(mu)/2)-2*np.pi
    r['a pred']=[pred0,pred1]
    # (b) turned meetings X_j in the thirds j=0,1,2: A_j = P e^{i mu X_j}; tick = A2 A1 A0
    A=[P0@expm(1j*mu*Xj[j]) for j in range(3)]
    tb=A[2]@A[1]@A[0]
    r['b X_j turned: |tick - P^3 e^{3 i mu X}|']=float(abs(tb-np.linalg.matrix_power(P0,3)@expm(3j*mu*X)).max())
    r['b tick rest phases']=cnt(np.angle(np.linalg.eigvals(tb)))
    # (c) the other order: meeting first then step
    B_=[expm(1j*mu*Xj[j])@P0 for j in range(3)]; tc=B_[2]@B_[1]@B_[0]
    r['c meeting-then-step tick rest phases']=cnt(np.angle(np.linalg.eigvals(tc)))
    # (d) X_j with reversed index order (X_2,X_1,X_0)
    A2=[P0@expm(1j*mu*Xj[2-j]) for j in range(3)]; td=A2[2]@A2[1]@A2[0]
    r['d reversed index tick rest phases']=cnt(np.angle(np.linalg.eigvals(td)))
    # axis check for (b): cos Omega = cos 3mu cos phi_T
    k=np.array([.3]*3); Pk=PP(k); Xk=[np.linalg.matrix_power(Pk,j)@X@inv(np.linalg.matrix_power(Pk,j)) for j in range(3)]
    Ak=[Pk@expm(1j*mu*Xk[j]) for j in range(3)]; tk=Ak[2]@Ak[1]@Ak[0]
    om=np.angle(np.linalg.eigvals(tk)); phT=np.angle(np.linalg.eigvals(Uf(k)))
    r['b axis: max err cos Omega = cos 3mu cos phiT']=float(max(min(abs(np.cos(w)-np.cos(3*mu)*np.cos(p)) for p in phT) for w in om))
    res[f'mu={mu:.5f}']=r
    print('mu',mu); 
    for kk,v in r.items(): print('  ',kk,v)
# family-dependence of the meeting: P~=1 sector (8 states) vs omega, omega^2 sectors (8 states): X expectation
for jj in (0,1,2):
    Pr=sum(np.linalg.matrix_power(P0,n)*np.exp(-2j*np.pi*jj*n/3) for n in range(3))/3
    print('sector',jj,'dim',round(np.trace(Pr).real,3),'tr(X Pr)',round(np.trace(X@Pr).real,4))
json.dump(res,open('<local-path>','w'),indent=1,default=str)
