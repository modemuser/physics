import numpy as np, json, itertools, sympy as sp
exec(open('<local-path>').read().split("res={}")[0])
res={}
# 4(b) counts: T = S^2 elementwise, Bloch
T=S**2
def Tk(k):
    M=np.zeros((q,q),complex)
    for l in range(q): M[rev[l],:]=np.exp(-1j*np.dot(k,v[l]))*T[l,:]
    return M
for kk in (0.05,0.1,0.2):
    k=kk*np.array([1,2,3.])/np.sqrt(14); w=np.linalg.eigvals(Tk(k)); top=sorted(w,key=lambda x:-abs(x))[:3]
    print('counts |k|=%g top eigs'%kk,np.round(top,6),' (1-|l|)/k^2=',(1-abs(top[0]))/kk**2)
    res['counts_k%g'%kk]={'top':[str(x) for x in np.round(top,6)],'(1-|l|)/k^2':float((1-abs(top[0]))/kk**2)}
res['counts_note']='top eigenvalue of Bloch matrix of T=S^2 (doubly stochastic) is real, 1 - D k^2: diffusive, no front; pair counts of two independent species are products: 1 - 2 D k^2 (relaxation), no oscillation'
# 4(c): Einstein evolution on pair counts (synchronous: zero shift, unit lapse), symbols
idx=[(0,0),(1,1),(2,2),(1,2),(2,0),(0,1)]
def tens(vv):
    H=np.zeros((3,3))
    for c,(a,b) in enumerate(idx): H[a,b]=vv[c]; H[b,a]=vv[c]
    return H
def vec(H): return np.array([H[a,b] for a,b in idx])
c2=0.25
def Kvec(k):  # link-built gradient K_a = (1/2) sum_i eps_i^a sin(k.s_i)
    return np.array([0.5*sum(eps[i][a]*np.sin(np.dot(k,s[i])) for i in range(4)) for a in range(3)])
def Lam(k): return 2*(np.mean([np.cos(np.dot(k,s[i])) for i in range(4)])-1)   # net Laplacian symbol (2cos w - 2 on shell)
def Aop(k,lattice=True):
    K=Kvec(k) if lattice else np.array(k)
    L=Lam(k) if lattice else -c2*np.dot(K,K)
    cols=[]
    for c in range(6):
        e=np.zeros(6); e[c]=1; H=tens(e); tr=np.trace(H)
        out=L*H + c2*(np.outer(K,K@H)+np.outer(K@H,K)-np.outer(K,K)*tr)
        cols.append(vec(out))
    return np.array(cols).T
# eigenvalues for several k
rng=np.random.default_rng(1)
for scale in (0.05,0.1,0.2,0.4):
    k=scale*np.array([0.3,0.5,0.81]);
    ev=np.sort(np.linalg.eigvals(Aop(k)).real)
    evc=np.sort(np.linalg.eigvals(Aop(k,False)).real)
    print('|k|=%.3f lattice ev'%np.linalg.norm(k),np.round(ev,9),' continuum',np.round(evc,9))
    res['A_k%.3f'%np.linalg.norm(k)]={'lattice':ev.tolist(),'continuum':evc.tolist()}
# order of the gauge-mode eigenvalue delta=Lam + c2 K^2 : expansion
a,b,c_=sp.symbols('a b c',positive=True)  # half components of k
F=sp.cos(a)*sp.cos(b)*sp.cos(c_)
Lm=2*(F-1)
Kx=2*sp.sin(a)*sp.cos(b)*sp.cos(c_); Ky=2*sp.sin(b)*sp.cos(a)*sp.cos(c_); Kz=2*sp.sin(c_)*sp.cos(a)*sp.cos(b)
delta=Lm+sp.Rational(1,4)*(Kx**2+Ky**2+Kz**2)
t=sp.Symbol('t')
ser=sp.series(delta.subs({a:t*a,b:t*b,c_:t*c_}),t,0,5).removeO()
print('delta = Lam + c^2 K^2 =',sp.factor(sp.simplify(ser)))
res['delta_series_in_half_k(a,b,c)']=str(sp.factor(sp.simplify(ser)))
# the "gauge-eigenvalue" = delta ? check numerically: eigenvalues of A on gauge direction
k=np.array([0.3,0.5,0.81])*0.4
Kk=Kvec(k); h=tens(np.zeros(6)); xi=np.array([0.3,-0.7,0.2]); Hg=np.outer(Kk,xi)+np.outer(xi,Kk)
Ag=Aop(k)@vec(Hg); print('A gauge mode: ratio',Ag[:3]/vec(Hg)[:3],'delta num',float(delta.subs({a:k[0]/2,b:k[1]/2,c_:k[2]/2})))
# sign of lattice gauge eigenvalue: sample all directions: min/max of delta/(|k|^4)
vals=[]
for _ in range(2000):
    d=rng.normal(size=3); d/=np.linalg.norm(d); k=0.05*d
    vals.append(float(delta.subs({a:k[0]/2,b:k[1]/2,c_:k[2]/2}))/0.05**4)
res['delta_over_k4_range']=[min(vals),max(vals)]; print('delta/k^4 range',min(vals),max(vals))
json.dump(res,open('<local-path>','w'),indent=1,default=str)
