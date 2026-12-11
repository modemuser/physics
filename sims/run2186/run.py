"""Run 2186 main: moments of the walk's current for spin and orbit; far field of the flow."""
import numpy as np, json, sys, time
from lib2186 import *
N=int(sys.argv[1]) if len(sys.argv)>1 else 64
T=3
res=dict(N=N,T=T,cases=[])
def measure(psis,m):
    """incoherent mixture of the states in psis: tick-averaged flux, pi, L, S, energy, moments"""
    X=coords(N); fl=np.zeros((3,N,N,N)); pi=np.zeros((3,N,N,N)); L=S=E=0.0
    for p0 in psis:
        l,s=Lz_Sz(p0); L+=l/len(psis); S+=s/len(psis); E+=energy(p0,m)/len(psis)
        p=p0.copy()
        for t in range(T):
            pi+=canon_momentum(p)/(T*len(psis))
            f=np.zeros((3,N,N,N)); p=step(p,m,f); fl+=f/(T*len(psis))
    momN=float((X[0]*fl[1]-X[1]*fl[0]).sum())          # sum x x j_N (z), per tick
    momP=float((X[0]*pi[1]-X[1]*pi[0]).sum())
    symxy=float((X[0]*fl[1]+X[1]*fl[0]).sum())
    net=[float(fl[a].sum()) for a in range(3)]
    return dict(L=L,S=S,E=E,momN=momN,momE=E*momN,momP=momP,sym_xy=symxy,net_flux=net),fl,pi
for m in [0.3,0.5,0.8]:
    refs,cnt=rest_refs(m)
    U0=U_b(np.zeros((1,3)),m)[0]
    for sig in [5.0,6.5,8.0]:
        t0=time.time()
        rA=[packet(N,sig,m,refs[('up','w')])]
        rA2=[packet(N,sig,m,refs[('up','t')])]
        rD=[packet(N,sig,m,refs[('dn','w')])]
        vB=[packet(N,sig,m,refs[('up','w')],vortex=1),packet(N,sig,m,refs[('dn','w')],vortex=1)]
        row=dict(m=m,sig=sig,wt_counts=cnt)
        for name,ps in (('rest_up_w',rA),('rest_up_t',rA2),('rest_dn_w',rD),('vortex_mix',vB)):
            d,fl,pi=measure(ps,m); row[name]=d
        A=row['rest_up_w']; B=row['vortex_mix']
        for key,lab in (('momE','E'),('momP','P')):
            Mx=np.array([[A['L'],A['S']],[B['L'],B['S']]]); y=np.array([A[key],B[key]])
            a,b=np.linalg.solve(Mx,y); row['fit_'+lab]=dict(a=float(a),b=float(b),g=float(b/a) if abs(a)>1e-12 else None)
        # symmetric source
        a=(row['fit_E']['a']+row['fit_P']['a'])/2; b=(row['fit_E']['b']+row['fit_P']['b'])/2
        row['fit_sym']=dict(a=a,b=b,g=b/a)
        JA=A['L']+A['S']; JB=B['L']+B['S']
        row['drag_ratio_E']=(A['momE']/JA)/(B['momE']/JB)
        row['drag_ratio_sym']=((A['momE']+A['momP'])/2/JA)/((B['momE']+B['momP'])/2/JB)
        row['m_over_tan_m']=m/np.tan(m); row['secs']=time.time()-t0
        res['cases'].append(row); print(json.dumps(row),flush=True)
        json.dump(res,open('results.json','w'),indent=1)
