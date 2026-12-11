"""run1646 part C: E3. Third-law exponent c: body A (one place) marks at m_A = m_A0 (1 - c U) in the field U = U_B(A) of a far body B (q_B = 1).
Rules for A as functions of its arrivals In and local clock N = alpha/omega at A (from B's field only). Exact two-body counts. Writes resC.json"""
import sys, json; sys.path.insert(0,'<local-path>')
from lib2 import *
rules={
 'fixed chance per arrival q0 In':        lambda In,N,k: k*1.0,
 'chance per arrival x clock q0 N In':    lambda In,N,k: k*N,
 'rate on own clock  mu0 N':              lambda In,N,k: k*N/In,
 'rate, no clock  mu0':                   lambda In,N,k: k/In,
 'marks ~ In^2 (meeting of ticks)':       lambda In,N,k: k*In/0.5,
 'rate on clock, times In/(T/2)':         lambda In,N,k: k*N*In/0.5/In,   # = k N /(T/2)... placeholder equal to rate on clock times const (checked equal)
}
K={'fixed chance per arrival q0 In':0.3,'chance per arrival x clock q0 N In':0.3,'rate on own clock  mu0 N':0.06,'rate, no clock  mu0':0.06,'marks ~ In^2 (meeting of ticks)':0.3}
rules.pop('rate on clock, times In/(T/2)')
OUT={}
A=(0,0,0)
for D in (16,32,64,128):
    B=(D,0,0)
    c=Cluster([A,B]); iA=c.ix[A]; excl=set([A]+[tuple(np.array(A)+sg) for sg in SIG])
    res={}
    for name,f in rules.items():
        k=K[name]
        def run(withB):
            qA=0.1; qB=1.0 if withB else 0.0
            for it in range(200):
                In,d,m,me=c.solve([qA,qB])
                if withB:
                    Ib=c.field_at(A,d,exclude=excl); N=Ib/(1-Ib)   # alpha/omega, T=1
                else: N=1.0
                qn=f(In[iA],N,k)
                if abs(qn-qA)<1e-14: qA=qn; break
                qA=qn
            In,d,m,me=c.solve([qA,qB])
            Ib=c.field_at(A,d,exclude=excl) if withB else 0.5
            return me[0],qA,2-4*Ib
        m0,q0,U0=run(False); m1,q1,U1=run(True)
        res[name]=dict(m0=float(m0),m1=float(m1),U=float(U1),c=float(-(m1/m0-1)/U1))
    OUT[f'd{D/2:.0f}cubes']=res
    print(D/2,{k:round(v['c'],4) for k,v in res.items()},'U',round(list(res.values())[0]['U'],5),flush=True)
json.dump(OUT,open('<local-path>','w'),indent=1)
save_cache()
