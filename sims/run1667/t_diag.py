import numpy as np, run
SC=10
def go(thf, Df, M=100., x0=500., sx=30., T=500*SC, nn=1000, xs=150., trace=False):
    xg=xs+np.arange(nn).astype(float); U=M/xg; N,psi,L=run.prof(U)
    th=thf(N,L); D=Df(N,L); h=run.dither(D)-1
    w=run.Walk(th,h); env=np.exp(-(xg-x0)**2/(4*sx**2)); env/=np.sqrt((env**2).sum())
    w.launch(env)
    out=[]
    for t in range(T):
        w.step()
        if t%(T//5)==T//5-1:
            p=w.prob(); out.append(round(float((p*xg).sum()/p.sum()-x0),2))
    return out
th0=0.4
print('V1 D const, theta = th0 N (mass gradient):', go(lambda N,L: th0*N, lambda N,L: SC+0*N))
print('V2 theta const, D = SC/N (hold gradient):', go(lambda N,L: th0+0*N, lambda N,L: SC/N))
print('V3 free:', go(lambda N,L: th0+0*N, lambda N,L: SC+0*N))
print('V4 D=SC/N theta=th0*SC... same as c-ish? theta=th0 (node) D=SC/N');
