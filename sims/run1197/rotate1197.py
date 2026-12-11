# Run 1197b: is one fixed recombination of the even ten Einstein's ten?
# Halves at a moment of rest (derived, run 1197a): bits forward (om(x)+om(x-am))/4, ticks back
# (al(x)+al(x+am))/4, for each table. Fit the best fixed linear map (with a constant) from the
# even part to each target over many cells and pairs of fields; test on others.
import numpy as np
rng=np.random.default_rng(1197); a=0.02
m=np.array([(1,1,1),(1,-1,-1),(-1,1,-1),(-1,-1,1)],float)/np.sqrt(3); c=m@m.T
iu=np.triu_indices(4)
def sample():
    B=[((lambda v:v/np.linalg.norm(v)*rng.uniform(3,6))(rng.normal(size=3)),rng.uniform(.05,.4),rng.uniform(.05,.4)) for _ in range(2)]
    u=lambda x,s: sum(b[1+s]/np.linalg.norm(x-b[0]) for b in B)
    g=lambda x,s: sum(-b[1+s]*(x-b[0])/np.linalg.norm(x-b[0])**3 for b in B)
    o=np.zeros(3); f=np.zeros((2,4)); bk=np.zeros((2,4))
    for s in range(2):
        for k in range(4):
            f[s,k]=((1+u(o,s))/2+(1+u(o-a*m[k],s))/2)/4; bk[s,k]=((1-u(o,s))/2+(1-u(o+a*m[k],s))/2)/4
    t=f+bk; x=f-bk
    ev=lambda T:((T+T.T)/2)[iu]
    whole=ev(np.outer(t[0],t[1])-c*np.outer(x[0],x[1])); tick=ev(np.outer(t[0],t[1]))
    halves=np.concatenate([ev((1-c)*np.outer(f[0],f[1])),ev((1-c)*np.outer(bk[0],bk[1])),ev((1+c)*np.outer(f[0],bk[1])),ev((1+c)*np.outer(bk[0],f[1]))])
    up,um=u(o,0),u(o,1); gp,gm=g(o,0),g(o,1); L=(1+up)*(1+um); N=(1-up*um)/L
    St=np.outer(gp,gm)+np.outer(gm,gp)-np.eye(3)*(gp@gm)
    tg=dict(stress=St[np.triu_indices(3)],density=[gp@gm],gothic_space=[1-up*um],sum_of_fields=[up+um],ruler=[L],clock=[N],ruler_sq=[L*L],clock_sq=[N*N])
    return dict(whole=whole,tickings=tick,halves=halves),tg
S=[sample() for _ in range(900)]
def fit(feat,targ):
    X=np.array([s[0][feat] for s in S]); Y=np.array([s[1][targ] for s in S])
    X=(X-X[:600].mean(0))/(X[:600].std(0)+1e-300); X=np.hstack([X,np.ones((len(X),1))])
    W=np.linalg.lstsq(X[:600],Y[:600],rcond=None)[0]; r=X[600:]@W-Y[600:]
    return min(1.0,np.sqrt((r**2).mean())/Y[600:].std())
print("left over after the best fixed recombination, as a share of the target's spread (0 = it is there, 1 = it is not)")
print("%-14s %10s %10s %10s"%("target","whole chi","tickings","halves"))
for tg in ["stress","density","gothic_space","sum_of_fields","ruler","clock","ruler_sq","clock_sq"]:
    print("%-14s %10.1e %10.1e %10.1e"%(tg,fit("whole",tg),fit("tickings",tg),fit("halves",tg)))
