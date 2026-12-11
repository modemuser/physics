import numpy as np
PI=[1,2,0]
U=np.uint64
class Net:
    def __init__(s,L,SH,P,w=0):
        s.L,s.SH,s.P,s.w=L,list(SH),P,w
        s.mask=U((1<<L)-1); s.wb=U(1<<w)
    def rot(s,x,k):
        k%=s.L
        if k==0: return x
        return ((x<<U(k))|(x>>U(s.L-k)))&s.mask
    def step(s,p,q,r,wall):
        nor=(~(p|q))&s.mask
        r2=r^nor
        tape=None
        if wall:
            tape=(r&s.wb)>>U(s.w)
            r2=r2^(r&s.wb)
        g=[p,q,r2]
        return (s.rot(g[1],s.SH[0]),s.rot(g[2],s.SH[1]),s.rot(g[0],s.SH[2])),tape
    def back(s,p,q,r,tape=None):
        y=[p,q,r]; g=[None]*3
        for j in range(3): g[PI[j]]=s.rot(y[j],-s.SH[j])
        gp,gq,r2=g
        nor=(~(gp|gq))&s.mask
        rr=r2^nor
        if tape is not None:
            rr=(rr&~s.wb&s.mask)|(tape<<U(s.w))
        return gp,gq,rr
    def F(s,p,q,r,tapes=None):
        for j in range(s.P):
            (p,q,r),t=s.step(p,q,r,j==0)
            if tapes is not None and j==0: tapes.append(t)
        return p,q,r
    def key(s,p,q,r): return p|(q<<U(s.L))|(r<<U(2*s.L))
    def unkey(s,k): return k&s.mask,(k>>U(s.L))&s.mask,(k>>U(2*s.L))&s.mask
