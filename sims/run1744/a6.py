from c44 import *
from a1 import Wmat
# m = pi/2: W = -K U. Claim: period product = +- K^p U^e with e a signed alternating sum of gaps
k=np.array([.3,.2,.1])*0.5; U=U0(k); Kp=Kr
for q in (Fr(1,2),Fr(1,3),Fr(2,3),Fr(1,4),Fr(2,9),Fr(4,9),Fr(1,9),Fr(5,9),Fr(1,5),Fr(2,5)):
    wd=word(q); M=np.eye(16)
    for e in wd: M=((-Kp@U) if e else U)@M
    p=sum(wd); best=None
    for e in range(-len(wd),len(wd)+1):
        for sg in (1,-1):
            P=sg*np.linalg.matrix_power(Kp,p)@(np.linalg.matrix_power(U,e) if e>=0 else np.linalg.matrix_power(U.T,-e))
            d=abs(M-P).max()
            if best is None or d<best[0]: best=(d,e,sg)
    print("q=%-4s r=%d p=%d  M = %+d K^p U^e with e=%d (err %.1e) => band speed |e|/r = %.4f of the free speed; p %s"%(q,len(wd),p,best[2],best[1],best[0],abs(best[1])/len(wd),"odd: M^2 ~ +-1 flat, e=0?" if p%2 else "even"))
