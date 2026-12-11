# Run 1201: "the inside holds no more of a signal than the signal", for a box.
# State a[(x,y)] = amount coming into place x from place y on an inner link. Outer links: in-amounts given.
import numpy as np, itertools
rng=np.random.default_rng(1201)
D=[np.array(s) for s in itertools.product((1,-1),repeat=3)]
def build(cells):
    cells=[tuple(c) for c in cells]; S=set(cells); idx={}; outer=[]
    for x in cells:
        for d in D:
            y=tuple(np.array(x)-d)
            if y in S: idx[(x,y)]=len(idx)
            else: outer.append((x,y))
    m=len(idx); Q=len(outer); M=np.zeros((m,m)); B=np.zeros((m,Q)); Co=np.zeros((Q,m)); Do=np.zeros((Q,Q))
    oi={k:i for i,k in enumerate(outer)}
    for x in cells:
        ins=[idx[k] for k in idx if k[0]==x]; outs=[oi[k] for k in outer if k[0]==x]
        for (a,y),i in [(k,v) for k,v in idx.items() if k[0]==x]:
            j=idx[(y,x)]; M[j,ins]+=2/8; M[j,i]-=1; B[j,outs]+=2/8          # sent back to inner neighbour y
        for o in outs:
            Co[o,ins]+=2/8; Do[o,outs]+=2/8; Do[o,o]-=1                      # sent back out
    return M,B,Co,Do,m,Q
pts=[p for p in itertools.product(range(-5,6),repeat=3) if len({abs(c)%2 for c in p})==1]
shapes={"two":[(0,0,0),(1,1,1)],"loop of four":[(0,0,0),(1,1,1),(2,0,2),(1,-1,1)]}
for R2 in [4,8,12,19]: shapes["ball of %d"%len([p for p in pts if sum(c*c for c in p)<=R2])]=[p for p in pts if sum(c*c for c in p)<=R2]
print("S1  any signal in time: squares inside + squares sent out so far - squares put in so far (largest over 200 ticks); and the most the inside ever held of what was put in")
for name,cells in shapes.items():
    M,B,Co,Do,m,Q=build(cells); a=np.zeros(m); put=0; sent=0; worst=0; most=0
    for t in range(200):
        f=rng.normal(size=Q)*(t<120); o=Co@a+Do@f; a=M@a+B@f; put+=f@f; sent+=o@o
        worst=max(worst,abs(a@a+sent-put)); most=max(most,(a@a)/put)
    print("    %-13s %.1e ; share of the squares put in held inside at most %.3f"%(name,worst,most))
print("S2  steady signal of size one on one outer link, every pitch, hidden fillings left out (the signal cannot reach them):")
def reach(cells):          # the part of the inner amounts that is not hidden: spanned by the sums as received and as sent
    cells=[tuple(c) for c in cells]; S=set(cells); idx={}
    for x in cells:
        for d in D:
            y=tuple(np.array(x)-d)
            if y in S: idx[(x,y)]=len(idx)
    R=[]
    for x in cells:
        r=np.zeros(len(idx)); q=np.zeros(len(idx))
        for (a,b),v in idx.items():
            if a==x: r[v]=1
            if b==x: q[v]=1
        R+=[r,q]
    u,sv,vt=np.linalg.svd(np.array(R)); k=int((sv>1e-9).sum()); return vt[:k].T
th=np.linspace(0,2*np.pi,2001)
for name,cells in shapes.items():
    M,B,Co,Do,m,Q=build(cells); U=reach(cells); Mu=U.T@M@U; Bu=U.T@B
    print("      (check: step keeps the part that shows: %.1e ; signal enters only it: %.1e)"%(np.abs(M@U-U@Mu).max(),np.abs(B-U@Bu).max()))
    leak=np.abs(np.linalg.eigvals(Mu)).max(); best=0; bt=0; tot=0; k=Mu.shape[0]
    for o in range(Q):
        for t in th:
            g=U@np.linalg.solve(np.exp(1j*t)*np.eye(k)-Mu,Bu[:,o])
            if np.abs(g).max()>best: best=np.abs(g).max(); bt=t
            tot=max(tot,(np.abs(g)**2).sum())
    print("    %-13s largest size on an inner link %.4f (pitch %.3f of a turn) ; squares held inside per unit signal %.3f ; slowest leak %.4f a tick"%(name,best,bt/(2*np.pi),tot,leak))
