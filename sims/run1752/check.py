import numpy as np, itertools, math
rng=np.random.default_rng(1)
c=math.sqrt(3)/2
def boost(phi,T,x):
    x=list(x); T2=math.cosh(phi)*T+math.sinh(phi)*x[0]/c
    x0=c*math.sinh(phi)*T+math.cosh(phi)*x[0]; x[0]=x0; return T2,x
# 1 Q invariance
for _ in range(5):
    phi=rng.normal(); T=rng.normal(); x=rng.normal(size=3)
    T2,x2=boost(phi,T,x)
    Q=lambda T,x: sum(t*t for t in x)-0.75*T*T
    assert abs(Q(T,x)-Q(T2,x2))<1e-9
# link: e_0 -> T=1, x = s_0 ; Q=0 stays null
s0=[.5,.5,.5]; T2,x2=boost(.7,1,s0); assert abs(sum(t*t for t in x2)-.75*T2**2)<1e-9
# 2 time dilation, contraction
phi=.8; v=math.tanh(phi); g=math.cosh(phi); assert abs(g-1/math.sqrt(1-v*v))<1e-12
T2,_=boost(phi,5,[0,0,0]); assert abs(T2-5*g)<1e-12
L=3.0; T1=2.0; T2e=T1-v*L/c   # events (T1,0),(T2e,L) same T'
a=boost(phi,T1,[0,0,0]); b=boost(phi,T2e,[L,0,0]); assert abs(a[0]-b[0])<1e-12
assert abs((b[1][0]-a[1][0])-L/g)<1e-12
# 3 velocity addition
u,w=.3,.5; T=2.0
T2,x2=boost(math.atanh(w),T,[c*u*T,0,0]); assert abs(x2[0]/c/T2-(u+w)/(1+u*w))<1e-12
# 4 no cloning
x=np.zeros(8);x[0]=1; y=np.zeros(8);y[0]=.5;y[1]=math.sqrt(3)/2
print('x.y',x@y,'(x.y)^2',(x@y)**2)
# 5 Weyl
N=5; w=np.exp(2j*np.pi/N); S=np.roll(np.eye(N),1,axis=0); Z=np.diag(w**np.arange(N))
assert np.allclose(S@Z, w*Z@S) or np.allclose(S@Z, np.conj(w)*Z@S); print('S Z = w^%s Z S'%('+1' if np.allclose(S@Z,w*Z@S) else '-1'))
# 6 light cone on torus n=3: K support within t place-steps
n=3
links=[(i,b,x) for i in range(4) for b in (0,1) for x in itertools.product(range(n),repeat=4)]
idx={l:k for k,l in enumerate(links)}
def dst(l):
    i,b,x=l; x=list(x); x[i]=(x[i]+(1 if b else -1))%n; return tuple(x)
K=np.zeros((len(links),)*2)
for a in links:
    for bb in links:
        if dst(bb)==a[2]: K[idx[a],idx[bb]]+=.25
        if bb==(a[0],1-a[1],dst(a)): K[idx[a],idx[bb]]-=1  # rev(a)=(i,!b,dst a)
# K a b: b = rev a ; rev a = (a0,!a1,dst a)
j=idx[(0,1,(0,0,0,0))]
v=np.zeros(len(links));v[j]=1
def dist(p):  # torus L1 distance in the 4 link coords from origin
    return sum(min(q,n-q) for q in p)
for t in range(1,4):
    v=K@v
    mx=max(dist(links[k][2]) for k in np.nonzero(np.abs(v)>1e-12)[0])
    print('t',t,'max place dist of support',mx)
    # source of start link is origin; support places within t
    assert mx<=t
print('ok')
