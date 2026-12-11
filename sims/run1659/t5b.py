from lib_gauge import *
N=6; Ns=N**3; rng=np.random.default_rng(11)
th=[rng.uniform(-1,1,(N,N,N)) for _ in range(3)]
I=np.eye(Ns); T2l=np.kron(T2,I); P=np.kron(np.eye(8),refl(N)); Vr=tickmat(N,R,th)
def err(A,B): return float(abs(A-B).max())
def mk(s,shift):
    t=[]
    for a in range(3):
        x=np.zeros((N,N,N))
        for n in np.ndindex(N,N,N):
            nn=[(-c)%N for c in n]
            if shift: nn[a]=(nn[a]-1)%N
            x[n]=s*th[a][tuple(nn)]
        t.append(x)
    return t
for s in (1,-1):
    for shift in (0,1):
        print('s',s,'shift',shift, err(T2l@P@tickmat(N,L,mk(s,shift))@P@T2l.T,Vr))
# check: P Vl P vs tick with -L
print('P Vl(th) P  vs tick(-L, thetatilde) ', end='')
for s in (1,-1):
    for shift in (0,1):
        print(s,shift,err(P@tickmat(N,L,th)@P,tickmat(N,[-g for g in L],mk(s,shift))),end=' | ')
print()
# is the failure from non-covariance? find any link config th2 s.t. T2 P Vl(th2) P T2^T = Vr(th): least squares is hard; test with a single link nonzero
for a in range(3):
  for lab,(s,shift) in (('A',(1,0)),('B',(-1,0)),('C',(1,1)),('D',(-1,1))):
    t=[np.zeros((N,N,N)) for _ in range(3)]; t[a][1,2,3]=0.7
    thr=[np.zeros((N,N,N)) for _ in range(3)]
    for b in range(3):
        for n in np.ndindex(N,N,N):
            nn=[(-c)%N for c in n]
            if shift: nn[b]=(nn[b]-1)%N
            thr[b][n]=s*t[b][tuple(nn)]
    print('single link axis',a,lab,err(T2l@P@tickmat(N,L,thr)@P@T2l.T,tickmat(N,R,t)))
