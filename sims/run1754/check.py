import numpy as np
N=lambda U:(2-U)/(2+U)
m=0.37; g=1e-4; n=1000
K=np.array([[0,-1],[1,0.]])
R=lambda a:np.cos(a)*np.eye(2)-np.sin(a)*K
for h in [1,5,20]:
    P1,P2=0.01,0.01+g*h
    # words with Sturmian dealing p=round(N n)
    d=m*n*(N(P1)-N(P2)); first=m*g*h*n
    print(h,d,first,abs(d-first),(P1**2/(2+P1)-P2**2/(2+P2))*m*n)
    v=np.array([1.,0.3]); a=n*N(P1)*m;b=n*N(P2)*m
    I=np.linalg.norm(R(a)@v+R(b)@v)**2
    print(' fringe',I,2*v@v*(1+np.cos(a-b)))
