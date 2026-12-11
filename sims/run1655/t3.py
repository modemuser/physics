from lib import *
Pt=np.diag([1,0,0,0]).astype(complex); Ps=np.diag([0,1,1,1]).astype(complex)
def Sth(t): return np.exp(-1j*t)*Pt-np.exp(1j*t)*Ps
def V_S(k,t,place):
    k=np.asarray(k,float); A=Astar(k); B=Arev(k); S=Sth(t); Sd=S.conj().T
    if place=='both_same': M=blk(S@A,S@B)
    if place=='f_only': M=blk(S@A,B.astype(complex))
    if place=='f_S_b_Sdag': M=blk(S@A,Sd@B)
    if place=='both_after': M=blk(A@S,B@S)
    if place=='sameS_fbS': M=blk(S@A,S.conj()@B)
    return Rev@M@S8
for place in ['both_same','f_only','f_S_b_Sdag','both_after','sameS_fbS']:
    print(place)
    for t in [0.1,0.3]:
        print(' th',t,'k=0',ev(V_S([0,0,0],t,place)))
        print('     k=.05',ev(V_S([.03,.04,0],t,place)))
