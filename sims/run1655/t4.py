from lib import *
h=np.ones(4)/2
Pt_h=np.outer(h,h).astype(complex); Ps_h=np.eye(4)-Pt_h
def Sth(t,Pt): return np.exp(-1j*t)*Pt-np.exp(1j*t)*(np.eye(4)-Pt)
def V_S(k,t,place,Pt):
    k=np.asarray(k,float); A=Astar(k); B=Arev(k); S=Sth(t,Pt); Sd=S.conj().T
    M={'both_same':blk(S@A,S@B),'f_only':blk(S@A,B.astype(complex)),'f_S_b_Sdag':blk(S@A,Sd@B),'both_after':blk(A@S,B@S)}[place]
    return Rev@M@S8
for name,Pt in [('real',np.diag([1,0,0,0]).astype(complex)),('h',Pt_h)]:
  for place in ['both_same','f_only','f_S_b_Sdag','both_after']:
    print(name,place)
    for t in [0.1,0.3]:
        e=ev(V_S([0,0,0],t,place,Pt)); print(' th',t,'k=0',e)
