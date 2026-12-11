from sixlib import *
print(len(UP), len(DOWN))
# check Y,T3,Q against tower's whole-number forms: Y6=(-2,-2,-2,3,3) on plus set; T2=(0,0,0,1,-1); Q3=(-1,-1,-1,3,0)
Y6=[-2,-2,-2,3,3]; T2=[0,0,0,1,-1]; Q3=[-1,-1,-1,3,0]
def plus(v): return [i for i in range(5) if sg(v)[i]==1]
ok=True
for v in UP:
    P=plus(v)
    assert len(P)%2==0
    ok &= (sum(Y6[i] for i in P)==6*q(Yw,x(v))) and (sum(T2[i] for i in P)==2*q(T3w,x(v))) and (sum(Q3[i] for i in P)==3*q(Qw,x(v)))
print("x-form equals tower's plus-set whole-number forms on all 16:",ok)
names={}
def kind(v):
    xv=x(v); T3=q(T3w,xv); Y=q(Yw,xv); Qv=q(Qw,xv); T3R=q(T3Rw,xv)
    col=[xv[i]+ (-sum(xv[:3])/3 ) for i in range(3)]  # colour weights relative: x_i - mean
    cc=tuple(xv[i]-sum(xv[:3])/3 for i in range(3))
    return T3,Y,Qv,T3R,cc
rows=[]
for v in UP:
    T3,Y,Qv,T3R,cc=kind(v)
    xv=x(v); hand2 = 'L' if T3!=0 else 'R'
    # label
    P=plus(v)
    s3=xv[3]; s4=xv[4]; sc=sum(xv[:3])
    if T3!=0: nm=('Q_L' if sc!=R(1,2)*1 and abs(sc)==R(1,2) else 'L')
    rows.append((v,P,T3,Y,Qv,T3R,cc))
def nm(v):
    T3,Y,Qv,T3R,cc=kind(v)
    col = 'colour' if any(c!=0 for c in cc) else 'singlet'
    return {(R(2,3),'t'):'u_L'}.get(0,None)
def label(v):
    T3,Y,Qv,T3R,cc=kind(v)
    trip = any(c!=0 for c in cc)
    return (Qv,Y,T3, trip)
std={ (R(2,3),R(1,6),R(1,2),True):'u_L',(R(-1,3),R(1,6),R(-1,2),True):'d_L',
      (R(-2,3),R(-2,3),0,True):'u^c',(R(1,3),R(1,3),0,True):'d^c',
      (0,R(-1,2),R(1,2),False):'nu_L',(R(-1),R(-1,2),R(-1,2),False):'e_L',
      (R(1),R(1),0,False):'e^c',(0,0,0,False):'nu^c'}
NAME={}
print("v(coeffs)  plus-set  Q  Y  T3  T3R  colour-weights  ->  name  [hand C2: L if T3!=0]")
for v,P,T3,Y,Qv,T3R,cc in rows:
    n=std[(Qv,Y,T3,any(c!=0 for c in cc))]; NAME[v]=n
    print(v,P,Qv,Y,T3,T3R,tuple(cc),n,'L' if T3!=0 else 'R')
from collections import Counter
print(Counter(NAME.values()))
import pickle; pickle.dump(NAME,open('names.pkl','wb'))
# B-L check: u_L should have B-L=1/3, e^c +1 etc ; with BLw
print({n:q(BLw,x(v)) for v,n in NAME.items()})
