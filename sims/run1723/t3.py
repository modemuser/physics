# B: algebra of the shares (exact fractions); C(i): exact shares of the family step's shift theta (integer arithmetic)
from fractions import Fraction as F
import itertools, numpy as np, sys
sys.path.insert(0,'<local-path>')
a,w=F(1,3),F(2,3)
print('(i) whole tick: a*w =',a*w,' per third if additive:',a*w/3)
print('(ii-a) pure thirds: local shares (1,0) or (0,1): products 0, sum 0')
def cumul(seq):   # seq of 't' (tick-third) / 'b' (bit-third); product of cumulative shares after each third
    out=[];nt=nb=0
    for s in seq:
        nt+=(s=='t'); nb+=(s=='b'); n=nt+nb
        out.append(F(nt,n)*F(nb,n))
    return out
for nt in (1,2):
    for seq in sorted(set(itertools.permutations('t'*nt+'b'*(3-nt)))):
        c=cumul(seq); inc=[c[0]]+[c[i]-c[i-1] for i in range(1,3)]
        print('(ii-c) cumulative',''.join(seq),'products',[str(x) for x in c],'increments',[str(x) for x in inc],'sum',sum(inc))
print('(ii-b) self-similar thirds: each third a*w =',a*w,' tick = 3 a w =',3*a*w,'  equals w iff a=1/3:  3a(1-a)=1-a -> a in',[F(1,3),F(1)])
for al in (F(1,2),F(1,3),F(1,4)):
    print('alpha',al,'omega',1-al,'R1 tick',al*(1-al),'R1 third',al*(1-al)/3,'R2 third',al*(1-al),'R2 tick',3*al*(1-al),'omega',1-al)
# C(i): theta shares. E8 Cartan in the tower's numbering (Bourbaki), roots as simple-root coefficients
C=np.array([[2,0,-1,0,0,0,0,0],[0,2,0,-1,0,0,0,0],[-1,0,2,-1,0,0,0,0],[0,-1,-1,2,-1,0,0,0],[0,0,0,-1,2,-1,0,0],[0,0,0,0,-1,2,-1,0],[0,0,0,0,0,-1,2,-1],[0,0,0,0,0,0,-1,2]],dtype=object)
def mirror(i):
    M=np.eye(8,dtype=object)
    for b in range(8): M[i,b]-=C[i,b]
    return M
A78=mirror(7).dot(mirror(6)); P=A78.dot(A78)   # as in FamilyHelix: A78 = mirror8*mirror7
A78=mirror(7).dot(mirror(6)); P=A78.dot(A78)
th=np.array([2,3,4,6,5,4,3,2],dtype=object)
ip=lambda x,y: x.dot(C.dot(y))
Nth=th+P.dot(th)+P.dot(P).dot(th)
print('P^3=1',(P.dot(P).dot(P)==np.eye(8,dtype=object)).all(),'<th,th>',ip(th,th),'N theta',Nth,'<th,Nth>',ip(th,Nth),'<Nth,Nth>',ip(Nth,Nth))
par=ip(th,Nth/3)  # = |proj theta|^2 since proj = Nth/3 is the orthogonal projector onto fixed space
print('share of |theta|^2 along the arrow (fixed space of P):',F(int(par*3),int(3*ip(th,th))) if False else par/ip(th,th),' across (A2 plane):',1-par/ip(th,th))
print('product of these shares',(par/ip(th,th))*(1-par/ip(th,th)))
print('<theta,P theta>',ip(th,P.dot(th)),' cos of rotation = ',F(int(ip(th,P.dot(th))),int(ip(th,th))))
