from common import *
import itertools
m=0.3
W0=W16(np.zeros(3),m)
ev,V=np.linalg.eig(W0)
print('T1 entries',np.unique(np.round(T1,6)))
perms=list(itertools.permutations(range(4)))
def P4(p):
    M=np.zeros((4,4))
    for i in range(4): M[p[i],i]=1
    return M
good=[]
for a in perms:
    for b in perms:
        Pa=np.kron(np.eye(2),P4(a)); Pb=np.kron(np.eye(2),P4(b))
        P=np.block([[Pa,np.zeros((8,8))],[np.zeros((8,8)),Pb]])
        if abs(P@W0-W0@P).max()<1e-12: good.append((a,b))
print(len(good))
print(good[:30])
# also check U0(0) alone and X alone
for a in perms:
    Pa=np.kron(np.eye(2),P4(a)); P=np.block([[Pa,np.zeros((8,8))],[np.zeros((8,8)),Pa]])
    c1=abs(P@U0k(np.zeros(3))-U0k(np.zeros(3))@P).max(); c2=abs(P@X16-X16@P).max()
    if a in [(1,0,2,3),(1,2,0,3),(0,1,3,2)]: print(a,c1,c2)
print(np.round(T1,3))
