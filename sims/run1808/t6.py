from common import *
import itertools
m=0.3
W0=W16(np.zeros(3),m)
H=(W0+W0.conj().T)/2+0.37*(W0-W0.conj().T)/2j
w,V=np.linalg.eigh(H)
lam=np.einsum('ia,ij,ja->a',V.conj(),W0,V); E=np.angle(lam)
order=np.argsort(E); E=E[order]; V=V[:,order]
print(np.round(E,5))
perms=list(itertools.permutations(range(4)))
def P4(p):
    M=np.zeros((4,4))
    for i in range(4): M[p[i],i]=1
    return M
good={}
for a in perms:
    for b in perms:
        Pa=np.kron(np.eye(2),P4(a)); Pb=np.kron(np.eye(2),P4(b))
        P=np.block([[Pa,np.zeros((8,8))],[np.zeros((8,8)),Pb]])
        if abs(P@W0-W0@P).max()<1e-12: good[a]=P
print('J commutes with W0:',[abs(J@W0-W0@J).max() for J in JT])
print('J commutes with S4 perms (max):',max(abs(J@P-P@J).max() for J in JT for P in good.values()))
J2=sum(J@J for J in JT)
levels={}
for i,e in enumerate(E):
    levels.setdefault(round(e,4),[]).append(i)
def cls(a):
    # cycle type
    seen=set(); c=[]
    for i in range(4):
        if i in seen: continue
        j=i;n=0
        while j not in seen: seen.add(j); j=a[j]; n+=1
        c.append(n)
    return tuple(sorted(c))
for e,idx in levels.items():
    S=V[:,idx]
    j2=np.linalg.eigvalsh((S.conj().T@J2@S+ (S.conj().T@J2@S).conj().T)/2)
    chars={}
    for a,P in good.items():
        chars.setdefault(cls(a),[]).append(np.trace(S.conj().T@P@S).real)
    print('E=%.4f dim %d  J2 eig %s'%(e,len(idx),np.round(j2,3)),' S4 chars',{k:round(np.mean(v),3) for k,v in chars.items()})
