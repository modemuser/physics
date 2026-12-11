from pairlib import *
import pickle
raw=pickle.load(open('comm_cos0.pkl','rb'))
B=[sp.Matrix([[sp.Rational(x) for x in r] for r in b]) for b in raw]
Amat=sp.Matrix([list(b) for b in B]).T
def inA(M):
    try: Amat.gauss_jordan_solve(sp.Matrix(list(M))); return True
    except Exception: return False
def coords(M): return Amat.gauss_jordan_solve(sp.Matrix(list(M)))[0]
ide=[sp.Matrix([[sp.Rational(x) for x in r] for r in e]) for e in pickle.load(open('idems.pkl','rb'))]
def D2(X,Y): return blk(X,Y)
U08=Rev*S8
def Mcos0(Q1,Q2):
    A=S8*D2(Q1,Q2)*S8
    return sp.Matrix(sp.BlockMatrix([[A,sp.zeros(8,8)],[sp.zeros(8,8),T1*U08*A*U08.T*T1.T]]))
E=[sp.eye(4)]+Rq
print("M(1,0), M(0,1) equal the two centre idempotents:", [ (Mcos0(E[0],Z4)==e) or (Mcos0(Z4,E[0])==e) for e in ide])
Q1=Mcos0(Rq[0],Z4); Q2=Mcos0(Z4,Rq[0])
for nm,M in [("M(Rx,Rx)",Mcos0(Rq[0],Rq[0]))]:
    print(nm,"skew",M==-M.T,"sq=-1",M*M==-sp.eye(16))
# relation of the transport: is the second block exactly T1-conjugate? check K Q K^-1
Q=Mcos0(Rq[0],Rq[0]); Kinv=K.T
print("K Q K^T == Q:",K*Q*Kinv==Q,"  == -Q:",K*Q*Kinv==-Q, "in A:",inA(K*Q*Kinv))
print("Z Q Z == Q:",Zh*Q*Zh==Q)
Rev16=sp.diag(Rev,Rev); S16=sp.diag(S8,S8)
print("Rev16 commutes Q:",Rev16*Q==Q*Rev16,"  S16 commutes Q:",S16*Q==Q*S16)
# plain R_a on both hands: commutes with W at m=pi/2?
Uc=coeffs(U); KU=[K*Uc[e] for e in Uc]
def isComm(X): return all((X*M-M*X)==sp.zeros(16,16) for M in KU)
for nm,X in [("diag(R8,R8) [R_x on both fwd,bwd, both hands]",sp.diag(D2(Rq[0],Rq[0]),D2(Rq[0],Rq[0]))),
             ("hand1 only D2(Rx,Rx)",sp.diag(D2(Rq[0],Rq[0]),sp.zeros(8,8))),
             ("S16 D2D2(Rx) S16",S16*sp.diag(D2(Rq[0],Rq[0]),D2(Rq[0],Rq[0]))*S16),
             ("Z",Zh),("K",K),("Rev16",Rev16),("S16",S16),("M(Rx,Rx)",Q)]:
    print("commutes with W(pi/2,k) all k:",nm,isComm(X))
# the transported second hand: relation of T1 U08 to known
# joint spectrum at random k numeric
Qn=np.array(Q.tolist(),float); k=np.array([0.7,-1.3,2.1])
W=-np.array(K.tolist(),float)@num(U,k)
w,V=np.linalg.eig(Qn+0j)
print("eig Q:",np.round(sorted(w.imag),3))
print("W^2+1 max:",abs(W@W+np.eye(16)).max())
# joint eigen dims: projector onto Q=+i
Pp=(np.eye(16)-1j*Qn)/2; Wp=(np.eye(16)-1j*W)/2  # projector onto W=+i  (W^2=-1: (1 - iW)/2 ... eigen i->(1+1)/2=1)
print("dim Q=+i:",round(np.trace(Pp).real),"  dim W=+i:",round(np.trace(Wp).real),"  joint (+i,+i):",round(np.trace(Pp@Wp).real),"(+i,-i):",round(np.trace(Pp@(np.eye(16)-Wp)).real))
