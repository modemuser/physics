import numpy as np, json
from tower import *
out={}
for name,J,Iw in [("left hand (J_L, i-candidates D2(R_a,R_a))",JL,[D2(Rx,Rx),D2(Ry,Ry),D2(Rz,Rz)]),
                  ("right hand (J_R, i-candidates D2(L_a,L_a))",JR,[D2(Lx,Lx),D2(Ly,Ly),D2(Lz,Lz)])]:
    print("==",name)
    print(" J^2=-1:",np.allclose(J@J,-np.eye(8))," ZJ=-JZ:",np.allclose(Zfb@J,-J@Zfb))
    obs=[Zfb,J@Zfb]   # the Bell instance's analysers A(a)=cos2a Z + sin2a JZ span these
    alg=algebra(obs,8); com=commutant(obs,8)
    print(" algebra of measured observables {Z, JZ}: real dim",len(alg)," commutant dim",len(com))
    # is the algebra M2(R)? check it contains J (= -Z * JZ ... ) and centre
    cen=[c for c in commutant(alg,8)]
    # commutant structure: test whether quaternions D2(R_a,R_a) lie in it
    for k,I in enumerate(Iw):
        print("  i-candidate",k,": I^2=-1",np.allclose(I@I,-np.eye(8)),", commutes with Z,J:",
              np.allclose(I@Zfb,Zfb@I),np.allclose(I@J,J@I),", antisymmetric:",np.allclose(I.T,-I))
    # Pauli Y via an i in the commutant: Y = I J
    I=Iw[2]; Y=I@J
    print("  Y=I J symmetric:",np.allclose(Y,Y.T),"Y^2=1:",np.allclose(Y@Y,np.eye(8)),
          "anticommutes with Z, JZ:",np.allclose(Y@Zfb,-Zfb@Y),np.allclose(Y@J@Zfb,-J@Zfb@Y))
    alg3=algebra([Zfb,J@Zfb,Y],8); com3=commutant([Zfb,J@Zfb,Y],8)
    print("  algebra {Z, JZ, IJ}: dim",len(alg3),"commutant dim",len(com3),
          "; contains I:", np.linalg.matrix_rank(np.array([a.reshape(-1) for a in alg3]+[I.reshape(-1)]))==len(alg3))
    # commutant of {Z,JZ} is it M4(R)? check: dim 16 and it is closed and simple: centre dim
    comalg=algebra(com,8)
    centre=[c for c in com if all(np.allclose(c@d,d@c) for d in com)]
    print("  commutant closed dim",len(comalg),"; centre of commutant (in span):",
          len(commutant(com,8)) )
    # the Bell plane: is span(e0, Je0) invariant under I ?
    e1=J@e0
    P=np.outer(e0,e0)+np.outer(e1,e1)
    print("  I maps the rebit plane into itself:",np.allclose(P@I@P,I@P), "; |P I e0| =",np.linalg.norm(P@I@e0))
    out[name]=dict(alg=len(alg),com=len(com),alg3=len(alg3),com3=len(com3))
# The tick's coin: S8 = 2 w w^T - 1 (CRY-692: no real J commuting).  w from MirrorLinks? use the statement only.
json.dump(out,open('C_results.json','w'),indent=1)
