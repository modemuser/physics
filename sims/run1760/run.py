import numpy as np, itertools
# exact matrices copied from Physics/SpaceTime/ThirdsOnLinks.lean (Lx, Ly, Lz)
Lx=np.array([[0,-1,0,0],[1,0,0,0],[0,0,0,-1],[0,0,1,0]],complex)
Ly=np.array([[0,0,-1,0],[0,0,0,1],[1,0,0,0],[0,-1,0,0]],complex)
Lz=np.array([[0,0,0,-1],[0,0,-1,0],[0,1,0,0],[1,0,0,0]],complex)
def swap(d):
    S=np.zeros((d*d,d*d))
    for i in range(d):
        for j in range(d): S[j*d+i,i*d+j]=1
    return S
def analyse(name,Rs):
    d=Rs[0].shape[0]; S=swap(d)
    E=[S@np.kron(R,R) for R in Rs]
    print(f"== {name}: dim {d}, two-walker dim {d*d}")
    for a,Ea in zip("xyz",E):
        ev=np.round(np.linalg.eigvals(Ea),8)
        print(f" E_{a}^2=1: {np.allclose(Ea@Ea,np.eye(d*d))}; eigenvalue counts +1:{int(np.sum(abs(ev-1)<1e-6))} -1:{int(np.sum(abs(ev+1)<1e-6))}")
    print(" commute:",all(np.allclose(E[i]@E[j],E[j]@E[i]) for i in range(3) for j in range(3)),
          " ExEyEz==SWAP:",np.allclose(E[0]@E[1]@E[2],S))
    I=np.eye(d*d)
    for sx,sy,sz in itertools.product([1,-1],repeat=3):
        P=(I+sx*E[0])@(I+sy*E[1])@(I+sz*E[2])/8
        dim=int(round(np.trace(P).real))
        if dim:
            # swap parity on that subspace
            tr=np.trace(P@S).real
            print(f"  signs ({sx:+d},{sy:+d},{sz:+d}): dim {dim}, trace(SWAP) on it {tr:+.0f}  (sym if +dim, antisym if -dim)")
# spinor half turn: R_a = Fa(pi/2) = -La
analyse("walker (4 numbers), R=-L",[-Lx,-Ly,-Lz])
# pure spin-1/2 Pauli: R = -i sigma
sx=np.array([[0,1],[1,0]],complex);sy=np.array([[0,-1j],[1j,0]]);sz=np.diag([1,-1]).astype(complex)
analyse("pure spin-1/2 (2 numbers), R=-i sigma",[-1j*sx,-1j*sy,-1j*sz])
# spin-1: pi rotations in SO(3)
Rx=np.diag([1,-1,-1]).astype(complex);Ry=np.diag([-1,1,-1]).astype(complex);Rz=np.diag([-1,-1,1]).astype(complex)
analyse("spin-1 (3x3 pi rotations)",[Rx,Ry,Rz])
# 2pi: R(pi/2 hop)^4 on one walker = +1, R^2 = -1
print("R^2=-1 (2pi of one frame):",np.allclose((-Lx)@(-Lx),-np.eye(4)))
