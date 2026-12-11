from tick import *
np.set_printoptions(precision=4,suppress=True,linewidth=160)
# sanity vs Lean: orthogonal, annihilator
k=[0.7,0.4,1.1]; V=Vs(k); print("orth",np.abs(V@V.T-np.eye(8)).max())
c=np.cos(np.array(k)/2); C=c.prod(); Pi=np.prod(np.cos(k)); W=V+V.T
Ann=(V@V-np.eye(8))@(W-2*C*np.eye(8))@(W@W-2*(1+Pi)*np.eye(8)); print("annihilator",np.abs(Ann).max())
# R, L commute, algebra
print("LR comm",max(np.abs(L[a]@R[b]-R[b]@L[a]).max() for a in range(3) for b in range(3)))
print("LxLy+Lz",np.abs(Lx@Ly-Lz).max(),np.abs(Lx@Ly+Lz).max(),"RxRy",np.abs(Rx@Ry-Rz).max(),np.abs(Rx@Ry+Rz).max())
# Klein conj: which signs flipped
for i,g in enumerate(K):
    for sg in [(a,b,c_) for a in (1,-1) for b in (1,-1) for c_ in (1,-1)]:
        kk=[k[0]*sg[0],k[1]*sg[1],k[2]*sg[2]]
        if np.abs(g@Vs(k)@g.T-Vs(kk)).max()<1e-12: print("Klein",i,"flips",sg)
# commutators of operators with Vs at generic k
for name,ops in [("Rev",[Rev]),("S8",[S8]),("Gl",Gl),("Gr",Gr),("Jl",Jl),("Jr",Jr)]:
    print(name,[round(np.abs(o@V-V@o).max(),3) for o in ops])
