from c44 import *
k0=np.zeros(3)
print("Rv^2=1?",abs(Rv@Rv-np.eye(8)).max(),"Rv sym",abs(Rv-Rv.T).max(), "eig Rv",np.round(np.sort(np.linalg.eigvals(Rv).real),3))
print("D(0)=I?",abs(blockD(k0)-np.eye(8)).max())
V=Vstar(k0); print("V*(0) eig",np.round(np.sort(np.angle(np.linalg.eigvals(V))),4)," S8^2",abs(S8@S8-np.eye(8)).max(), "Rv S8 - V*",abs(Rv@S8-V).max())
print("Rv S8 sym?",abs(Rv@S8-(Rv@S8).T).max())
print("[Rv,S8]",abs(Rv@S8-S8@Rv).max())
print("eig S8",np.round(np.sort(np.linalg.eigvals(S8).real),3))
