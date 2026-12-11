exec(open('tD2.py').read().split("res={}")[0])
def sectors(T,P):
    # joint spectrum: eigenvalues of P + 0.1234*T (generic combo, commuting => joint eigenvectors)
    M=P+0.1234*T+0.0317*P@P
    ev,vv=np.linalg.eig(M); out=[]
    for j in range(8):
        v=vv[:,j]; rho=(v.conj()@P@v)/(v.conj()@v); tau=(v.conj()@T@v)/(v.conj()@v)
        w=np.angle(tau); m=(-3*np.angle(rho)-w)/(2*np.pi); out.append((round(float(w),5),int(np.rint(m))%3 if abs(m-np.rint(m))<1e-6 else float(m)))
    return sorted(out)
for hops,d in (((0,1,2),0),((0,1,2),1)):
    print('IIa',hops,'d',d)
    for kap in (1e-3,0.1,0.3,1.0):
        k=np.array([kap]*3); print('  kappa',kap,sectors(TII(k,hops,d),Pt(k,hops,d)))
