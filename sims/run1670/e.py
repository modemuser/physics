import numpy as np, sympy as sp, json
P='<local-path>'
irr=[(5,5,-9),(3,9,-5),(30,-3,-1),(25,1,3),(1,13,15)]
def W8(g,b,phi,dg=13,dc=15):
    d=dg+dc; c=np.sqrt(dg/d); s=np.sqrt(dc/d)
    # index: side(0:+,1:-)*4 + [Ag,Ac,Bg,Bc]
    n=8; C=np.zeros((n,n),complex); Ph=np.zeros(n,complex); F=np.zeros((n,n))
    for si,sd in enumerate((1,-1)):
        o=4*si; oo=4*(1-si)
        Ph[o+0]=Ph[o+1]=Ph[o+2]=np.exp(1j*phi*sd); Ph[o+3]=np.exp(-1j*phi*sd)
        # coin on A
        C[o+0,o+0]=2*c*c-1; C[o+0,o+1]=2*c*s; C[o+1,o+0]=2*c*s; C[o+1,o+1]=2*s*s-1
        # coin on B^g (column o+2): -B^g + 2g/(sqrt(dg)sqrt(d)) (c Ag + s Ac)
        C[o+2,o+2]=-1; k=2*g/(np.sqrt(dg)*np.sqrt(d)); C[o+0,o+2]=k*c; C[o+1,o+2]=k*s
        # coin on B^c: -B^c + 2 b/(sqrt(dc) sqrt(d)) (c Ag + s Ac)[other side]
        C[o+3,o+3]=-1; k=2*b/(np.sqrt(dc)*np.sqrt(d)); C[oo+0,o+3]=k*c; C[oo+1,o+3]=k*s
        # flip
        F[o+2,o+0]=F[o+0,o+2]=1; F[o+3,o+1]=F[o+1,o+3]=1
    return F@C@np.diag(Ph)
for phi in (0.2,0.6,1.2):
    print('phi',phi)
    for n,g,b in irr:
        M=W8(g,b,phi); ev=np.linalg.eigvals(M); print('  irrep',n,g,b,'unitary dev',np.abs(M.conj().T@M-np.eye(8)).max().round(12),'cos',sorted(set(np.round(np.cos(np.angle(ev)),5).tolist())))
