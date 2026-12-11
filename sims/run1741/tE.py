from common import *
Sg=np.kron(np.eye(2),S8); SK=Sg@Kr; SX=Sg@Xs
I=np.eye(16)
for m in (0.4,1.1):
    c,s=np.cos(m),np.sin(m)
    r1=[];r2=[]
    for k in KS[:5]:
        W=lambda kk:(c*I-1j*s*Xs)@U0(kk)
        Wk=W(k); Wm=W(-k)
        # antilinear A'=SK conj ; A''=SX conj : A W A^-1 = Sigma conj(W) Sigma^-1
        r1.append(abs(SK@Wk.conj()@np.linalg.inv(SK)-Wm).max())
        r2.append(abs(SX@Wk.conj()@np.linalg.inv(SX)-Wm).max())
    # massless:
    r3=max(abs(SX@U0(k).conj()@np.linalg.inv(SX)-U0(-k)).max() for k in KS[:5])
    print(f"m={m}: Kramers-type A'=SK*conj maps W(k)->W(-k): {max(r1):.1e}   Majorana-type A=SX*conj: {max(r2):.2f}   (massless, A: {r3:.1e});  A'^2=-1, A^2=+1")
