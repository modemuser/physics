from c44 import *
def Mper(q,k,s,r=None):
    wd=word(q,r); D=blockD(np.asarray(k,float)); Ev=Rv@D@S8; Ne=s*Rv@D; M=np.eye(8)
    for e in wd: M=(Ev if e else Ne)@M
    return M,len(wd)
dirn=np.array([1,.7,.4])
print("rest phases r*w mod 2pi (sorted, in units of pi) vs prediction; s=+1: nonevent Rev, s=-1: nonevent -Rev")
for s in (1,-1):
  for q in (Fr(1,2),Fr(1,3),Fr(2,3),Fr(1,4),Fr(2,9),Fr(4,9),Fr(1,9),Fr(1,5),Fr(1,1)):
    M,r=Mper(q,np.zeros(3),s); th=np.sort(np.angle(np.linalg.eigvals(M)))/np.pi
    n=sum(word(q)); 
    # prediction: scalar w:(rho=+,sigma=+): phase (s)^{r}... compute
    pred=[]
    for rho,sig,mult in ((1,1,1),(1,-1,3),(-1,-1,4)):
        ph=(rho*s)**(r-n)*(rho*sig)**n if False else None
    # Nonevent tick factor s*rho, event tick factor rho*sigma
    pred=sorted(sum([[np.angle((s*rho)**(r-n)*(rho*sig)**n+0j)/np.pi]*mult for rho,sig,mult in ((1,1,1),(1,-1,3),(-1,-1,4))],[]))
    # compare as sets mod 2
    d=max(min(abs(((a-b+1)%2)-1) for b in pred) for a in th)
    print(" s=%+d q=%-4s r=%d  eigen(pi units)"%(s,q,r),np.round(th,3),"| match to prediction",d<1e-9)
