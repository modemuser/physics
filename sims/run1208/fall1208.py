# Run 1208: a body as two halves on a line, let fall from rest along the line towards one body.
# Clock N(l) of one body along the ruler's length l. Each tick the body goes tanh(phi) cells and
# its halves change either by factors (forward x N here/N ahead, back x N here/N behind) or by
# adding (scattering's rule: forward + (N behind - N)/2 ... written for the halves at rest value).
import numpy as np
M=4000.0                                    # mass in cells
r=np.linspace(M/2*1.0005,60*M,2_000_000)    # isotropic radius
u=M/(2*r); N=(1-u)/(1+u); L=(1+u)**2
l=np.concatenate([[0],np.cumsum(0.5*(L[1:]+L[:-1])*np.diff(r))])   # ruler's length from near the wall
Nof=lambda x: np.interp(x,l,N)
def fall(rule,x0,stop):
    N0=Nof(x0); x=x0; f=b=0.5; out=[]; t=0
    marks=[0.9,0.75,0.607,0.5,0.3,0.1]
    while marks and t<5_000_000:
        Nh,Na,Nb=Nof(x),Nof(x-1),Nof(x+1)             # ahead = towards the body = smaller l
        if rule=="factors": f*=Nh/Na; b*=Nh/Nb
        else:               f+=(Nh-Na)/(2*Nh)*(f+b)/1; b+=(Nh-Nb)/(2*Nh)*(f+b)/1   # adding, in units of the ticking
        v=(f-b)/(f+b); x-=min(v,5.0); t+=1
        while marks and Nof(x)<=marks[0]*N0:
            out.append((marks.pop(0),v,2*np.sqrt(abs(f*b)) if f*b>0 else float('nan'),(f*Nof(x)+b*Nof(x))/N0))
        if x<l[5]: break
    return out
x0=np.interp(20*M,r,l)
print("let fall from r = 20 M (M = %d cells). Local speed where the clock has dropped to the share shown."%M)
print(" clock/start   Einstein sqrt(1-(N/N0)^2)   factors      adding      sqrt(2 ln(N0/N))   own mass (factors)   energy N(f+b)/N0 (factors)")
A=fall("factors",x0,0); B=fall("adding",x0,0)
for (s,v,m,e),(s2,v2,_,_) in zip(A,B):
    print("   %.3f        %.6f              %.6f     %.6f      %.6f          %.6f           %.6f"%(s,np.sqrt(1-s*s),v,v2,np.sqrt(2*np.log(1/s)),m,e))
