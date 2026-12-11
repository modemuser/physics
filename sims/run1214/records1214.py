# Run 1214: records of blocks B cells wide, made with chance p a tick, on this week's walk
# (two halves on a line; R one cell forward, L one cell back; turn by m N(x) a tick).
# State: the table rho[(x,a),(y,b)] (a, b = R or L). A record of the block: entries between
# different blocks are multiplied by (1 - p); entries inside a block are kept.
import numpy as np
def setup(n,m,g,x0):
    x=np.arange(n,dtype=float); N=np.clip(1-g*(x-x0),0.05,None); th=m*N
    return x,N,np.cos(th),np.sin(th)
def step(rho,c,s,n):
    # rho indexed [a,x,b,y]; turn on (a,x) then on (b,y) with the conjugate; then go
    R=rho[0]; L=rho[1]
    A0=c[:,None,None]*R-1j*s[:,None,None]*L; A1=-1j*s[:,None,None]*R+c[:,None,None]*L     # left index
    rho=np.stack([A0,A1])                                                                # [a,x,b,y]
    R=rho[:,:,0,:]; L=rho[:,:,1,:]
    B0=c[None,None,:]*R+1j*s[None,None,:]*L; B1=1j*s[None,None,:]*R+c[None,None,:]*L       # right index, conjugate
    rho=np.stack([B0,B1],axis=2)
    out=np.empty_like(rho)
    for a,da in ((0,1),(1,-1)):
        for b,db in ((0,1),(1,-1)):
            out[a,:,b,:]=np.roll(np.roll(rho[a,:,b,:],da,axis=0),db,axis=1)
    return out
def record(rho,blk,p):
    same=(blk[:,None]==blk[None,:]); f=np.where(same,1.0,1-p)
    return rho*f[None,:,None,:]
def packet(x,x0,sigma): 
    e=np.exp(-(x-x0)**2/(4*sigma**2)); return e/np.sqrt((e**2).sum())
# ---- M1: two places
n=640; x,N,c,s=setup(n,0.3,0.0,0)
print("M1  a body at rest in two places 128 cells apart (around 256 and 384); what ties them: sum |rho| between the two halves, over its start")
for B,p,label in [(n,0.05,"one record over all"),(256,0.05,"blocks of 256: edges at 256 and 512, places in one block? no (256|384 split at 256)"),(512,0.05,"blocks of 512: both in one block"),(64,0.05,"blocks of 64: different blocks"),(64,0.2,"blocks of 64, p = 0.2")]:
    psi=(packet(x,224,12)+packet(x,352,12))/np.sqrt(2); v=np.concatenate([psi,psi])/np.sqrt(2)   # R = L: at rest
    rho=np.einsum('i,j->ij',v,v.conj()).reshape(2,n,2,n).astype(complex); blk=(x//B).astype(int)
    lo=slice(160,288); hi=slice(288,416); tie=lambda r: np.abs(r[:,lo,:,hi]).sum()
    t0=tie(rho); out=[]
    for t in range(1,41):
        rho=record(step(rho,c,s,n),blk,p)
        if t in (10,20,40): out.append(tie(rho)/t0)
    print("    %-78s at ticks 10, 20, 40: %.4f %.4f %.4f   ((1-p)^t: %.4f %.4f %.4f)"%(label,*out,(1-p)**10,(1-p)**20,(1-p)**40))
# ---- M2: the fall under records (second pass: long grid, fixed times, the spread shown)
n=1100; m,g,x0=0.3,8e-4,550
x,N,c,s=setup(n,m,g,x0)
print("M2  let fall from rest (clock slope %.0e a cell), read at ticks 150 and 300: how far it has gone, its speed, its width (start 14), share of the amount within 5 cells of an end of the grid"%g)
for B,p in [(n,0.0),(1,0.003),(1,0.03),(8,0.03),(64,0.03),(256,0.03),(1100,0.03)]:
    psi=packet(x,x0,14); v=np.concatenate([psi,psi])/np.sqrt(2)
    rho=np.einsum('i,j->ij',v,v.conj()).reshape(2,n,2,n).astype(complex); blk=(x//B).astype(int); res=[]
    for t in range(1,301):
        rho=step(rho,c,s,n)
        if p>0: rho=record(rho,blk,p)
        if t in (150,300):
            dR=np.real(np.einsum('xx->x',rho[0,:,0,:])); dL=np.real(np.einsum('xx->x',rho[1,:,1,:])); d=dR+dL; tot=d.sum()
            xm=(d*x).sum()/tot; wid=np.sqrt((d*(x-xm)**2).sum()/tot); res.append((xm-x0,(dR.sum()-dL.sum())/tot,wid,(d[:5].sum()+d[-5:].sum())/tot))
    lab="no records" if p==0 else ("one record over all, p = %.2f"%p if B>=n else "blocks of %d, p = %.3f"%(B,p))
    print("    %-30s "%lab+" | ".join("gone %6.2f, speed %.4f, width %6.1f, at the ends %.0e"%r for r in res))
