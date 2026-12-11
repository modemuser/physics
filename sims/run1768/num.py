import sympy as sp, mpmath as mp
from calc import *
mp.mp.dps=30
U,G,g=build(M1,M2,d)
psi=1+U/2; N=(1-U/2)/(1+U/2)
Gs={(i,j):G(i,j) for i in range(3) for j in range(i,3)}
def Gf(i,j): return Gs[(min(i,j),max(i,j))]
args=(x,y,z,M1,M2,d)
f={k:sp.lambdify(args,v,'mpmath') for k,v in Gs.items()}
fU=sp.lambdify(args,U,'mpmath')
def Gn(i,j,*a): return f[(min(i,j),max(i,j))](*a)
def meas(name,Uv):
    p=1+Uv/2; n=(1-Uv/2)/(1+Uv/2)
    return {'flat':1,'psi4':p**4,'Npsi2':n*p**2,'Npsi4':n*p**4}[name]
names=['flat','psi4','Npsi2','Npsi4']
def plane(name,cz,m1,m2,dd):
    def h(r):
        a=(r,0,cz,m1,m2,dd)
        return r*meas(name,fU(*a))*Gn(2,2,*a)/4
    return mp.quad(h,[0,dd,10*dd,mp.inf])
def sphere(name,R,m1,m2,dd):
    # sphere radius R around body 1 at origin; outward flux of J_i = w*G_iz ; for non-Npsi2 measures use same vector w*G_iz (flat-divergence form)
    def h(th):
        n=(mp.sin(th),0,mp.cos(th))
        a=(R*n[0],0,R*n[2],m1,m2,dd)
        J=sum(Gn(i,2,*a)*n[i] for i in range(3))
        return 2*mp.pi*R**2*mp.sin(th)*meas(name,fU(*a))*J/(8*mp.pi)
    return mp.quad(h,[0,mp.pi/2,mp.pi])
if __name__=="__main__":
    for (m1,m2,dd) in [(1,1,10),(1,1,20),(1,1,50),(1,3,10)]:
        print('M1,M2,d=',m1,m2,dd,' Newton M1M2/d^2=',mp.mpf(m1*m2)/dd**2)
        for nm in names:
            vals=[plane(nm,cz,m1,m2,dd) for cz in [dd/5,dd/2,4*dd/5]]
            print(' ',nm,'planes c=.2d,.5d,.8d:',[mp.nstr(v,12) for v in vals],' ratio to Newton',mp.nstr(vals[1]/(mp.mpf(m1*m2)/dd**2),10))
        for nm in names:
            R=dd/3
            print('  sphere R=d/3',nm,mp.nstr(sphere(nm,R,m1,m2,dd),12), ' R=d/2:',mp.nstr(sphere(nm,dd/2,m1,m2,dd),12))
