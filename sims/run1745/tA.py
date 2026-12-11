import sys, os, json, itertools
sys.path.insert(0,"<local-path>")
os.chdir("<local-path>")
from common import *
import sympy as sp
from sympy import Rational as R, Matrix, sqrt
Cm=Cm8
cop={c:[Matrix(r) for r in MATTER if ci(r)==c] for c in range(4)}
t={c+1:sum(cop[c],sp.zeros(8,1))/16 for c in range(4)}
ip=lambda x,y:(x.T*Cm*y)[0,0]
th=Matrix(list(e8.THETA))
def mirror(i):
    M=sp.eye(8)
    for b in range(8): M[i,b]-=Cm[i,b]
    return M
A=mirror(7)*mirror(6); P=A*A
F,G,T8=bip(cartan_N(8)); T8=Matrix(T8)
orb=[th]
for k in range(1,30): orb.append(T8*orb[-1])
rho={29:orb[29],0:orb[0],1:orb[1]}
out={}
def circ(Gm):  # Gm 3x3 in order (rho_29, rho_0, rho_1): P: rho1->rho0->rho29->rho1
    return Gm
order=[29,0,1]
Gr=Matrix(3,3,lambda i,j: ip(rho[order[i]],rho[order[j]]))
print("Gram rho",Gr.tolist())
def Q_of(lams):
    lams=[sp.nsimplify(l) for l in lams]
    sq=[sp.sqrt(abs(l)) for l in lams]
    return float(sum(lams)/sum(sq)**2)
def report(name,Gm):
    ev=list(Gm.eigenvals().keys()); evn=[complex(sp.N(e)).real for e in Gm.eigenvals(multiple=True)]
    a=Gm[0,0]; b=Gm[0,1]; Aamp=2*b/a if a!=0 else None
    # amplitude reading: sigma = eigenvalue, m=sigma^2 ; mass reading: m = eigenvalue
    Qamp=sum(l**2 for l in evn)/sum(abs(l) for l in evn)**2
    Qmass=sum(abs(l) for l in evn)/sum(abs(l)**0.5 for l in evn)**2
    print(f"{name:40s} a={a} b={b} 2b/a={Aamp}  eig={[round(x,4) for x in evn]}  Q(m=eig^2)={Qamp:.4f} Q(m=eig)={Qmass:.4f}")
    out[name]=dict(a=str(a),b=str(b),A=str(Aamp),eig=evn,Qamp=Qamp,Qmass=Qmass)
report("Gram of roots rho29,rho0,rho1",Gr)
report("sum |rho><rho|/2 (=Gram/2)",Gr/2)
report("sum of reflections s_rho (3-Gram)",3*sp.eye(3)-Gr)
# transposition sum: s_{rho_i-rho_j} permutes the rho's -> J
Jm=sp.ones(3,3); report("sum of 3 transpositions s_{rho_i-rho_j} (=J)",Jm)
# check reflections s_{rho_i - rho_j} permute the three roots (exact in E8)
def refl(v): return lambda x: x-2*ip(x,v)/ip(v,v)*v
for (i,j) in [(29,0),(0,1),(1,29)]:
    s=refl(rho[i]-rho[j]); print("s_(rho",i,"-rho",j,") norm",ip(rho[i]-rho[j],rho[i]-rho[j]),"maps",[ (k,[l for l in order if s(rho[k])==rho[l]]) for k in order])
# copies
T4={a:4*t[a] for a in t}
print("t Gram (4x t_a):",[[ip(T4[a],T4[b]) for b in range(1,5)] for a in range(1,5)])
print("t_a in span of rho? ", [Matrix.hstack(*[rho[k] for k in order],T4[a]).rank() for a in (1,2,3)])
Gt=Matrix(3,3,lambda i,j: ip(T4[[1,3,2][i]],T4[[1,3,2][j]]))  # copy1 on rho29, copy3 on rho0, copy2 on rho1
report("Gram of copy weights t1,t3,t2 (x4)",Gt)
# natural vectors and their cos^2
om6=Matrix(list(sum((Matrix(list(th)) for _ in range(1)),sp.zeros(8,1))))  # placeholder
N=th+P*th+P*P*th
vec={"theta":th,"P theta":P*th,"omega6=N(sum theta,Ptheta,P2theta)":N,"t1":t[1],"t2":t[2],"t3":t[3],"t4":t[4],"rho29":rho[29],"rho1":rho[1],"e7":Matrix([0]*6+[1,0]),"e8":Matrix([0]*7+[1]),"3c=3theta-N":3*th-N}
# e_i here are simple roots in root coordinates (ip uses Cm)
cos2={}
names=list(vec)
for x,y in itertools.combinations(names,2):
    nx,ny=ip(vec[x],vec[x]),ip(vec[y],vec[y])
    if nx==0 or ny==0: continue
    c2=sp.nsimplify(ip(vec[x],vec[y])**2/(nx*ny)); cos2[(x,y)]=c2
vals={}
for k,v in cos2.items(): vals.setdefault(str(v),[]).append(k)
print("distinct cos^2 among named vectors:",sorted(vals,key=lambda s:float(sp.nsimplify(s))))
for k,v in sorted(vals.items(),key=lambda kv:float(sp.nsimplify(kv[0]))): print("  cos2",k,"Q=(1+2p)/3 with p=cos2:",float((1+2*sp.nsimplify(k))/3),"|",v[:4])
print("norms",{k:ip(v,v) for k,v in vec.items()})
# projection fraction f of vectors onto A2 plane (e7,e8): P rotates it by 120
Bm=Matrix.hstack(vec["e7"],vec["e8"]); GG=Bm.T*Cm*Bm
for k,v in vec.items():
    if ip(v,v)==0: continue
    coef=GG.inv()*(Bm.T*Cm*v); proj=Bm*coef; f=sp.nsimplify(ip(proj,proj)/ip(v,v))
    print("fraction of",k,"in A2 plane f =",f,"; cos(v,Pv)=",sp.nsimplify(ip(v,P*v)/ip(v,v)),"=1-3f/2 :",1-R(3,2)*f)
# projection of theta to plane span(rho29,rho0,rho1)? and to A2 plane (1/3 claim)
json.dump(out,open("<local-path>","w"),indent=1,default=str)
