from common import *
import sympy as sp, json
res={}
# (a) random 2-plane in symmetric sector: n = conj(e1) e2 ; tick with that meeting commutes with R_n
rng=np.random.default_rng(9)
def qc(p): return np.array([p[0],-p[1],-p[2],-p[3]])
errs=[];n2=[];rk=[]
for t in range(20):
    A=rng.normal(size=(4,2)); Qm,_=np.linalg.qr(A); e1,e2=Qm[:,0],Qm[:,1]   # range of the COIN plane in sym sector (R^4 coords)
    n=Q(qc(e1),e2); re=abs(n[0]); n3=n[1:]
    # sym-sector vectors (v,v)/sqrt2
    c1=np.r_[e1,e1]/np.sqrt(2); c2=np.r_[e2,e2]/np.sqrt(2)
    S1=2*Pproj([c1,c2])-I8; P=0.5*(I8-Rv@S1)       # meeting 1-2P = Rev S'
    Vf=lambda k: Rv@blockD(np.asarray(k,float))@S1
    R=np.kron(np.eye(2),Rn(n3/np.linalg.norm(n3)))
    errs.append(max(abs(R@Vf(k)-Vf(k)@R).max() for k in KS)); n2.append(abs(np.linalg.norm(n)-1)+re); rk.append(round(np.trace(P)))
    # restriction of R to range P squares to the meeting
    u_,s_,vh=np.linalg.svd(P); B=u_[:,:rk[-1]]
    errs[-1]=max(errs[-1],abs(B.T@R@R@B+np.eye(rk[-1])).max(), abs(R@B-B@(B.T@R@B)).max())
res['random_2plane: max err of [R_n,V]=0, R_n^2=meeting on range P, invariance']=float(max(errs))
res['n=conj(e1)e2 is unit imaginary: max |dev|']=float(max(n2)); res['ranks']=sorted(set(rk))
# (b) sqrt-of-meeting operator J~ = R_n P + (1-P)
n=(1,0,0); Pc=Pproj([w0,np.kron(np.eye(2),Rn(n))@w0]); S1=2*Pc-I8; P=0.5*(I8-Rv@S1); M=I8-2*P
R=np.kron(np.eye(2),Rn(n)); Jt=R@P+(I8-P)
res['Jtilde^2 - (1-2P)']=float(abs(Jt@Jt-M).max())
res['(sqrt2 P)^2 + Jtilde^2 - 1']=float(abs(2*P+Jt@Jt-I8).max())
res['off range: Jtilde^2 = +1, i.e. leg 0 and hypotenuse 1: 1=0+1']=float(abs((I8-P)@Jt@Jt-(I8-P)).max())
res['R_n (global) squared + 1']=float(abs(R@R+I8).max())
res['R_n global vs Jtilde: differ off range by']=float(abs(R-Jt).max())
# (c) eighth turn on range P: ((1+R)/sqrt2)^2 = R on whole space; sqrt2*EZ = 1+J
Ez=(I8+R)/np.sqrt(2); res['(1+R)/sqrt2 squared minus R']=float(abs(Ez@Ez-R).max())
res['(1+R)(1+R)^T - 2']=float(abs((I8+R)@(I8+R).T-2*I8).max())
res['((1+R)/sqrt2)^8 - 1']=float(abs(np.linalg.matrix_power(Ez,8)-I8).max())
# 2x2 sympy
J=sp.Matrix([[0,-1],[1,0]]); E=sp.Matrix([[1,1],[1,-1]])/sp.sqrt(2); Z=sp.diag(1,-1)
EZ=sp.simplify(E*Z); 
res['sympy EZ']=str(EZ.tolist()); res['sympy (EZ)^2==J']=bool(sp.simplify(EZ*EZ-J)==sp.zeros(2))
res['sympy sqrt2*EZ==1+J']=bool(sp.simplify(sp.sqrt(2)*EZ-(sp.eye(2)+J))==sp.zeros(2))
res['sympy (1+J)(1+J)^T']=str(((sp.eye(2)+J)*(sp.eye(2)+J).T).tolist())
res['sympy (1+J)(1-J)']=str(((sp.eye(2)+J)*(sp.eye(2)-J)).tolist())
res['sympy 1 == (sqrt2 P)^2 + J^2 with P=1 on 2-plane']=bool(sp.simplify((sp.sqrt(2)*sp.eye(2))**2+J**2-sp.eye(2))==sp.zeros(2))
# rank-2 sanity: all real roots of -1 in M_2(R) family; orthogonal ones +-J
a,b,c=sp.symbols('a b c'); Jg=sp.Matrix([[a,b],[c,-a]])
res['2x2 real roots of -1: J^2']=str(sp.simplify(Jg*Jg).tolist())
res['orthogonal condition J^T J=1 and J^2=-1 => a=0,c=-b,b^2=1']=str(sp.solve([a**2+b*c+1, a**2+c**2-1, a*b-a*c, b**2+a**2-1],[a,b,c]))
json.dump(res,open('tA6_results.json','w'),indent=1)
for k,v in res.items(): print(k,v)
