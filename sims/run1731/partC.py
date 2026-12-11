from rules import *
import mpmath as mp
mp.mp.dps=30
g=mp.mpf('206.768283')*80
koide=mp.mpf(16542288)/1000  # 16542.288 (from run 1727)
# exact Koide middle from ends (Q=2/3): solve Q(80,x,278208)=2/3
x=sp.symbols('x',positive=True)
a,c=sp.Integer(80),sp.Integer(278208)
Q=(sp.sqrt(a)+sp.sqrt(x)+sp.sqrt(c))**2  # (sum sqrt m)^2 /sum m = 3/2 ... Koide: sum m /(sum sqrt m)^2=1/3
kx=sp.nsolve(((a+x+c)/(sp.sqrt(a)+sp.sqrt(x)+sp.sqrt(c))**2)-sp.Rational(2,3),x,16542,prec=25)
print('Koide middle (Q=2/3) from ends 80, 278208:',kx)
f=lambda e: Pk(20,Fr(str(e))) 
P5=lambda e:(mp.mpf(20)-e)
def P5f(e):
    k=mp.mpf(20)-e
    return (k-5)**3*(k-1)*(k+1)*(k+5)**3/1265625
for tag,t in (('guide 16541.46264',g),('Koide middle',mp.mpf(str(kx)))):
    e=mp.findroot(lambda e:P5f(e)-t,0.012)
    print(tag,'eps=',e,' 3/250=',mp.mpf(3)/250,' 1/eps=',1/e, ' eps/(2/9)=',e/(mp.mpf(2)/9), 'eps*15=',e*15)
for e in (mp.mpf(3)/250, 1/mp.mpf('83.4'), mp.mpf('0.012')):
    v=P5f(e); print('P_5(20-%s)=%s  ratio to 80: %s  rel to guide %s'%(e,v,v/80,v/g-1))
# 84: number of E8 roots in Z-span of first 7 links
X=ORB[:7]; B=sp.Matrix(X.tolist()).T
cnt=0
for r in ROOTS:
    sol=sp.Matrix(B.T*B).LUsolve(B.T*sp.Matrix(list(map(int,r)))) if True else None
    if (B*sol-sp.Matrix(list(map(int,r)))).is_zero_matrix and all(s.q==1 for s in sol): cnt+=1
print('roots of E8 in the Z-span of the first 7 links:',cnt)
# real-span roots (rank-7 subspace)
cnt2=0
for r in ROOTS:
    sol=sp.Matrix(B.T*B).LUsolve(B.T*sp.Matrix(list(map(int,r))))
    if (B*sol-sp.Matrix(list(map(int,r)))).is_zero_matrix: cnt2+=1
print('roots in the real span of the first 7 links:',cnt2)
# scanning variants (labelled): numerator-only subtraction
V=[vp(k) for k in Ks]
for name,fn in (('(V-84)/V11',lambda v,v0:(v-84)/v0),('V/V11-1',lambda v,v0:v/v0-1),('(V-V11)/V11',lambda v,v0:(v-v0)/v0),('(V-84)/(V11)  with V11 itself unchanged',lambda v,v0:(v-84)/v0)):
    m=float(fn(V[1],V[0])); e=float(fn(V[2],V[0]))
    print(name,'mid',m,'rel guide',m/206.768283-1,'end',e,'rel 17388/5',e/3477.6-1,'rel measured 3477.2',e/3477.2-1,'rel Koide(2/9) 3477.4728',e/3477.4728-1)
