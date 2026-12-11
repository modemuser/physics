import json,sys
sys.path.insert(0,"<local-path>")
from lib import *
x=sp.symbols('x')
inv={k:{int(a):b for a,b in v.items()} for k,v in json.load(open('sims/run1729/B_inv.json')).items()}
vp={int(k):v for k,v in json.load(open('sims/run1729/vp_E8_60.json')).items()}
disc=3**4*5**6
A=inv["Res(Phi_30,P_N')"]; Ac=inv["Res(Phi_30,cox_N')"]
print('N, Norm P_N\'(zeta30), Vp_{N-8}*disc, ratio')
for N in range(9,41):
    k=N-8
    print(N,A[N],Ac[N],vp[k]*disc, A[N]/(vp[k]*disc))
