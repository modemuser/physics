import json, pickle, sympy as sp, mpmath as mp
mp.mp.dps = 30
R = {eval(k): mp.mpf(v) for k, v in json.load(open("resB.json")).items()}
A = pickle.load(open("asym.pkl", "rb"))
n1,n2,n3 = sp.symbols('n1 n2 n3')
fs = {m: sp.lambdify((n1,n2,n3), sp.sympify(s, locals={'n1':n1,'n2':n2,'n3':n3}), 'mpmath') for m, s in A.items()}
# also the closed forms of the first two orders in K4 and K6 etc: print angular structure for axis/face/body
print("order terms (times r^(2m+1)) on axis (1,0,0), face (1,1,0), body (1,1,1), in cube units r:")
import itertools
for name, d in [("axis",(1,0,0)),("face",(1,1,0)),("body",(1,1,1)),("generic (3,2,1)",(3,2,1))]:
    nrm = mp.sqrt(sum(a*a for a in d)); u = [mp.mpf(a)/nrm for a in d]
    # n = 2 r u ; term_m = f_m(u) / (2r)^(2m+1)
    vals = [fs[m](*u) for m in sorted(fs)]
    print(name, [mp.nstr(v/2**(2*m+1)*(1 if True else 1), 12) for m, v in zip(sorted(fs), vals)], " (coefficient c_m in G = sum c_m / r^(2m+1))")
print()
print("site | r | exact pi r G | error of asympt. through 1/r^1,3,5,7,9 orders (G_asym - G_exact)")
for n in sorted(R, key=lambda n: sum(a*a for a in n)):
    if max(n) < 6: continue
    r = mp.sqrt(sum(a*a for a in n))/2
    acc = 0; errs = []
    for m in sorted(fs):
        acc += fs[m](*[mp.mpf(a) for a in n]); errs.append(mp.nstr(acc - R[n], 3))
    print(n, mp.nstr(r, 6), mp.nstr(R[n], 20), errs)
