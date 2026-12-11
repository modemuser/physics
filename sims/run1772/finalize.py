import json, pickle, sympy as sp, mpmath as mp
mp.mp.dps = 30
R = {eval(k): mp.mpf(v) for k, v in json.load(open("resB.json")).items()}
A = pickle.load(open("asym.pkl", "rb"))
n1,n2,n3 = sp.symbols('n1 n2 n3')
fs = {m: sp.lambdify((n1,n2,n3), sp.sympify(s, locals={'n1':n1,'n2':n2,'n3':n3}), 'mpmath') for m, s in A.items()}
print("TABLE: site (doubled coords) | r (cube sides) | G exact | pi r G - 1 | (pi r G -1) * r^2 | leading corr. -5K4/(16 r^2) | G_asym(0..m) - G rel. error for m=1,2,3,4")
for n in [(20,0,0),(14,14,0),(12,12,12),(18,10,6),(60,0,0),(42,42,0),(36,36,36),(50,30,12),(200,0,0),(142,142,0),(116,116,116),(170,100,60)]:
    r = mp.sqrt(sum(a*a for a in n))/2
    K4 = sum(mp.mpf(a)**4 for a in n)/(2*r)**4 - mp.mpf(3)/5
    g = R[n]; dev = mp.pi*r*g - 1
    acc = 0; rel = []
    for m in sorted(fs):
        acc += fs[m](*[mp.mpf(a) for a in n])
        if m >= 1: rel.append(mp.nstr(abs(acc-g)/g, 2))
    print(n, mp.nstr(r,7), mp.nstr(g, 22), mp.nstr(dev, 10), mp.nstr(dev*r**2, 10), mp.nstr(-5*K4/16, 10), rel)
# C
G0 = R[(0,0,0)]
print("G0", mp.nstr(G0, 25), " 1/(pi G0)=rho_eff", mp.nstr(1/(mp.pi*G0), 12))
Mmax_add = 2/(mp.pi*G0); Mring = 6/(mp.pi*(3*G0-1))
print("M_max additive 2/(pi G0) =", mp.nstr(Mmax_add, 12), " CRY-572 6/(pi(3G0-1)) =", mp.nstr(Mring, 12), " ratio", mp.nstr(Mring/Mmax_add, 12), " 3G0/(3G0-1) =", mp.nstr(3*G0/(3*G0-1), 12))
print("horizon radius M/2 additive:", mp.nstr(Mmax_add/2, 8), " nearest-neighbour distance", mp.nstr(mp.sqrt(3)/2, 8))
# closed forms
print("G(2,0,0) = 4/(pi^2 G0):", mp.nstr(R[(2,0,0)] - 4/(mp.pi**2*G0), 3), " G(4,0,0)=G0/9:", mp.nstr(R[(4,0,0)]-G0/9, 3), " G(6,0,0)=36/(25 pi^2 G0):", mp.nstr(R[(6,0,0)]-36/(25*mp.pi**2*G0), 3), " G(8,0,0)=25 G0/441:", mp.nstr(R[(8,0,0)]-25*G0/441,3), " G(10,0,0)=196/(225 pi^2 G0):", mp.nstr(R[(10,0,0)]-196/(225*mp.pi**2*G0),3), " G(12,0,0)=225 G0/5929:", mp.nstr(R[(12,0,0)]-225*G0/5929,3))
