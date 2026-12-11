import json, mpmath as mp
mp.mp.dps = 30
R = {eval(k): mp.mpf(v) for k, v in json.load(open("resB.json")).items()}
D = -5/(16*mp.pi)
print("n(doubled)  r(cube)  pi r G   r^3(G-1/(pi r))/K4   D=-5/(16pi)=", mp.nstr(D,8))
for n in sorted(R, key=lambda n: sum(a*a for a in n)):
    r = mp.sqrt(sum(a*a for a in n))/2
    if r < 4: continue
    K4 = sum(mp.mpf(a)**4 for a in n)/ (2*r)**4 - mp.mpf(3)/5
    g = R[n]
    print(n, mp.nstr(r,6), mp.nstr(mp.pi*r*g, 14), mp.nstr(r**3*(g-1/(mp.pi*r))/K4, 10) if abs(K4)>1e-3 else "K4~0", "K4=", mp.nstr(K4,5))
