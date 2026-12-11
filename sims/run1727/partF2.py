import math
from scipy.optimize import brentq
s2=math.sqrt(2)
def tri(d):
    v=sorted((1+s2*math.cos(d+2*math.pi*j/3))**2 for j in range(3)); return v[1]/v[0],v[2]/v[0]
mid=lambda d:tri(d)[0]; top=lambda d:tri(d)[1]
for nm,r,f in (("Vp mid 207.8125",207.8125,mid),("Vp top 3477.6",3477.6,top),("guide mid 206.768283",206.768283,mid),("guide top 3477.2",3477.2,top),("Koide-from-ends mid 206.7786",206.7786028,mid)):
    d=brentq(lambda x:f(x)-r,0.2,0.25); print(f"{nm}: delta={d:.9f}  rel to 2/9: {d/(2/9)-1:+.3e}")
print("Koide mid for tau/e = 3477.2 with Q=2/3: delta from top alone above; mid then:", mid(brentq(lambda x:top(x)-3477.2,0.2,0.25)))
print("sensitivity dln(top)/d delta:", (math.log(top(0.2223))-math.log(top(0.2222)))/1e-4, " dln(mid)/d delta:",(math.log(mid(0.2223))-math.log(mid(0.2222)))/1e-4)
for x in (16000,16300,16541.46,16542.288,16625,16800,17000):
    print(x, "mid ratio",x/80,"delta_mid",brentq(lambda d:mid(d)-x/80,0.2,0.25))
