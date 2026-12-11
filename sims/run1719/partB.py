import math
from fractions import Fraction as Fr
G={"mu/e":206.768,"tau/mu":16.817,"tau/e":3477.2}
prec=1e-4
V={"20/11":Fr(16625,80),"28/20":Fr(278208,16625),"28/11":Fr(278208,80)}
pair=[("mu/e","20/11"),("tau/mu","28/20"),("tau/e","28/11")]
print("exact ratios: 16625/80 = %s = %.6f; 278208/16625 = %s = %.6f; 278208/80 = %s = %.4f"%(V["20/11"],V["20/11"],V["28/20"],float(V["28/20"]),V["28/11"],float(V["28/11"])))
for g,v in pair:
    dev=float(V[v])/G[g]-1
    print("%s guide %.3f ratio %.4f rel dev %+.3e = %.1f x 1e-4 precision bound (%.2e of mu/e precision 1e-8 if mu/e)"%(g,G[g],float(V[v]),dev,abs(dev)/prec,abs(dev)/1e-8))
# Koide delta = 2/9
def koide(d):
    m=[(1+math.sqrt(2)*math.cos(d+2*math.pi*j/3))**2 for j in range(3)]
    return sorted(m)
for d in (2/9,0.2222205):
    m=koide(d); print("delta=%.7f masses (arb. scale) %s"%(d,m))
    print("  mid/low %.4f  high/mid %.4f  high/low %.4f"%(m[1]/m[0],m[2]/m[1],m[2]/m[0]))
    print("  vs guides: %+.3e %+.3e %+.3e"%(m[1]/m[0]/206.768-1,m[2]/m[1]/16.817-1,m[2]/m[0]/3477.2-1))
