# Numeric check of Run 959 theorem 5 and the walk inertia m cot m.
import math
def walk(m,k):
    E=math.acos(math.cos(m)*math.cos(k)); vg=math.cos(m)*math.sin(k)/math.sin(E); vp=E/k
    return E,vp,vg
print("m      k       gap            (R-1)(1+tan^2m/sin^2k)  approx -(m^2/3)(1+m^2/k^2)")
for m,k in [(0.1,0.1),(0.05,0.1),(0.01,0.01),(0.1,0.01),(0.1,0.001),(0.0316,0.001)]:
    E,vp,vg=walk(m,k); gap=vp/vg-1/vg**2
    R=E/math.sin(E)*math.cos(m)*math.sin(k)/k
    print(f"{m:<6} {k:<7} {gap:+.6e}  {(R-1)*(1+math.tan(m)**2/math.sin(k)**2):+.6e}  {-(m*m/3)*(1+m*m/(k*k)):+.6e}")
print("m cot m:", [(m, m*math.cos(m)/math.sin(m)) for m in (0.1,0.3,0.5,1.0)])
