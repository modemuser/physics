import numpy as np, json
from e8lib import *
S=simple_roots(); R=roots()
a1,a2,a3,a4,a5,a6,a7,a8=S
# y in span(a1,a2,a3,a4) with y.a1=y.a2=y.a3=0, y.a4=5/6
Bm=np.array([a1,a2,a3,a4]); rhs=np.array([0,0,0,5/6.])
coef=np.linalg.solve(Bm@Bm.T,rhs); y=coef@Bm
print('|y|^2',y@y,'y.alpha',[round(float(y@s),6) for s in S])
t=a2/2
out={'y_norm2':float(y@y),'t3_norm2':float(t@t)}
T3=R@t; Y=R@y
trT3=float((T3**2).sum()); trY=float((Y**2).sum())  # zero weights add 0
out['Tr_T3sq_248']=trT3; out['Tr_Ysq_248']=trY; out['ratio_Y/T3']=trY/trT3
out['sin2_theta_W_at_top']=trT3/(trT3+trY)
Q=T3+Y
col=[(R@a1),(R@a3)]
single=(abs(col[0])<1e-9)&(abs(col[1])<1e-9)
out['n_roots_color_singlet']=int(single.sum())
twenty=single&(abs(abs(T3)-0.5)<1e-9)&(abs(Q)<1e-9)
out['n_roots_colour0_Q0_T3half']=int(twenty.sum())
# charges of the 5 of A4: differences of weights: check Y on the colour-triplet vs doublet via roots
vals=sorted(set(np.round(Y,6)))
out['Y_values_on_roots']=[float(v) for v in vals]
out['Q_values_on_roots']=sorted(set(float(v) for v in np.round(Q,6)))
# a test with the wrong normalisation: y' with y'.a4=1 gives different ratio (just to show the ratio depends on the A4 embedding fixing 5/6)
print(out)
json.dump(out,open('results_h.json','w'),indent=1)
# scale scan: y_s = s*(6/5)*y  (so y_s.a4 = s). Which s make Q integral on all colour-singlet roots?
from fractions import Fraction
good=[]
for p in range(1,73):
    s=p/24
    ys=y*(s/(5/6)); Qs=T3+R@ys
    if np.all(abs(Qs[single]-np.rint(Qs[single]))<1e-9): good.append(p/24)
    # also colourful roots in thirds:
print('s values (<=3) with integral Q on all 72 colour-singlet roots:',good)
out['scale_scan_integral_Q_colour_singlets']=good
out['sin2_for_those_s']=[]
for s in good:
    ys=y*(s/(5/6)); Ys=R@ys
    out['sin2_for_those_s'].append((s,float((T3**2).sum()/((T3**2).sum()+(Ys**2).sum()))))
print(out['sin2_for_those_s'])
json.dump(out,open('results_h.json','w'),indent=1)
