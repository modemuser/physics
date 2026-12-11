import numpy as np, json
h=lambda p: 0.0 if p in (0,1) else -(p*np.log2(p)+(1-p)*np.log2(1-p))
ps=np.linspace(0.001,0.999,999); heat=[2*h(p)-h((1-p)**2) for p in ps]
i=int(np.argmax(heat)); out={'max_heat_bits':float(heat[i]),'at_p':float(ps[i]),'heat_at_2/3':2*h(2/3)-h(1/9),'min_heat_bits':float(min(heat))}
# run1652 numbers
r=json.load(open('../run1652/results.json'))
out['S_coeff_run1652']=r['S_coeff(S=coeff*T/W)']; out['T_over_W_for_S_equal_N_h_ln2']=float(np.log(2)/r['S_coeff(S=coeff*T/W)'])  # per walker count N_h: T/W = 0.1859 N_h
out['W_one_place_T_ln2']=r['W_if_S=T ln2 (swap)']
out['N_h_min_given_T_ge_6.359W']=float(r['S_coeff(S=coeff*T/W)']*6.359/np.log(2))
print(out); json.dump(out,open('results_l.json','w'),indent=1)
