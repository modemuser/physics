import json,glob
out={}
for f in sorted(glob.glob('<local-path>')):
    n=f.split('results_')[1][:-5]
    if n=='t1_raw': continue
    out[n]=json.load(open(f))
out['verdicts']={
 'T1':{'published walk (A(k), W_pm)':'FILLED: 4 node classes (2 at omega=0, 2 at omega=pi), chirality +,+,-,- net 0 per hand; pairing of which share a chirality differs from the note (note: k0,k2 same; ours: k0,k3 same)',
       'V_L tick':'DIFFERENT: 8 node classes per energy: 1 with two Weyl cones (chi=-1 each, k in {0,2pi}^3 class), 7 spin-1 (flat band + linear cone, |chi|=2); net chirality 0 at each energy; V_R opposite; pair 0 pointwise; no quadratic touchings at 0 or pi'},
 'T2':'DIFFERENT: V_L is not a published walk; forward block A(k) is, exactly; cos w_s = (cos a+ + cos a-)/2 and cos 2 theta = prod cos k_a (even); V with backward block A(k) unreversed has exactly the published spectrum',
 'T3':'frequency FILLED (2 omega(0)=2m, 1e-3); amplitude within published bound FILLED; amplitude function z(0): ours 1/(2 sin m) sites vs note cos m/(2 sin m): NOT DECIDED (factor 1/cos m, unverified source)',
 'T4':'FILLED: plateau width 2m to 1e-3 m, R+T=1 to 1e-14, packet confirms to 1e-3',
 'T5':'calibration FILLED (1e-12); framework flip-flop on Z^4: 0.3214371316 (new number)'}
json.dump(out,open('<local-path>','w'),indent=1,default=float)
print(list(out.keys()))
