"""run 1694 driver: runs a.py .. f.py in order and merges the json results. Exact integer arithmetic (sympy for ranks)."""
import subprocess, json, sys
D='<local-path>'
for s in ['a','b','c','d','e','f']:
    print('#####',s); r=subprocess.run(['<local-path>',D+s+'.py'],capture_output=True,text=True,cwd='<local-path>'); print(r.stdout, r.stderr[-500:])
res={}
for s in 'acde':
    try: res[s]=json.load(open(D+s+'_results.json'))
    except Exception as ex: res[s]=str(ex)
res['summary']={
 'lifts':'P~_k = t_beta P with N beta = k omega6; beta = theta (top root = omega8) gives k=1; beta = omega6 gives k=3; P~ = s_theta s_9 P; P~^3 = shift by omega6',
 'pitch_per_round':'k * (coefficient on node 6): +k on the 48 roots of copies 1,2,3, -3k on copy 4, -k mirrors, 0 on storey 5 and forces',
 'T9^10 vs P':'never equal in any of 256 orientations; both are order-3 A2 rotations with 6-dim fixed space',
 'T8^10 vs P':'not equal; T8^10 has no fixed vector'}
json.dump(res,open(D+'results.json','w'),indent=1,default=str)
