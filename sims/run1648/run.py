"""run1648 driver: runs the parts in order and merges the json results into results.json (parts: A analytic+toy+entropy, C capacity of balls, R R_min(nu), F/G/H frozen share under marking). Parts were run separately; this driver re-runs A, C, R, H (fast) and merges; F and G (density matrices, ~4 min each) are only merged."""
import subprocess, json, sys
P='<local-path>'
PY='<local-path>'
if '--rerun' in sys.argv:
    for p in ['partA.py','partC.py','partR.py','partH.py']: subprocess.run([PY,P+p],check=True)
R={}
for k in 'ACRFGH':
    try: R['res'+k]=json.load(open(P+'res%s.json'%k))
    except Exception as e: R['res'+k]='missing: %s'%e
json.dump(R,open(P+'results.json','w'),indent=1,default=float)
print('merged',list(R))
