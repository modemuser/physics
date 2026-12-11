import subprocess, json, os
d='<local-path>'
py='<local-path>'
env=dict(os.environ,OMP_NUM_THREADS='2')
for s in ['t1.py','t2.py','t2b.py','t3d.py','t3e.py','t4.py','t4b.py','t5.py','t5b.py','t5c.py']:
    r=subprocess.run([py,d+'/'+s],cwd=d,env=env,capture_output=True,text=True); print(s,'rc',r.returncode)
out={}
for f in ['res1','res2','res2b','res3d','res3e','res4','res4b','res5','res5b','res5c']:
    out[f]=json.load(open(d+'/'+f+'.json'))
out['summary']={
 'identities (tr, det, |v|, det Psi = psi.psi) max error':max(out['res1']['P1: |n_L-n_R|, |tr-2 sum|psi|^2|; det chi vs |det Psi|^2; ||v_L|-|v_R||; det Psi vs psi.psi']),
 'Jacobian rank of (n,v_L,v_R) in Psi: 6 of 8; null space = {i Psi, Psi i vhat.sigma}':out['res1']['null space of J: dimension; (i Psi) and (Psi i vhat.sigma) lie in it (residual)'],
 'V* theta-type bands: det Psi_f = det Psi_b = 0 (rank one), v_R shared; static bands: concurrence 1; scalar pair: C ~ |k_x k_y k_z|/(2 K^2)':'see res2, res2b, res4b',
 'body: <gamma5>^2 + (sin m/sin w)^2 = 1 and |<X1>| = tan m/tan w, 600 bands, max dev':[out['res3e']['dev1'],out['res3e']['dev2']],
}
json.dump(out,open(d+'/results.json','w'),indent=1,default=str)
print('written results.json')
