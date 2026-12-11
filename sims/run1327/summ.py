import json, collections
R=json.load(open('results.json'))
rows=R['rows']
def par(n): return 'e' if n%2==0 else 'o'
print("== functional share of sC from (sA,sB), mode std, gate0, W=1 by join and parities (nA,nB,m)")
for md in ('std','one'):
  for join in ('nor2','entry2','g3'):
    for W in (1,17):
      for g in (1,0):
        agg=collections.defaultdict(lambda:[0,0,0,0,0])
        for r in rows:
            if r['join']!=join or r['mode']!=md or r['W']!=W or r['gate']!=g: continue
            k=(par(r['nA']),par(r['nB']),par(r['m']))
            a=agg[k]; a[0]+=1; a[1]+=r['C']['functional']; a[2]+=bool(r['C']['functional'] and r['C']['cells']>1); a[3]+=bool(r['C']['fit'] in('linear','bilinear') and r['C']['cells']>1); a[4]+=r['C']['explained']
        print(md,join,'W',W,'gate0' if g else 'last')
        for k,a in sorted(agg.items()): print('  ',k,'n',a[0],'functional',a[1],'nontrivial-func',a[2],'lin/bilin',a[3],'mean explained %.2f'%(a[4]/a[0]))
