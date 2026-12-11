import json
VP={int(k):int(v) for k,v in json.load(open('<local-path>')).items()}
print('k  Vp_k  Vp/(k-1)  integer?')
tab={}
for off in (-1,1,-3,-5,-7,-9,5,3):
    cl={}
    for k in range(8,661):
        d=k+off
        if d==0: continue
        ok=VP[k]%abs(d)==0
        cl.setdefault(k%15,[]).append(ok)
    tab[off]={r:(sum(v),len(v)) for r,v in sorted(cl.items())}
for off in tab:
    full=[r for r,(s,n) in tab[off].items() if s==n]
    print('divisor k%+d: classes r (k mod 15) where Vp_k divisible for ALL k=8..660:'%off,full, ' overall fraction',sum(s for s,n in tab[off].values())/sum(n for s,n in tab[off].values()))
print('k, k mod 15, Vp_k/(k-1) for k=8..60:')
for k in range(8,61):
    q=VP[k]/(k-1); print(k,k%15,VP[k], VP[k]%(k-1)==0, round(q,3))
