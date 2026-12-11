exec(open('run.py').read().split("print('arm alone'")[0].replace("print(","(lambda *a:0)("))
def fmt(vs): return '[' + ', '.join('![' + ', '.join(str(x) for x in v) + ']' for v in vs) + ']'
for k in range(1,7):
    L=lev[k]
    p2=sorted(set((r[1],) for r in L)); p3=sorted(set((r[2],r[0]) for r in L)); p5=sorted(set((r[4],r[5],r[6],r[7]) for r in L))
    print(k,len(L)); print(' L2',fmt(p2)); print(' L3',fmt(p3)); print(' L5',fmt(p5))
