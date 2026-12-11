import numpy as np, itertools
def simple_roots():
    a=np.zeros((8,8))
    a[0]=[.5,-.5,-.5,-.5,-.5,-.5,-.5,.5]
    a[1]=[1,1,0,0,0,0,0,0]
    a[2]=[-1,1,0,0,0,0,0,0]
    for i in range(3,8):
        a[i,i-1]=1; a[i,i-2]=-1
    return a   # rows alpha_1..alpha_8 (Bourbaki)
def roots():
    S=simple_roots(); R={tuple(np.round(r*2).astype(int)) for r in S}
    frontier=list(R)
    while frontier:
        new=[]
        for t in frontier:
            r=np.array(t)/2
            for s in S:
                v=r-(r@s)*s   # |s|^2=2
                tv=tuple(np.round(v*2).astype(int))
                if tv not in R: R.add(tv); new.append(tv)
        frontier=new
    R=np.array(sorted(R))/2
    return R
if __name__=="__main__":
    R=roots(); print(len(R), set(np.round((R*R).sum(1),9)))
