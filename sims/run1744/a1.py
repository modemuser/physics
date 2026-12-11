from c44 import *
import json
def Wmat(m): return np.cos(m)*np.eye(16)-np.sin(m)*Kr
def Mper(q,m,k):
    wd=word(q); U=U0(np.array(k,float)); W=Wmat(m)@U; M=np.eye(16)
    for e in wd: M=(W if e else U)@M
    return M,len(wd)
def wrap(x): return (x+np.pi)%(2*np.pi)-np.pi
def dev(q,m,k,mref):
    """max distance of predicted w=+-arccos(cos(mref)cos phi_b) (r w mod 2pi) from the Floquet spectrum"""
    M,r=Mper(q,m,k); th=np.angle(np.linalg.eigvals(M))
    ph=np.abs(np.angle(np.linalg.eigvals(U0(np.array(k,float)))))
    out=0
    for p in ph:
        for s in (1,-1):
            w=s*np.arccos(np.cos(mref)*np.cos(p)); out=max(out,np.min(np.abs(wrap(r*w-th))))
    return out,r
if __name__=='__main__':
    dirn=np.array([1,0.7,0.4])
    res={}
    for m in (np.pi/2,0.3,1.0):
        print("m=%.4f"%m)
        for q in (Fr(1,2),Fr(1,3),Fr(2,3),Fr(1,4),Fr(2,9),Fr(4,9),Fr(1,9),Fr(1,5),Fr(8,9)):
            row=[]
            for t in (0.0,0.05,0.15,0.4):
                d,r=dev(q,m,t*dirn,float(q)*m); row.append(d/r)   # per-tick phase error
            print("  q=%-5s r=%d  per-tick |dw| at k=0,.05,.15,.4: "%(q,r)," ".join("%.1e"%x for x in row))
            res["%.4f_%s"%(m,q)]=row
    json.dump(res,open('a1_results.json','w'))
