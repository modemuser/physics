import math, itertools
G=[("m_mu/m_e",206.768),("m_tau/m_e",3477.2),("m_tau/m_mu",16.817)]
TOL=0.02
def ratios_check(named, label, exps=(1,0.5), tag=""):
    """named: dict name->positive float. all pair ratios (>=1), for each exponent; returns (ncompared, hits list)"""
    n=0; hits=[]
    for (a,va),(b,vb) in itertools.combinations(named.items(),2):
        if va<=0 or vb<=0: continue
        for e in exps:
            r=(max(va,vb)/min(va,vb))**e
            if abs(r-1)<1e-9: continue
            n+=1
            for gn,gv in G:
                if abs(r/gv-1)<=TOL: hits.append((label,a,b,e,r,gn))
    return n,hits
def koide(ms):
    s=sum(ms); q=sum(math.sqrt(m) for m in ms); return s/q**2
