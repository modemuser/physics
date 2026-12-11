import json, sys, mpmath as mp
from multiprocessing import Pool
from green import G
sites = [(0,0,0),(1,1,1),(2,0,0),(2,2,0),(2,2,2),(3,1,1),(3,3,1),(3,3,3),(4,0,0),(4,2,0),(4,2,2),(4,4,0),(4,4,2),(4,4,4),(5,1,1),(5,3,1),(6,0,0),(6,2,0),
 (8,0,0),(10,0,0),(12,0,0),(20,0,0),(40,0,0),(60,0,0),(100,0,0),(200,0,0),
 (6,6,0),(10,10,0),(14,14,0),(20,20,0),(42,42,0),(142,142,0),
 (4,4,4),(8,8,8),(12,12,12),(24,24,24),(36,36,36),(116,116,116),
 (15,9,5),(31,17,9),(103,61,33),(170,100,60),(18,10,6),(50,30,12)]
sites = sorted(set(sites))
def job(n):
    v = G(n, 30, 9, 120)
    return n, mp.nstr(v, 30)
if __name__ == "__main__":
    with Pool(8) as p:
        res = p.map(job, sites, chunksize=1)
    json.dump({str(n): v for n, v in res}, open("resB.json", "w"), indent=0)
    print("done")
