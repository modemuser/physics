"""Run 1781 part A/B: side amounts as functions of z, hub order, all rules, sources. numpy double (exact checks in exact.py)."""
import json, sys
from stack import *
out=[]
def say(*a):
    s=" ".join(str(x) for x in a); print(s); sys.stdout.flush(); out.append(s)
hs = hub_signs(); order, Wi, m, f = tick_data(hs)
ZS = [('z=1',1.0+0j)] + [(f'N={Nn}', np.exp(2j*np.pi/Nn)) for Nn in (2,3,4,5,6,10,12,15,30,60,120)] + [('kappa=2/3', np.exp(2j/3))]
res = {}
def fmt(a): return "[" + ", ".join(f"{x.real:+.4f}{x.imag:+.4f}i" for x in a) + "]"
for rule in ('iia','iib','i','iii'):
    for key in ('S3','S4','Su','Sd'):
        for mf in (True, False):
            for zl, z in ZS:
                at1 = abs(z-1) < 1e-12
                if at1 and not mf: continue
                L = operator(rule, Wi, m, f, z)
                try:
                    c = solve(L, src_vec(key, mf), at_one=at1)
                except np.linalg.LinAlgError:
                    say(rule,key,mf,zl,"singular"); continue
                resid = np.abs(c - L@c - src_vec(key,mf) + (c.mean() if at1 else 0)).max()
                up,dn,upo,dno = sides(c)
                Pbreak = max(rel_spread(up), rel_spread(dn))
                d_ud = float(np.abs(up.mean()-dn.mean())/max(abs(up.mean()),abs(dn.mean())))
                d_ro = float(np.max(np.abs(up-upo))/np.max(np.abs(up)))
                rec = dict(up=[[x.real,x.imag] for x in up], dn=[[x.real,x.imag] for x in dn],
                           upo=[[x.real,x.imag] for x in upo], dno=[[x.real,x.imag] for x in dno],
                           spread_up=rel_spread(up), spread_dn=rel_spread(dn),
                           spread_up_abs=rel_spread(np.abs(up)), spread_dn_abs=rel_spread(np.abs(dn)),
                           spread_up_re=rel_spread(up.real), spread_dn_re=rel_spread(dn.real),
                           d_ud=d_ud, d_ro=d_ro, resid=float(resid))
                res[f"{rule}|{key}|{'mf' if mf else 'raw'}|{zl}"] = rec
                if key in ('S3','Su') or zl in ('kappa=2/3','N=2'):
                    say(f"{rule:3s} {key:3s} {'mf ' if mf else 'raw'} {zl:10s} up {fmt(up)} dn {fmt(dn)} | spread up {rel_spread(up):.3f} dn {rel_spread(dn):.3f}"
                        f" (|.| {rel_spread(np.abs(up)):.3f},{rel_spread(np.abs(dn)):.3f}; Re {rel_spread(up.real):.3f},{rel_spread(dn.real):.3f}) up-vs-dn {d_ud:.3f} root-vs-opp {d_ro:.3f} resid {resid:.1e}")
json.dump(res, open('amounts.json','w'), indent=0)
open('amounts_output.txt','w').write("\n".join(out)+"\n")
