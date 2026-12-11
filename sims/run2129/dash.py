"""merge progress_<arm>.json (+ cstar.json when present) into progress.json and dashboard.html"""
import json,os,time,glob
def write():
    P={};[P.update({json.load(open(f))['arm']:json.load(open(f))}) for f in sorted(glob.glob('progress_*.json'))]
    C=json.load(open('cstar.json')) if os.path.exists('cstar.json') else None
    out={'stages':P,'now':time.time(),'cstar':C}
    json.dump(out,open(f'progress.{os.getpid()}.tmp','w'),default=float);os.replace(f'progress.{os.getpid()}.tmp','progress.json')
    h=["<!doctype html><meta http-equiv=refresh content=20><title>run2129</title>",
       "<style>body{font:14px system-ui;margin:2em}td,th{padding:2px 10px;text-align:right}</style>",
       "<h2>run2129: the true geodesic in the time-dependent field (no explicit acceleration term)</h2><table>"]
    for k,s in P.items():
        el=(s.get('done',s.get('now',time.time()))-s['started'])/60
        h.append(f"<tr><td>{k}</td><td><progress value='{s['frac']}' max='1'></progress> {100*s['frac']:.0f}%</td><td>{el:.1f} min{' done' if 'done' in s else ''}</td></tr>")
    h.append("</table>")
    if C:
        h.append("<h3>c* (the source factor where the arm matches EIH)</h3><table><tr><th>arm</th><th>e</th><th>q</th><th>M/a=0.01</th><th>0.005</th><th>0.0025</th><th>&rarr;0 quad</th><th>&rarr;0 lin</th></tr>")
        for r in C: h.append(f"<tr><td>{r['arm']}</td><td>{r['e']}</td><td>{r['q']}</td>"+"".join(f"<td>{x:.3f}</td>" for x in r['c'])+f"<td><b>{r['quad']:.3f}</b></td><td>{r['lin']:.3f}</td></tr>")
        h.append("</table>")
    h.append("<p style=color:gray>Predicted: A c* &rarr; 2.00 &plusmn; 0.01 at every e, q; B1 fails at 1PN (c* depends on e, or no crossing); B2 same as A.</p>")
    open(f'dashboard.{os.getpid()}.tmp','w').write("\n".join(h));os.replace(f'dashboard.{os.getpid()}.tmp','dashboard.html')
if __name__=='__main__': write()
