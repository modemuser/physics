import json, sys, numpy as np
from scipy.special import erfcinv, erfc
R = int(sys.argv[1]); d = json.load(open(f'<local-path>'))
ts = np.array(d['ts']); out = {}
print('final u', d['u_final_box'])
for r, rec in d['rec'].items():
    u = np.array(rec); uf = d['u_final_box'][r]
    frac = u / uf
    def tcross(f):
        i = np.argmax(frac >= f)
        if frac[i] < f: return None
        # linear interp
        t0, t1, f0, f1 = ts[i-1], ts[i], frac[i-1], frac[i]
        return float(t0 + (f - f0) / (f1 - f0) * (t1 - t0))
    th = tcross(0.5); t1e = tcross(1e-3); t10 = tcross(0.1); t90 = tcross(0.9)
    rr = float(r)
    out[r] = dict(t_half=th, t_10=t10, t_90=t90, t_first_1e3=t1e, D_eff_from_half=(rr**2 / (0.9097 * th) if th else None), t_half_over_r2=(th / rr**2 if th else None))
    print(r, out[r])
json.dump(out, open(f'<local-path>', 'w'))
