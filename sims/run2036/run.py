"""Run 2036: Consistent non-monomial Lw lepton mixing U_e (Lw_3x3 & Lw_polar vs monomial Ls)."""
import sys; sys.dont_write_bytecode = True
import os, json, time, warnings
import numpy as np

warnings.filterwarnings('ignore')
T0 = time.time()
HERE = os.path.dirname(os.path.abspath(__file__))
ROOT = os.path.dirname(os.path.dirname(HERE))
if ROOT not in sys.path: sys.path.insert(0, ROOT)
import sims.neu_lib as nl

MODELS = [
    ('K8inv+1/4*25', nl.H_BASE['K8inv'] + 0.25*nl.H_BASE['25_J25']),
    ('K8inv', nl.H_BASE['K8inv']),
    ('K8inv-3/2*18', nl.H_BASE['K8inv'] - 1.5*nl.H_BASE['18_J18']),
    ('13_J13', nl.H_BASE['13_J13']),
    ('I+13J13', nl.H_BASE['I+13J13']),
]

hits = {ue: [] for ue in ('Ls', 'Lw_3x3', 'Lw_polar')}
for onm, Hm in MODELS:
    for bg, mss in (('uniform', 's20_bracket'), ('h_mir_root', 'none'), ('uniform', 'none')):
        neu = nl.build_neu_H(Hm, bg, 'max_place', mss)
        if neu is None: continue
        G20i, v10s = neu
        for P in (('4', 'X'), ('2', '4'), ('3', '4'), ('1', '4')):
            Unu, r21 = nl.nu_sector(G20i, P)
            if max(r21 / 0.0301, 0.0301 / max(1e-30, r21)) > 2.2: continue
            for vs in ('Schur10_eig0', 'bg'):
                for mod in ('N', 'sech2'):
                    blk = nl.build_sector_blocks(Hm, Hm, Hm, P, 'max_place', v10s[vs], mod)
                    if blk is None: continue
                    for ue_mode in ('Ls', 'Lw_3x3', 'Lw_polar'):
                        for ut in ('U_c0', 'omega'):
                            m, f, x = nl.fit_ex(blk, Unu, r21, ut, ue_mode=ue_mode, max_nfev=35)
                            if m < 3.0:
                                hits[ue_mode].append((m, ut, onm, ''.join(P), bg, mss, vs, mod, x, blk, Unu, r21))

print(f"=== Consistent Lw Non-Monomial U_e vs Monomial Ls ({time.time()-T0:.2f}s) ===")
out_json = {'elapsed_s': 0.0, 'by_ue_mode': {}}
for ue_mode in ('Ls', 'Lw_3x3', 'Lw_polar'):
    hits[ue_mode].sort(key=lambda r: r[0])
    out_json['by_ue_mode'][ue_mode] = []
    for idx, r in enumerate(hits[ue_mode][:3]):
        mi, mz, xr, fi, pi = nl.polish_int(r[9], r[10], r[11], r[8], r[1], ue_mode=ue_mode)
        wi = int(np.argmax(fi))
        print(f"  {ue_mode:8s} #{idx+1}: cont={r[0]:.4f}x intPDG={mi:.4f}x MZ={mz:.4f}x | {r[1]} {r[2]} P={r[3]} {r[4]}/{r[5]}/{r[6]} mod={r[7]} worst={nl.NAMES16[wi]}({fi[wi]:.2f}x) ex={xr}")
        out_json['by_ue_mode'][ue_mode].append(dict(cont=round(r[0], 4), pdg=round(mi, 4), mz=round(mz, 4), ut=r[1], op=r[2], P=r[3], bg=r[4], mss=r[5], vs=r[6], mod=r[7], ex=xr))
        if idx == 0:
            print(f"    16-obs:", {n: f"{v:.4g}({f:.2f}x)" for n, v, f in zip(nl.NAMES16, pi, fi)})
print(f"\nElapsed: {time.time()-T0:.2f}s")
out_json['elapsed_s'] = round(time.time() - T0, 2)
json.dump(out_json, open(os.path.join(HERE, 'results.json'), 'w'), indent=1)
