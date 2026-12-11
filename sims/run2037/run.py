"""Run 2037: Per-charge sub-modems paired with K8inv + c*25_J25 neutrino anchor across U_tr, U_c0, omega."""
import sys; sys.dont_write_bytecode = True
import os, json, time, warnings
import numpy as np

warnings.filterwarnings('ignore')
T0 = time.time()
HERE = os.path.dirname(os.path.abspath(__file__))
ROOT = os.path.dirname(os.path.dirname(HERE))
if ROOT not in sys.path: sys.path.insert(0, ROOT)
import sims.neu_lib as nl

M_POOL = {
    'E8': nl.H_BASE['I'], 'E12': nl.H_BASE['Q12'], 'E13': nl.H_BASE['13_J13'],
    'E18': nl.H_BASE['18_J18'], 'E18s': nl.H_BASE['Q18_skew'], 'E25': nl.H_BASE['25_J25'],
    'E38': nl.H_BASE['K8inv'], 'E38+1/4*25': nl.H_BASE['K8inv'] + 0.25*nl.H_BASE['25_J25'],
    'E38+1/3*25': nl.H_BASE['K8inv'] + (1/3)*nl.H_BASE['25_J25'],
    'E38+1/2*25': nl.H_BASE['K8inv'] + 0.5*nl.H_BASE['25_J25'],
}
NU_MODEMS = ('E38', 'E38+1/4*25', 'E38+1/3*25', 'E38+1/2*25')

# Screen (nu, P, lep) anchors with PMNS <= 2.15x
anchors = []
for m_nu in NU_MODEMS:
    for bg, mss in (('uniform', 's20_bracket'), ('h_mir_root', 'none')):
        neu = nl.build_neu_H(M_POOL[m_nu], bg, 'max_place', mss)
        if neu is None: continue
        G20i, v10s = neu
        for P in (('4', 'X'), ('2', '4'), ('3', '4'), ('1', '4')):
            Unu, r21 = nl.nu_sector(G20i, P)
            if max(r21/0.0301, 0.0301/max(1e-30, r21)) > 2.2: continue
            for m_l in ('E13', 'E18', 'E25', 'E38', 'E38+1/4*25'):
                for vs in ('Schur10_eig0', 'bg'):
                    blk = nl.build_sector_blocks(M_POOL['E38'], M_POOL['E38'], M_POOL[m_l], P, 'max_place', v10s[vs], 'N')
                    if blk is None: continue
                    _, Ue = np.linalg.eigh(blk['Ls0'].conj().T @ blk['Ls0'])
                    Up = Ue.conj().T @ Unu; s13 = float(abs(Up[0, 2])**2); c13 = max(1e-30, 1.0 - s13)
                    fp = max(nl.pl._fac(float(abs(Up[0, 1])**2)/c13, nl.pl.PDG_PMNS['s2_12']),
                             nl.pl._fac(float(abs(Up[1, 2])**2)/c13, nl.pl.PDG_PMNS['s2_23']),
                             nl.pl._fac(s13, nl.pl.PDG_PMNS['s2_13']), nl.pl._fac(r21, nl.pl.PDG_PMNS['r21_31']))
                    if fp <= 2.15:
                        anchors.append((fp, m_nu, bg, mss, P, m_l, vs, Unu, r21, v10s[vs]))
anchors.sort(key=lambda r: r[0])
seen, top_a = set(), []
for r in anchors:
    k = (r[1], r[4], r[5], r[2], r[3], r[6])
    if k not in seen: seen.add(k); top_a.append(r)
    if len(top_a) >= 12: break
print(f"Screened {len(anchors)} anchors <=2.15x (top {len(top_a)}) in {time.time()-T0:.2f}s", flush=True)

hits = {ut: [] for ut in ('U_tr', 'U_c0', 'omega')}
for fp, m_nu, bg, mss, P, m_l, vs, Unu, r21, v10 in top_a:
    for m_u in ('E18', 'E18s', 'E25', 'E38', 'E38+1/4*25'):
        for m_d in ('E13', 'E18', 'E25', 'E38', 'E38+1/4*25'):
            blk = nl.build_sector_blocks(M_POOL[m_u], M_POOL[m_d], M_POOL[m_l], P, 'max_place', v10, 'N')
            if blk is None: continue
            for ut in ('U_tr', 'U_c0', 'omega'):
                m, f, x = nl.fit_ex(blk, Unu, r21, ut, max_nfev=30)
                if m < 4.5:
                    hits[ut].append((m, (m_u, m_d, m_l, m_nu), ''.join(P), bg, mss, vs, x, blk, Unu, r21))

print(f"\n=== Per-Charge Modems + K8inv+c*25_J25 Neutrino Anchor ({time.time()-T0:.2f}s) ===")
out_json = {'elapsed_s': 0.0, 'hits': {}}
for ut in ('U_tr', 'U_c0', 'omega'):
    hits[ut].sort(key=lambda r: r[0])
    out_json['hits'][ut] = []
    for idx, r in enumerate(hits[ut][:3]):
        mi, mz, xr, fi, pi = nl.polish_int(r[7], r[8], r[9], r[6], ut)
        wi = int(np.argmax(fi))
        print(f"  {ut:5s} #{idx+1}: cont={r[0]:.4f}x intPDG={mi:.4f}x MZ={mz:.4f}x | map={r[1]} P={r[2]} {r[5]} worst={nl.NAMES16[wi]}({fi[wi]:.2f}x) ex={xr}")
        out_json['hits'][ut].append(dict(cont=round(r[0], 4), pdg=round(mi, 4), mz=round(mz, 4), map=r[1], P=r[2], vs=r[5], ex=xr))
        if idx == 0:
            print(f"    16-obs:", {n: f"{v:.4g}({f:.2f}x)" for n, v, f in zip(nl.NAMES16, pi, fi)})
out_json['elapsed_s'] = round(time.time() - T0, 2)
json.dump(out_json, open(os.path.join(HERE, 'results.json'), 'w'), indent=1)
print(f"Elapsed: {time.time()-T0:.2f}s")
