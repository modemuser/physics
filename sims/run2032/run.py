"""Run 2032: One sub-modem per electric charge sector (up, down, lepton, neutrino) across U_tr, U_c0, omega."""
import sys; sys.dont_write_bytecode = True
import os, json, time, itertools, warnings
import numpy as np
from scipy.optimize import least_squares

warnings.filterwarnings('ignore')
T0 = time.time()
HERE = os.path.dirname(os.path.abspath(__file__))
ROOT = os.path.dirname(os.path.dirname(HERE))
if ROOT not in sys.path: sys.path.insert(0, ROOT)
import sims.neu_lib as nl

MODEMS = {'E8': 'I', 'E12': 'Q12', 'E13': '13_J13', 'E18': '18_J18', 'E25': '25_J25', 'E38': 'K8inv'}
# Add Q18_skew as alt E18 test too
M_POOL = {k: nl.H_BASE[v] for k, v in MODEMS.items()}
M_POOL['E18s'] = nl.H_BASE['Q18_skew']

# 1. Prebuild neutrino anchors for each modem in M_POOL
NEU_RES = {}
for mk, Hm in M_POOL.items():
    for bg, mss in (('uniform', 's20_bracket'), ('h_mir_root', 'none'), ('uniform', 'none')):
        res = nl.build_neu_H(Hm, bg, 'max_place', mss)
        if res is not None: NEU_RES[(mk, bg, mss)] = res

# Filter (op_nu, bg, mss, P, op_l) pairs that give PMNS <= 2.3x
cands_l_nu = []
for (m_nu, bg, mss), (G20i, v10s) in NEU_RES.items():
    for P in (('4', 'X'), ('2', '4'), ('3', '4'), ('1', '4')):
        Unu, r21 = nl.nu_sector(G20i, P)
        if max(r21 / 0.0301, 0.0301 / max(1e-30, r21)) > 2.35: continue
        for m_l in M_POOL:
            for vs in ('Schur10_eig0', 'bg'):
                blk = nl.build_sector_blocks(nl.H_BASE['K8inv'], nl.H_BASE['K8inv'], M_POOL[m_l], P, 'max_place', v10s[vs], 'N')
                if blk is None: continue
                _, Ue = np.linalg.eigh(blk['Ls0'].conj().T @ blk['Ls0'])
                Up = Ue.conj().T @ Unu; s13 = float(abs(Up[0, 2])**2); c13 = max(1e-30, 1.0 - s13)
                fp = max(nl.pl._fac(float(abs(Up[0, 1])**2)/c13, nl.pl.PDG_PMNS['s2_12']),
                         nl.pl._fac(float(abs(Up[1, 2])**2)/c13, nl.pl.PDG_PMNS['s2_23']),
                         nl.pl._fac(s13, nl.pl.PDG_PMNS['s2_13']), nl.pl._fac(r21, nl.pl.PDG_PMNS['r21_31']))
                if fp <= 2.35:
                    cands_l_nu.append((fp, m_nu, bg, mss, P, m_l, vs, Unu, r21, v10s[vs]))
cands_l_nu.sort(key=lambda r: r[0])
print(f"Pre-filtered {len(cands_l_nu)} (nu, lep) PMNS<=2.35x anchors in {time.time()-T0:.2f}s", flush=True)

# 2. All 4! = 24 exact 1-to-1 bijections of {E13, E18, E25, E38} -> (up, dn, lep, nu)
bij_hits = {ut: [] for ut in ('U_tr', 'U_c0', 'omega')}
for m_u, m_d, m_l, m_nu in itertools.permutations(('E13', 'E18', 'E25', 'E38')):
    for bg, mss in (('uniform', 's20_bracket'), ('h_mir_root', 'none')):
        if (m_nu, bg, mss) not in NEU_RES: continue
        G20i, v10s = NEU_RES[(m_nu, bg, mss)]
        for P in (('4', 'X'), ('2', '4'), ('3', '4'), ('1', '4')):
            Unu, r21 = nl.nu_sector(G20i, P)
            for vs in ('Schur10_eig0', 'bg'):
                blk = nl.build_sector_blocks(M_POOL[m_u], M_POOL[m_d], M_POOL[m_l], P, 'max_place', v10s[vs], 'N')
                if blk is None: continue
                for ut in ('U_tr', 'U_c0', 'omega'):
                    m, f, x = nl.fit_ex(blk, Unu, r21, ut, max_nfev=35)
                    bij_hits[ut].append((m, (m_u, m_d, m_l, m_nu), ''.join(P), bg, mss, vs, x, blk, Unu, r21))

print(f"=== PART A: 24 Bijections {{E13,E18,E25,E38}} -> (u,d,l,nu) ({time.time()-T0:.2f}s) ===")
for ut in ('U_tr', 'U_c0', 'omega'):
    bij_hits[ut].sort(key=lambda r: r[0])
    r = bij_hits[ut][0]
    mi, mz, xr, fi, pi = nl.polish_int(r[7], r[8], r[9], r[6], ut)
    print(f"  {ut:5s} best={r[0]:.4f}x intPDG={mi:.4f}x MZ={mz:.4f}x | map(u,d,l,nu)={r[1]} P={r[2]} {r[3]}/{r[4]}/{r[5]} ex={xr}")

# 3. General search across top 15 (nu, lep) pairs x all 6 (u, d) modems
seen_ln, top_ln = set(), []
for r in cands_l_nu:
    k = (r[1], r[4], r[5], r[2], r[3])
    if k not in seen_ln: seen_ln.add(k); top_ln.append(r)
    if len(top_ln) >= 12: break

gen_hits = {ut: [] for ut in ('U_tr', 'U_c0', 'omega')}
for fp, m_nu, bg, mss, P, m_l, vs, Unu, r21, v10 in top_ln:
    for m_u in ('E8', 'E12', 'E13', 'E18', 'E18s', 'E25', 'E38'):
        for m_d in ('E8', 'E12', 'E13', 'E18', 'E18s', 'E25', 'E38'):
            if len({m_u, m_d, m_l, m_nu}) < 2: continue
            blk = nl.build_sector_blocks(M_POOL[m_u], M_POOL[m_d], M_POOL[m_l], P, 'max_place', v10, 'N')
            if blk is None: continue
            for ut in ('U_tr', 'U_c0', 'omega'):
                m, f, x = nl.fit_ex(blk, Unu, r21, ut, max_nfev=30)
                if m < 6.0:
                    gen_hits[ut].append((m, (m_u, m_d, m_l, m_nu), ''.join(P), bg, mss, vs, x, blk, Unu, r21))

print(f"\n=== PART B: General One-Modem-Per-Charge Pool Search ({time.time()-T0:.2f}s) ===")
out_json = {'elapsed_s': 0.0, 'bijections': {}, 'general': {}}
for ut in ('U_tr', 'U_c0', 'omega'):
    gen_hits[ut].sort(key=lambda r: r[0])
    out_json['general'][ut] = []
    for idx, r in enumerate(gen_hits[ut][:3]):
        mi, mz, xr, fi, pi = nl.polish_int(r[7], r[8], r[9], r[6], ut)
        wi = int(np.argmax(fi))
        print(f"  {ut:5s} #{idx+1}: cont={r[0]:.4f}x intPDG={mi:.4f}x MZ={mz:.4f}x | map={r[1]} P={r[2]} {r[3]}/{r[4]}/{r[5]} worst={nl.NAMES16[wi]}({fi[wi]:.2f}x) ex={xr}")
        out_json['general'][ut].append(dict(cont=round(r[0], 4), pdg=round(mi, 4), mz=round(mz, 4), map=r[1], P=r[2], bg=r[3], mss=r[4], vs=r[5], ex=xr))
        if idx == 0:
            print(f"    16-obs:", {n: f"{v:.4g}({f:.2f}x)" for n, v, f in zip(nl.NAMES16, pi, fi)})
print(f"\nElapsed: {time.time()-T0:.2f}s")
out_json['elapsed_s'] = round(time.time() - T0, 2)
json.dump(out_json, open(os.path.join(HERE, 'results.json'), 'w'), indent=1)
