"""Run 2033: One sub-modem per SU(5)/hypercharge multiplet leg (Q, u^c, d^c, L, e^c) in cross-storey pairing."""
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

ops, d8 = nl.ops, nl.d8
C8_inv = np.linalg.inv(d8['C8'])
IJ = np.eye(8) + 1j * d8['J']
Q_M = {'E12': ops['Q12'], 'E13': ops['Q13'], 'E14': ops['Q14'], 'E18': ops['Q18'], 'E25': ops['Q25'], 'E38': ops['Q_K8inv']}
# Symmetric leg-projected cross-storey pairing: <P_{mL} a, (I + i J) P_{mR} b> = a^T Q_L^T C8^-1 (I + iJ) C8^-1 Q_R b
H_LEG = {}
for kL, QL in Q_M.items():
    for kR, QR in Q_M.items():
        M8 = QL.T @ C8_inv @ IJ @ C8_inv @ QR
        H_LEG[(kL, kR)] = d8['R_ARR'] @ M8 @ d8['R_ARR'].T

# Pre-screen neutrino + lepton pairs across P in {4X, 34} with m_ec, m_L in {E12, E13, E18, E25, E38}
STOREYS5 = ('E12', 'E13', 'E18', 'E25', 'E38')
NEU_K8 = nl.build_neu_H(nl.H_BASE['K8inv'], 'uniform', 'max_place', 's20_bracket')
NEU_BY_L = {m: nl.build_neu_H(nl.H_BASE['K8inv' if m=='E38' else ('13_J13' if m=='E13' else ('18_J18' if m=='E18' else ('25_J25' if m=='E25' else 'Q12')))], 'uniform', 'max_place', 's20_bracket') for m in STOREYS5}

# Test all 5! = 120 bijections of (E12, E13, E18, E25, E38) onto (Q, u^c, d^c, L, e^c)
# Quick PMNS pre-filter over the 5*4 = 20 pairs (m_ec, m_L)
good_le = []
for P in (('4', 'X'), ('3', '4')):
    for m_ec in STOREYS5:
        for m_L in STOREYS5:
            if m_ec == m_L: continue
            for nu_src, neu in (('K8inv', NEU_K8), (f'L:{m_L}', NEU_BY_L[m_L])):
                if neu is None: continue
                G20i, v10s = neu; Unu, r21 = nl.nu_sector(G20i, P)
                blk = nl.build_sector_blocks(H_LEG[('E38','E38')], H_LEG[('E38','E38')], H_LEG[(m_ec, m_L)], P, 'max_place', v10s['Schur10_eig0'], 'N')
                if blk is None: continue
                _, Ue = np.linalg.eigh(blk['Ls0'].conj().T @ blk['Ls0'])
                Up = Ue.conj().T @ Unu; s13 = float(abs(Up[0, 2])**2); c13 = max(1e-30, 1.0 - s13)
                fp = max(nl.pl._fac(float(abs(Up[0, 1])**2)/c13, nl.pl.PDG_PMNS['s2_12']),
                         nl.pl._fac(float(abs(Up[1, 2])**2)/c13, nl.pl.PDG_PMNS['s2_23']),
                         nl.pl._fac(s13, nl.pl.PDG_PMNS['s2_13']), nl.pl._fac(r21, nl.pl.PDG_PMNS['r21_31']))
                good_le.append((fp, P, m_ec, m_L, nu_src, Unu, r21, v10s['Schur10_eig0']))
good_le.sort(key=lambda r: r[0])
print(f"Screened {len(good_le)} (e^c, L) leg pairs in {time.time()-T0:.2f}s | best PMNS={good_le[0][0]:.3f}x ({good_le[0][1:5]})", flush=True)

# Take top 12 (e^c, L) anchors and test ALL 3! = 6 assignments of remaining 3 storeys to (Q, u^c, d^c)
hits = {ut: [] for ut in ('U_tr', 'U_c0', 'omega')}
for fp, P, m_ec, m_L, nu_src, Unu, r21, v10 in good_le[:12]:
    rem = [m for m in STOREYS5 if m not in (m_ec, m_L)]
    for m_Q, m_uc, m_dc in itertools.permutations(rem):
        blk = nl.build_sector_blocks(H_LEG[(m_Q, m_uc)], H_LEG[(m_Q, m_dc)], H_LEG[(m_ec, m_L)], P, 'max_place', v10, 'N')
        if blk is None: continue
        for ut in ('U_tr', 'U_c0', 'omega'):
            m, f, x = nl.fit_ex(blk, Unu, r21, ut, max_nfev=30)
            hits[ut].append((m, dict(Q=m_Q, uc=m_uc, dc=m_dc, L=m_L, ec=m_ec, nu=nu_src), ''.join(P), x, blk, Unu, r21))

print(f"\n=== 5-Multiplet Cross-Storey Leg Bijection Results ({time.time()-T0:.2f}s) ===")
out_json = {'elapsed_s': 0.0, 'best_pmns': round(good_le[0][0], 4), 'hits': {}}
for ut in ('U_tr', 'U_c0', 'omega'):
    hits[ut].sort(key=lambda r: r[0])
    out_json['hits'][ut] = []
    for idx, r in enumerate(hits[ut][:3]):
        mi, mz, xr, fi, pi = nl.polish_int(r[4], r[5], r[6], r[3], ut)
        wi = int(np.argmax(fi))
        print(f"  {ut:5s} #{idx+1}: cont={r[0]:.4f}x intPDG={mi:.4f}x MZ={mz:.4f}x | {r[1]} P={r[2]} worst={nl.NAMES16[wi]}({fi[wi]:.2f}x)")
        out_json['hits'][ut].append(dict(cont=round(r[0], 4), pdg=round(mi, 4), mz=round(mz, 4), map=r[1], P=r[2], ex=xr))
        if idx == 0:
            print(f"    16-obs:", {n: f"{v:.4g}({f:.2f}x)" for n, v, f in zip(nl.NAMES16, pi, fi)})
print(f"\nElapsed: {time.time()-T0:.2f}s")
out_json['elapsed_s'] = round(time.time() - T0, 2)
json.dump(out_json, open(os.path.join(HERE, 'results.json'), 'w'), indent=1)
