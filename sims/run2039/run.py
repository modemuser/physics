"""Run 2039: E38_Bm_rule boost operator fused with P-seesaw + 40x40 PMNS anchor (zero-scale & scaled)."""
import sys; sys.dont_write_bytecode = True
import os, json, time, warnings
import numpy as np

warnings.filterwarnings('ignore')
T0 = time.time()
HERE = os.path.dirname(os.path.abspath(__file__))
ROOT = os.path.dirname(os.path.dirname(HERE))
if ROOT not in sys.path: sys.path.insert(0, ROOT)
import sims.neu_lib as nl

ops, d8 = nl.ops, nl.d8
kp, km, lam38 = ops['kp'], ops['km'], nl.LAM38
MIR_MIN = {p: nl.PMIR[p] for p in nl.PN}
mir_root_min = np.array([min(MIR_MIN[p] for p in d8['places'][r]) if d8['places'][r] else 0 for r in nl.R_LIST], int)
mir_root_max = np.array([max(MIR_MIN[p] for p in d8['places'][r]) if d8['places'][r] else 0 for r in nl.R_LIST], int)

# Exact vectorized 240x240 boost-turn operators: Bm(a,b) = lam^m km[a] kp[b] + lam^-m kp[a] km[b]
# Note for lep, left=b and right=a, so m_lep = -m_mat -> pass H_lep = H_Bm^T only for exponent sign while preserving km[a]kp[b] symmetry
def make_bm(mr, im_kind='none'):
    m_mat = mr[:, None] - mr[None, :]
    lp, lm = lam38 ** m_mat, lam38 ** (-m_mat)
    re = lp * np.outer(km, kp) + lm * np.outer(kp, km)
    if im_kind == 'Om_m':
        im = lp * np.outer(km, kp) - lm * np.outer(kp, km)
    elif im_kind == 'J':
        im = nl.d8['R_ARR'] @ (d8['C8'] @ d8['J']) @ nl.d8['R_ARR'].T
    elif im_kind == 'K8invJ':
        im = nl.d8['R_ARR'] @ (ops['Q_K8inv'] @ d8['J']) @ nl.d8['R_ARR'].T
    else:
        im = np.zeros_like(re)
    return re + 1j * im

BM_OPS = {
    'Bm_min+iOm': make_bm(mir_root_min, 'Om_m'),
    'Bm_min+iJ': make_bm(mir_root_min, 'J'),
    'Bm_min+iK8J': make_bm(mir_root_min, 'K8invJ'),
    'Bm_max+iOm': make_bm(mir_root_max, 'Om_m'),
    'Bm_max+iK8J': make_bm(mir_root_max, 'K8invJ'),
}

NU_ANCHORS = [
    ('K8inv', nl.H_BASE['K8inv']),
    ('K8+1/4*25', nl.H_BASE['K8inv'] + 0.25*nl.H_BASE['25_J25']),
]

unit_hits, opt_hits = [], []
for nu_nm, Hnu in NU_ANCHORS:
    G20i, v10s = nl.build_neu_H(Hnu, 'uniform', 'max_place', 's20_bracket')
    for P in (('4', 'X'), ('2', '3'), ('2', 'X'), ('3', '4')):
        Unu, r21 = nl.nu_sector(G20i, P)
        for bnm, Hb in BM_OPS.items():
            # Flip m sign on lep because L_r=b, R_r=a in tick_frame_label lep
            m_lep = mir_root_min if 'min' in bnm else mir_root_max
            Hb_lep = make_bm(-m_lep, 'none') + 1j * Hb.imag
            for vs in ('Schur10_eig0', 'bg'):
                for mod in ('N', 'sech2'):
                    blk = nl.build_sector_blocks(Hb, Hb, Hb_lep, P, 'max_place', v10s[vs], mod)
                    if blk is None: continue
                    for ut in ('U_c0', 'U_tr', 'omega'):
                        m0, _, _ = nl.eval_scales(blk, Unu, r21, [0]*7, ut)
                        if m0 < 1e8: unit_hits.append((m0, bnm, nu_nm, ''.join(P), vs, mod, ut))
                        m, f, x = nl.fit_ex(blk, Unu, r21, ut, x0=(0.,0.,0.,0.,0.,0.,0.), max_nfev=30)
                        opt_hits.append((m, bnm, nu_nm, ''.join(P), vs, mod, ut, x, blk, Unu, r21))

unit_hits.sort(key=lambda r: r[0]); opt_hits.sort(key=lambda r: r[0])
print(f"=== E38_Bm_rule + P-seesaw + 40x40 PMNS ({time.time()-T0:.2f}s) ===")
print("Top 4 ZERO-exponent (ex=[0]*7) hits:")
for r in unit_hits[:4]:
    print(f"  unit max16={r[0]:.3f}x | {r[1]} nu={r[2]} P={r[3]} {r[4]} mod={r[5]} {r[6]}")

print("\nTop 5 fitted hits across U_c0 / U_tr / omega:")
seen_ut, out_top = {}, []
for r in opt_hits:
    if r[6] not in seen_ut or len(seen_ut[r[6]]) < 2:
        seen_ut.setdefault(r[6], []).append(r)
for ut in ('U_c0', 'U_tr', 'omega'):
    for idx, r in enumerate(seen_ut.get(ut, [])):
        mi, mz, xr, fi, pi = nl.polish_int(r[8], r[9], r[10], r[7], ut)
        wi = int(np.argmax(fi))
        print(f"  {ut:5s} #{idx+1}: cont={r[0]:.4f}x intPDG={mi:.4f}x MZ={mz:.4f}x | {r[1]} nu={r[2]} P={r[3]} {r[4]} mod={r[5]} worst={nl.NAMES16[wi]}({fi[wi]:.2f}x) ex={xr}")
        out_top.append(dict(ut=ut, cont=round(r[0], 4), pdg=round(mi, 4), mz=round(mz, 4), bm=r[1], nu=r[2], P=r[3], ex=xr))
        if idx == 0 and ut == 'U_c0':
            print(f"    16-obs:", {n: f"{v:.4g}({f:.2f}x)" for n, v, f in zip(nl.NAMES16, pi, fi)})
print(f"Elapsed: {time.time()-T0:.2f}s")
json.dump({'elapsed_s': round(time.time()-T0, 2), 'unit_top': unit_hits[:4], 'opt_top': out_top}, open(os.path.join(HERE, 'results.json'), 'w'), indent=1)
