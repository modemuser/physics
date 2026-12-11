# Run 1776 b: walks on one root line (B, C). Floating point; tolerances printed.
import sys, io, contextlib, json, itertools
import numpy as np
sys.path.insert(0, '<local-path>')
with contextlib.redirect_stdout(io.StringIO()):
    import lib2 as L2
from lib import nullspace, ph, Astar, Arev, Rev, S8, blk, D, phases, cmpset
from t1 import AR
OUT = {}
rng = np.random.default_rng(1776)
T1, T2 = L2.T1, L2.T2
# hand-h walker on the edge of label e, in a constant E8 field: the forward links carry n_j + e (phase e^{+ix}),
# the backward links -(n_j + e) (phase e^{-ix}); ph(nu) = diag(e^{-i nu} fwd, e^{+i nu} back) so nu = -x.  (G1)
def VLx(k, x):
    k = np.asarray(k, float); return Rev @ blk(Astar(k), Arev(k)) @ ph(-x) @ S8
def VRx(k, x):
    k = np.asarray(k, float); A = AR(k); Bb = AR(-k).conj().T; return Rev @ blk(A, Bb) @ ph(-x) @ S8
V = {'L': VLx, 'R': VRx}
# sanity: x = 0 gives run 1657's V_L, V_R
k0 = rng.uniform(-2, 2, 3)
OUT['check_x0'] = float(max(np.abs(VLx(k0,0)-L2.VL(k0)).max(), np.abs(VRx(k0,0)-L2.VR(k0)).max()))
# ---------------- B0: G1 against G2 with the geometric reversal, scalar walk on the 8 BCC links (Rev D S8)
# 16 slots = 8 links x {+f, -f}. G1: slot (link, eps) is the root eps-edge: fwd n+eps e, back -(n+eps e): phase eps*x fwd, -eps*x back.
#                                     geometric reversal l -> -l keeps the edge: Rev8 (x) 1.
# G2: slot (link, f') carries E8 part f' on both directions: phase f'x on fwd and back; geometric reversal l -> -l flips f': Rev8 (x) X.
X2 = np.array([[0,1],[1,0]]); I2 = np.eye(2)
def Dline(k, x, grouping):
    d = []
    for eps in (1, -1):
        for i in range(8):
            fwd = i < 4
            base = np.exp(1j*sum(k[a]*L2.order[i][a] for a in range(3))/2) if hasattr(L2,'order') else None
    return None
from lib import order as ORD8
def Uline(k, x, grouping):
    k = np.asarray(k, float)
    ph8 = np.array([np.exp(1j*np.dot(k, t)/2) for t in ORD8])        # space part of each of the 8 links
    if grouping == 'G1':
        lab = np.concatenate([np.r_[np.full(4, x), np.full(4, -x)], np.r_[np.full(4, -x), np.full(4, x)]])
        Rv = np.kron(I2, Rev)
    else:
        lab = np.concatenate([np.full(8, x), np.full(8, -x)])
        Rv = np.kron(X2, Rev)
    Dd = np.diag(np.concatenate([ph8, ph8]) * np.exp(1j*lab))
    return Rv @ Dd @ np.kron(I2, S8)
Q = np.kron(np.diag([1., -1.]), np.eye(8))     # charge q(e) on the e-slots, -q(e) on the -e-slots (unit q)
B0 = {}
for g in ('G1', 'G2'):
    ks = [rng.uniform(-2.5, 2.5, 3) for _ in range(3)]; xs = rng.uniform(0.2, 1.2, 3)
    comm = max(np.abs(Q@Uline(k,x,g) - Uline(k,x,g)@Q).max() for k,x in zip(ks,xs))
    anti = max(np.abs(Q@Uline(k,x,g) + Uline(k,x,g)@Q).max() for k,x in zip(ks,xs))
    xdep = max(cmpset(phases(Uline(k,x,g)), phases(Uline(k,0.0,g))) for k,x in zip(ks,xs))
    # two ticks: does the E8 phase survive?
    xdep2 = max(cmpset(phases(Uline(k,x,g)@Uline(k,x,g)), phases(Uline(k,0.0,g)@Uline(k,0.0,g))) for k,x in zip(ks,xs))
    # number of invariant blocks: commutant dimension of U over 3 random (k,x)
    B0[g] = {'|[Q,U]|': float(comm), '|{Q,U}|': float(anti), 'spectrum moves with x (one tick)': float(xdep),
             'spectrum moves with x (two ticks)': float(xdep2)}
# G1: the e-block at x equals the -e block at -x
k1 = rng.uniform(-2,2,3); x1 = 0.7
U = Uline(k1, x1, 'G1'); B0['G1_block_minus_e_at_x_vs_block_e_at_minus_x'] = float(np.abs(U[8:,8:] - Uline(k1,-x1,'G1')[:8,:8]).max())
B0['G1_offdiagonal_label_blocks'] = float(max(np.abs(U[:8,8:]).max(), np.abs(U[8:,:8]).max()))
OUT['B0_G1_vs_G2'] = B0
# ---------------- B1: intertwiners between the walkers on e and -e (spin ticks), k-independent, over 6 random (k) at fixed x pairs
def walker_list(h, ks, x, ksign=1):
    return [V[h](ksign*k, x) for k in ks]
ks = [rng.uniform(-2.5, 2.5, 3) for _ in range(6)]
x = 0.63
tab = []
for h1 in 'LR':
    for h2 in 'LR':
        for antilinear in (False, True):
            for ksign in (1, -1):
                for xs in (1, -1):
                    A = walker_list(h1, ks, x, ksign)          # source: hand h1 at (ksign k, x)
                    Bt = walker_list(h2, ks, xs*x, 1)          # target: hand h2 at (k, xs x)
                    N, s = nullspace(A, Bt, conj=antilinear)
                    dim = len(N); uni = None
                    if dim:
                        c = rng.normal(size=dim) + 1j*rng.normal(size=dim)
                        Xm = sum(ci*nn for ci, nn in zip(c, N)); u, sv, vh = np.linalg.svd(Xm)
                        P = u@vh
                        err = max(np.abs(P@(a.conj() if antilinear else a) - b@P).max() for a, b in zip(A, Bt))
                        uni = float(err)
                    tab.append({'from': f'{h1}(k{"+" if ksign>0 else "-"}, x)', 'to': f'{h2}(k, {"+" if xs>0 else "-"}x)',
                                'antilinear': antilinear, 'dim': dim, 'unitary_intertwiner_err': uni})
OUT['B1_intertwiners'] = tab
# which matrix is the local antilinear L -> R map? compare with T2
N, s = nullspace([VLx(-k, x) for k in ks], [VRx(k, -x) for k in ks], conj=True)
if N:
    M = N[0]; M = M/np.linalg.norm(M)*np.sqrt(8)
    al = np.vdot(T2.flatten(), M.flatten()); OUT['local_conj_map_is_T2_up_to_phase'] = float(np.abs(M - (al/abs(al))*T2).max())
    MM = M*(np.conj(al)/abs(al))
    # C = (L,e) -> (R,-e): C^2 on the pair space: C = [[0, M'],[M,0]] K ; C^2 = M' conj(M)
    Np, _ = nullspace([VRx(-k, -x) for k in ks], [VLx(k, x) for k in ks], conj=True)
    Mp = Np[0]; Mp = Mp/np.linalg.norm(Mp)*np.sqrt(8)
    C2 = Mp @ MM.conj()
    lam = np.trace(C2)/8
    OUT['C_squared_on_pair'] = {'C2_is_scalar_err': float(np.abs(C2 - lam*np.eye(8)).max()), 'abs_scalar': float(abs(lam))}
    # the scalar's phase can be absorbed in Mp unless constrained; report the phase-free invariant M' conj(M) with Mp chosen = T2^-1 type
    OUT['T2_real'] = float(np.abs(T2.imag).max()) if np.iscomplexobj(T2) else 0.0
    OUT['T2_squared'] = float(np.abs(T2@T2 - np.trace(T2@T2)/8*np.eye(8)).max()); OUT['T2_squared_scalar'] = complex(np.trace(T2@T2)/8)
# ---------------- B2: the explicit state test
k = rng.uniform(-1.2, 1.2, 3); x = 0.41
def eig(M):
    w, v = np.linalg.eig(M); return np.angle(w), v
# hand L on both labels (one hand everywhere)
WL = np.block([[VLx(k, x), np.zeros((8,8))], [np.zeros((8,8)), VLx(k, -x)]])
WLm = np.block([[VLx(-k, x), np.zeros((8,8))], [np.zeros((8,8)), VLx(-k, -x)]])
# assembly L on e, R on -e
WLR = np.block([[VLx(k, x), np.zeros((8,8))], [np.zeros((8,8)), VRx(k, -x)]])
WLRm = np.block([[VLx(-k, x), np.zeros((8,8))], [np.zeros((8,8)), VRx(-k, -x)]])
res = {}
for name, W, Wm, Cmat in (('L_on_e_and_-e', WL, WLm, None), ('L_on_e_R_on_-e', WLR, WLRm, MM)):
    we, ve = eig(Wm)     # at -k
    out = []
    for i in range(16):
        if ve[:8, i].__abs__().sum() < 1e-9 or abs(we[i]) < 1e-6 or abs(abs(we[i]) - np.pi) < 1e-6: continue
        if we[i] >= 0: continue                              # label e, frequency -w, momentum -k
        if np.linalg.norm(ve[8:, i]) > 1e-8: continue
        psi = ve[:, i]/np.linalg.norm(ve[:, i])
        # local conjugate: position-space conjugation = Bloch conj with k -> -k, then the intertwiner (if any) into the -e slot
        if Cmat is None:
            cand = np.concatenate([np.zeros(8), psi[:8].conj()])            # plain conjugate placed on the -e slot, no intertwiner
        else:
            cand = np.concatenate([np.zeros(8), Cmat @ psi[:8].conj()])
        cand = cand/np.linalg.norm(cand)
        r = W @ cand - np.exp(-1j*we[i]) * cand                         # is it an eigenvector of W(k) with frequency +w on label -e?
        out.append({'w': float(-we[i]), 'residual': float(np.linalg.norm(r)),
                    'overlap_with_label_e_slot': float(np.linalg.norm(cand[:8]))})
    res[name] = out
OUT['B2_state_test'] = res
# ---------------- B3: counts of positive-frequency moving bands per walker and per line, and on the 128
def count_pos(M):
    w = np.angle(np.linalg.eigvals(M))
    moving = [a for a in w if 1e-7 < abs(a) < np.pi - 1e-7]
    return sum(1 for a in moving if a > 0), sum(1 for a in moving if a < 0), 8 - len(moving)
cnt = {}
for h in 'LR':
    for xs in (1, -1):
        cnt[f'{h}(x={"+" if xs>0 else "-"})'] = [count_pos(V[h](kk, xs*0.63)) for kk in ks[:3]]
OUT['B3_positive_negative_flat_per_walker'] = cnt
# ---------------- C: Rev on the labelled walk: Rev maps forward root n_j + e to backward root -(n_j+e): same walker
# in the 16-slot G1 space, does any part of the step map e-slots to -e slots?  (off-diagonal label blocks of every factor)
facs = {'Rev8 (x) 1': np.kron(I2, Rev), 'S8 (x) 1': np.kron(I2, S8)}
OUT['C_step_factors_offdiag_label'] = {k_: float(max(np.abs(F_[:8,8:]).max(), np.abs(F_[8:,:8]).max())) for k_, F_ in facs.items()}
# unitary symmetry w0 = -1 of E8 maps the e-walker to the -e walker AND x -> -x (it acts on the field too): check V_L(k,x) block vs V_L(k,-x)
OUT['C_unitary_map_e_to_-e_at_fixed_field'] = [r for r in tab if (not r['antilinear']) and r['from'].startswith('L(k+') and r['to'] == 'L(k, -x)']
json.dump(OUT, open('<local-path>', 'w'), indent=1, default=str)
for k_, v_ in OUT.items():
    if k_ == 'B1_intertwiners':
        print('B1 intertwiners (nonzero dims):')
        for r in v_:
            if r['dim']: print('  ', r)
        print('   (all others dim 0)')
    else: print(k_, ':', v_)
