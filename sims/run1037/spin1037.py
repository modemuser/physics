"""Run 1037: the body's move as a walk of one number per link, and as a pass/bounce rule (see lab_notes.md)."""
import itertools, json, os
import numpy as np
HERE = os.path.dirname(os.path.abspath(__file__)); OUT = {}
np.set_printoptions(precision=3, suppress=True, linewidth=200)
STEPS = list(itertools.product((1, -1), repeat=3)); E = np.array(STEPS, float); chi = E[:, 0] * E[:, 1] * E[:, 2]
SX = np.array([[0, 1], [1, 0]], complex); SY = np.array([[0, -1j], [1j, 0]], complex); SZ = np.array([[1, 0], [0, -1]], complex); I2 = np.eye(2)
P = lambda s, a: (I2 + a * s) / 2
vec = lambda s, a: np.linalg.eigh(a * s)[1][:, 1]                      # the state with spin +1 along a x axis
R = np.zeros((8, 8))
for i, e in enumerate(STEPS):
    R[i, STEPS.index(tuple(-c for c in e))] = 1
Ae = [P(SX, e[0]) @ P(SY, e[1]) @ P(SZ, e[2]) for e in STEPS]
a = np.array([vec(SX, e[0]) for e in STEPS]).T                          # 2 x 8
bz = np.array([vec(SZ, e[2]) for e in STEPS])                           # 8 x 2 (rows are kets)
g = np.array([vec(SX, e[0]).conj() @ Ae[i] @ vec(SZ, e[2]) for i, e in enumerate(STEPS)])
A_mat = a * g                                                           # psi = sum_e a_e g_e phi_e
B = bz.conj()                                                           # phi_e = <z e_z| psi>
C = B @ A_mat
OUT["rank1"] = float(max(np.linalg.svd(x, compute_uv=False)[1] for x in Ae))
OUT["A_e"] = float(max(np.abs(np.outer(A_mat[:, i], B[i]) - Ae[i]).max() for i in range(8)))
OUT["CC"] = float(np.abs(C @ C - C).max()); OUT["rankC"] = int(np.linalg.matrix_rank(C))
OUT["diag"] = float(np.abs(np.diag(C) - (1 + 1j * chi) / 4).max()); OUT["herm"] = float(np.abs(C - C.conj().T).max())
print("S1: second singular value of A_e %.1e; A_e = a g b^dagger %.1e; C C = C %.1e; rank %d; diagonal (1 + i chi)/4 %.1e; C - C^dagger %.2f"
      % (OUT["rank1"], OUT["A_e"], OUT["CC"], OUT["rankC"], OUT["diag"], OUT["herm"]))
rng = np.random.default_rng(37); QS = rng.uniform(-np.pi, np.pi, (200, 3)); worst = 0.0
for p in QS:
    W = sum(np.exp(-1j * (p @ E[i])) * Ae[i] for i in range(8)); ev = np.linalg.eigvals(np.diag(np.exp(-1j * E @ p)) @ C)
    ev = ev[np.argsort(-np.abs(ev))]
    worst = max(worst, min(np.abs(np.sort_complex(ev[:2]) - np.sort_complex(np.linalg.eigvals(W))).max(), 9), np.abs(ev[2:]).max())
OUT["weyl_on_links"] = float(worst); print("    eigenvalues of the walk on the links against those of W(p), and the other six against zero: %.1e" % worst)
Cb = C.conj()
OUT["RCR"] = float(np.abs(R @ C @ R - Cb).max()); OUT["CCb"] = float(np.abs(C @ Cb).max()); OUT["CbC"] = float(np.abs(Cb @ C).max())
S = C + Cb
OUT["S_proj"] = float(np.abs(S @ S - S).max()); OUT["S_herm"] = float(np.abs(S - S.conj().T).max())
print("S2: R C R - conj(C) %.1e; C conj(C) %.2f; conj(C) C %.2f; (C + conj C)^2 - itself %.2f; Hermitian %.2f; rank %d"
      % (OUT["RCR"], OUT["CCb"], OUT["CbC"], OUT["S_proj"], OUT["S_herm"], np.linalg.matrix_rank(S)))
print("    R C R against C, C^T, C^dagger: %.2f %.2f %.2f" % (np.abs(R @ C @ R - C).max(), np.abs(R @ C @ R - C.T).max(), np.abs(R @ C @ R - C.conj().T).max()))
print("C x 4 =\n", C * 4)


def phases(W):
    ev = np.linalg.eigvals(W); return np.sort(np.angle(ev)), np.abs(ev)


def try_rule(name, passes, D, form):
    """largest miss of 'every phase of the body and its mirror image is among the rule's phases'"""
    worst = 0.0; nonunit = 0.0
    for p in QS[:60]:
        Sft = np.diag(np.exp(1j * E @ p)); n = np.eye(8)
        if form == "SR":
            W = Sft @ R @ (passes - np.exp(1j * D) * (n - passes))
        else:
            W = Sft @ (passes - np.exp(1j * D) * R @ (n - passes))
        ph, mod = phases(W * np.exp(-1j * D / 2)); nonunit = max(nonunit, np.abs(mod - 1).max())
        c = np.cos(p).prod(); s = np.sin(p).prod()
        for sg in (1, -1):
            Eb = np.arccos(np.clip(np.cos(D / 2) * (c + sg * s), -1, 1))
            for t in (Eb, -Eb):
                worst = max(worst, np.abs(np.angle(np.exp(1j * (ph - t)))).min())
    print("   %-34s form %-2s D = %.1f: body and mirror phases among the rule's: miss %.1e; |eigenvalue| - 1: %.1e" % (name, form, D, worst, nonunit))
    return worst, nonunit


print("S3:")
Ph = S / 2 if OUT["S_proj"] > 1e-9 else S
U_, sv, Vh = np.linalg.svd(np.hstack([C, Cb])); Prange = U_[:, :np.sum(sv > 1e-9)] @ U_[:, :np.sum(sv > 1e-9)].conj().T
print("   rank of the span of the ranges of C and conj(C): %d" % np.sum(sv > 1e-9))
for name, pz in (("C", C), ("C + conj C", S), ("Hermitian part of C", (C + C.conj().T) / 2), ("span of the two ranges", Prange)):
    for form in ("SR", "S"):
        for D in (0.0, 0.6):
            OUT[f"{name}|{form}|{D}"] = try_rule(name, pz, D, form)
json.dump(OUT, open(os.path.join(HERE, "res_spin.json"), "w"), indent=1)
