"""Run 1793 part A3b: the tower pair's whole moving part (C^3 x C^3 for the time i), its complex Schmidt values;
and the same pair's static part (frequencies 0 and pi), where the time i does not exist."""
import sys
import numpy as np
sys.path.insert(0, '<local-path>'); sys.path.insert(0, '<local-path>')
from partA3 import VL, VR, qt, TW, say, lines
import scipy.linalg as sl
lines.clear()
for kx in (0.3, 1.0, 2.0):
    k = np.array([kx, 0, 0])
    J1, P1 = qt(VL(k)); J2, P2 = qt(VR(k))
    e0 = TW.e0; psi = (np.outer(e0, e0) + np.outer(TW.JL@e0, TW.JR@e0))/np.sqrt(2)
    # moving bases
    B1 = sl.orth(P1); B2 = sl.orth(P2)
    c = B1.T@psi@B2; j1 = B1.T@J1@B1; j2 = -(B2.T@J2@B2)      # walker R with the transported i
    # complexify: identified sector component: project c onto {j1 c = c j2^T}
    cid = (c + j1@c@j2.T)/2 ; can = (c - j1@c@j2.T)/2   # (j1 x j2) = -1 on identified sector: j1 c j2^T = -c there
    # careful: on identified, j1 c = c j2^T -> j1 c j2^T = c j2^T j2^T = -c. So identified part = (c - j1 c j2^T)/2
    cid, can = (c - j1@c@j2.T)/2, (c + j1@c@j2.T)/2
    # complex matrix: choose complex orthonormal bases: eigenvectors of j with eigenvalue -i (so that j acts as i on coordinates)
    def cb(j):
        w, U = np.linalg.eig(j); idx = np.where(w.imag < 0)[0]; Q, _ = np.linalg.qr(U[:, idx]); return Q
    Q1, Q2 = cb(j1), cb(j2)
    Zc = np.sqrt(2)*Q1.conj().T@cid@Q2.conj()
    sv = np.linalg.svd(Zc, compute_uv=False)
    tot = np.sum(psi**2)
    say(f"|k|={kx}: weight moving x moving {np.sum(c**2):.4f}; identified (transported i) {np.sum(cid**2):.4f}; anti {np.sum(can**2):.4f};"
        f" complex Schmidt values {np.round(sv,5)} (|Zc|^2 {np.sum(np.abs(Zc)**2):.4f})")
    s1 = np.linalg.norm((np.eye(8)-P1)@psi@(np.eye(8)-P2).T); s2 = np.linalg.norm(P1@psi@(np.eye(8)-P2).T); s3 = np.linalg.norm((np.eye(8)-P1)@psi@P2.T)
    say(f"   weight static x static {s1**2:.4f}; moving x static {s2**2:.4f}; static x moving {s3**2:.4f}")
open('<local-path>', 'w').write("\n".join(lines) + "\n")
