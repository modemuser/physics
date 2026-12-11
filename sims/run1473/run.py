"""Run 1473: a one-way face (cut link) normal to z; ring of N planes, plane waves along the face."""
import json, sys
import numpy as np
sys.path.insert(0, '../run1471')
from lib import UP, DN
N = 40; MU = 0.3; Z0 = 20
def Mm(k, p): return UP[k]*np.exp(-1j*p) + DN[k]*np.exp(1j*p)
def Mi(k, p): return UP[k]*np.exp(1j*p) + DN[k]*np.exp(-1j*p)
def build(kx, ky, cut):
    Z1 = np.zeros((2*N, 2*N), complex); Z2 = np.zeros((2*N, 2*N), complex)
    for z in range(N):
        zm, zp = (z - 1) % N, (z + 1) % N
        up_ok = not (cut in ('up', 'both') and z == Z0)            # hop zm -> z arriving at Z0 from below
        dn_ok = not (cut in ('down', 'both') and zp == Z0)         # hop zp -> z leaving Z0 downward
        if up_ok: Z1[2*z:2*z+2, 2*zm:2*zm+2] += UP[2]              # hand 1: up part comes from z - 1
        if dn_ok: Z1[2*z:2*z+2, 2*zp:2*zp+2] += DN[2]
        if dn_ok: Z2[2*z:2*z+2, 2*zp:2*zp+2] += UP[2]              # hand 2 (move undone): up part comes from z + 1
        if up_ok: Z2[2*z:2*z+2, 2*zm:2*zm+2] += DN[2]
    I = np.eye(N)
    W1 = np.kron(I, Mm(0, kx) @ Mm(1, ky)) @ Z1                    # z, then y, then x
    W2 = Z2 @ np.kron(I, Mi(1, ky) @ Mi(0, kx))                    # x, then y, then z
    c, s = np.cos(MU), np.sin(MU); O = np.zeros_like(W1)
    return np.block([[c*W1, -s*W2], [s*W1, c*W2]])
def setdist(a, b):
    return float(max(np.min(np.abs(a[:, None] - b[None, :]), axis=1).max(), np.min(np.abs(a[:, None] - b[None, :]), axis=0).max()))
def branch(U):
    lam, V = np.linalg.eig(U)       # U unitary; group by sign of the phase
    Ah = (U + U.conj().T)/2; Bh = (U - U.conj().T)/(2j)            # sin part: Bh = -sin E
    w, V = np.linalg.eigh(Bh)
    Pp = V[:, w < 0] @ V[:, w < 0].conj().T                        # E > 0: body
    Pm = V[:, w > 0] @ V[:, w > 0].conj().T
    return Pp, Pm
out = {}
qs = {'q=(0.3,0.2)': (0.3, 0.2), 'q=(-0.3,0.2)': (-0.3, 0.2), 'q=(0.3,-0.2)': (0.3, -0.2), 'q=(0.3,0)': (0.3, 0.0), 'q=(0,0)': (0.0, 0.0),
      'doubler image of (0.3,0.2)': (0.3 + np.pi/2, np.pi/2 - 0.2)}
for name, (kx, ky) in qs.items():
    U = build(kx, ky, None); Pp, Pm = branch(U)
    r = {'unitary_error': float(np.abs(U @ U.conj().T - np.eye(4*N)).max()), 'branch_dims': [int(round(np.trace(Pp).real)), int(round(np.trace(Pm).real))]}
    spec = {}
    for cut in ('up', 'down', 'both'):
        M = build(kx, ky, cut); spec[cut] = np.linalg.eigvals(M)
        for T in (20, 60):
            MT = np.linalg.matrix_power(M, T); G = MT.conj().T @ MT
            r[f'S_body {cut} T={T}'] = float(np.trace(Pp @ G).real/np.trace(Pp).real)
            r[f'S_mirror {cut} T={T}'] = float(np.trace(Pm @ G).real/np.trace(Pm).real)
        r[f'body minus mirror {cut} T=60'] = r[f'S_body {cut} T=60'] - r[f'S_mirror {cut} T=60']
    r['spec(down) vs conj spec(up)'] = setdist(spec['down'], np.conj(spec['up']))
    r['spec(up) vs conj spec(up)'] = setdist(spec['up'], np.conj(spec['up']))
    r['spec(both) vs conj spec(both)'] = setdist(spec['both'], np.conj(spec['both']))
    r['top |lambda| up, phase<0 (body) / phase>0 (mirror)'] = [float(np.abs(spec['up'][np.angle(spec['up']) < 0]).max()), float(np.abs(spec['up'][np.angle(spec['up']) > 0]).max())]
    out[name] = r; print(name); [print('   ', k, v) for k, v in r.items()]
json.dump(out, open('results.json', 'w'), indent=1)
