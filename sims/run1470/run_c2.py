"""Run 1470, part C2 (same round, widening the search of C after its prediction failed for the map's shifts):
relabellings may also slide each of the three wires along the ring by its own offset."""
import itertools, json
import numpy as np
from run import gate_machine, cyc
N = 4; n = 3*N; sh = np.arange(n)
def all_relab(b):
    g = b.copy(); g[:, :, 2] = b[:, :, 2] ^ (1 - (b[:, :, 0] | b[:, :, 1]))
    Gmap = (g.reshape(-1, n) << sh).sum(axis=1)
    for mir in (0, 1):
        x0 = np.roll(b[:, ::-1, :], 1, axis=1) if mir else b
        for sig in itertools.permutations(range(3)):
            x1 = x0[:, :, list(sig)]
            for off in itertools.product(range(N), repeat=3):
                x2 = np.stack([np.roll(x1[:, :, j], off[j], axis=1) for j in range(3)], axis=2)
                for c in (0, 7, 1, 2, 4, 3, 5, 6):
                    cb = np.array([(c >> k) & 1 for k in range(3)])
                    R = ((x2 ^ cb).reshape(-1, n) << sh).sum(axis=1)
                    for viaG in (0, 1):
                        yield (mir, sig, off, c, viaG), (R[Gmap] if viaG else R)
tot = dict(machines=0, with_reversing=0, with_flip=0, with_mirror_only=0, without_mirror_only=0, both=0, nand=0, with_symmetry_flip=0)
det = {}
for name, pi in cyc.items():
    for s in itertools.product((-1, 0, 1), repeat=3):
        F, b = gate_machine(N, pi, s)
        inv = np.empty_like(F); inv[F] = np.arange(2**n)
        Fn, _ = gate_machine(N, pi, s, nand=True); invn = np.empty_like(Fn); invn[Fn] = np.arange(2**n)
        probe = np.array([1, 2, 5, 77, 300, 1234, 4000, 2222, 3111, 999])   # quick reject on ten states, then full check
        hits = []; nand = 0; symflip = 0
        for lab, R in all_relab(b):
            Rinv = np.empty_like(R); Rinv[R] = np.arange(2**n)
            cp = R[F[Rinv[probe]]]
            if (cp == inv[probe]).all() and (R[F[Rinv]] == inv).all(): hits.append(lab)
            if ((cp == invn[probe]).all() and (R[F[Rinv]] == invn).all()) or ((cp == Fn[probe]).all() and (R[F[Rinv]] == Fn).all()): nand += 1
            if lab[3] != 0 and (cp == F[probe]).all() and (R[F[Rinv]] == F).all(): symflip += 1
        tot['machines'] += 1; tot['with_reversing'] += bool(hits); tot['with_flip'] += any(h[3] for h in hits)
        m1 = any(h[0] for h in hits); m0 = any(not h[0] for h in hits)
        tot['with_mirror_only'] += m1 and not m0; tot['without_mirror_only'] += m0 and not m1; tot['both'] += m0 and m1
        tot['nand'] += bool(nand); tot['with_symmetry_flip'] += bool(symflip)
        det[f'{name} s={s} sum={sum(s)}'] = dict(n=len(hits), mirror=sorted({h[0] for h in hits}), wires=sorted({h[1] for h in hits}), via_gate=sorted({h[4] for h in hits}))
print(tot)
for k, v in det.items(): print(k, v)
json.dump(dict(total=tot, detail=det), open('results_c2.json', 'w'), indent=1, default=str)
