"""Run 1470: the three mirrors on gates. Exhaustive counts."""
import itertools, json
import numpy as np
out = {}

# ---------- A: rings of NOTs
def ring_tables(N):
    S = np.arange(2**N)
    bits = (S[:, None] >> np.arange(N)) & 1                      # bits[state, wire]
    def enc(b): return (b << np.arange(N)).sum(axis=1)
    F = enc(1 - np.roll(bits, 1, axis=1))                        # x'_i = not x_{i-1}
    R = enc(1 - np.roll(bits, -1, axis=1))                       # x'_i = not x_{i+1}
    return bits, enc, F, R
A = {}
for N in range(3, 9):
    bits, enc, F, R = ring_tables(N)
    inv = np.empty_like(F); inv[F] = np.arange(2**N)
    rev_is_inv = bool((R == inv).all())
    sym = []; rev = []
    for refl in (0, 1):
        for rot in range(N):
            perm = [((-i if refl else i) + rot) % N for i in range(N)]   # new wire i holds old wire perm[i]
            for c in range(2**N):
                cb = (c >> np.arange(N)) & 1
                G = enc(bits[:, perm] ^ cb)                      # relabelling as a map of states
                Ginv = np.empty_like(G); Ginv[G] = np.arange(2**N)
                conj = G[F[Ginv]]
                if (conj == F).all(): sym.append((refl, rot, c))
                if (conj == inv).all(): rev.append((refl, rot, c))
    A[N] = dict(reversed_is_inverse=rev_is_inv, symmetries=len(sym), to_inverse=len(rev),
                sym_all_turns=all(r == 0 for r, _, _ in sym), rev_all_mirrors=all(r == 1 for r, _, _ in rev),
                flips_in_sym=sorted({c for _, _, c in sym}), flips_in_rev=sorted({c for _, _, c in rev}),
                of=2*N*2**N)
    print('A', N, A[N])
out['A_rings_of_NOTs'] = A

# ---------- B: all NOR nets on n nodes
def nets(n):
    S = np.arange(2**n)
    bits = (S[:, None] >> np.arange(n)) & 1
    res = dict(graphs=0, one_to_one=0, one_to_one_perm=0, reversed_is_inverse_among_1to1=0,
               nor_eq_nand=0, nor_eq_nand_all_indeg1=0, reversed_one_to_one_lossy=0)
    w = (1 << np.arange(n))
    for g in range(2**(n*n)):
        adj = np.array([(g >> k) & 1 for k in range(n*n)]).reshape(n, n)   # adj[u, v] = 1: v reads u
        anyin = (bits @ adj) > 0                                           # [state, v]
        allin = (bits @ adj) == adj.sum(axis=0)
        Fn = ((~anyin).astype(int) * w).sum(axis=1)
        Fa = ((~allin).astype(int) * w).sum(axis=1)
        res['graphs'] += 1
        one = len(set(Fn.tolist())) == 2**n
        indeg1 = bool((adj.sum(axis=0) == 1).all())
        if (Fn == Fa).all():
            res['nor_eq_nand'] += 1; res['nor_eq_nand_all_indeg1'] += indeg1
        if one:
            res['one_to_one'] += 1
            perm = indeg1 and bool((adj.sum(axis=1) == 1).all())
            res['one_to_one_perm'] += perm
            anyT = (bits @ adj.T) > 0
            FT = ((~anyT).astype(int) * w).sum(axis=1)
            inv = np.empty_like(Fn); inv[Fn] = np.arange(2**n)
            res['reversed_is_inverse_among_1to1'] += bool((FT == inv).all())
    return res
out['B_nor_nets'] = {3: nets(3), 4: nets(4)}
for k, v in out['B_nor_nets'].items(): print('B', k, v)

# ---------- C: the gate of three on a ring of N places
def gate_machine(N, pi, s, nand=False):
    """GateOfThree.step: x'(i)(j) = gate(x(i - s_j))(pi j). State index: bit 3*i + j."""
    n = 3*N; S = np.arange(2**n)
    b = ((S[:, None] >> np.arange(n)) & 1).reshape(-1, N, 3)
    g = b.copy(); g[:, :, 2] = b[:, :, 2] ^ (1 - (b[:, :, 0] | b[:, :, 1]))
    if nand: g[:, :, 2] = b[:, :, 2] ^ (1 - (b[:, :, 0] & b[:, :, 1]))
    new = np.empty_like(b)
    for j in range(3):
        new[:, :, j] = np.roll(g[:, :, pi[j]], s[j], axis=1)
    return (new.reshape(-1, n) << np.arange(n)).sum(axis=1), b
def relabellings(N, b):
    n = 3*N; S = np.arange(2**n); sh = np.arange(n)
    g = b.copy(); g[:, :, 2] = b[:, :, 2] ^ (1 - (b[:, :, 0] | b[:, :, 1]))
    Gmap = (g.reshape(-1, n) << sh).sum(axis=1)                  # the gate at every place, an involution
    for mir in (0, 1):
        for sig in itertools.permutations(range(3)):
            for c in range(8):
                cb = np.array([(c >> k) & 1 for k in range(3)])
                x = b[:, ::-1, :] if mir else b
                x = np.roll(x, 1, axis=1) if mir else x          # mirror i -> -i on Z_N
                x = x[:, :, list(sig)] ^ cb
                R = (x.reshape(-1, n) << sh).sum(axis=1)
                for viaG in (0, 1):
                    yield (mir, sig, c, viaG), (R[Gmap] if viaG else R)
C = {}
cyc = {'p<-q,q<-r,r<-p': (1, 2, 0), 'p<-r,q<-p,r<-q': (2, 0, 1)}
detail = {}
for N in (3, 4):
    tot = dict(machines=0, with_reversing=0, with_reversing_flip=0, reaches_nand_inverse=0,
               distinct3=0, distinct3_with_reversing=0, two_equal_or_all=0, two_equal_with_reversing=0)
    for name, pi in cyc.items():
        for s in itertools.product((-1, 0, 1), repeat=3):
            F, b = gate_machine(N, pi, s); n = 3*N
            inv = np.empty_like(F); inv[F] = np.arange(2**n)
            Fn, _ = gate_machine(N, pi, s, nand=True)
            invn = np.empty_like(Fn); invn[Fn] = np.arange(2**n)
            hits = []; nandhit = 0
            for lab, R in relabellings(N, b):
                Rinv = np.empty_like(R); Rinv[R] = np.arange(2**n)
                conj = R[F[Rinv]]
                if (conj == inv).all(): hits.append(lab)
                if (conj == invn).all() or (conj == Fn).all(): nandhit += 1
            tot['machines'] += 1; tot['with_reversing'] += bool(hits)
            tot['with_reversing_flip'] += any(h[2] != 0 for h in hits)
            tot['reaches_nand_inverse'] += bool(nandhit)
            d3 = len(set(x % N for x in s)) == 3
            tot['distinct3'] += d3; tot['distinct3_with_reversing'] += d3 and bool(hits)
            tot['two_equal_or_all'] += (not d3); tot['two_equal_with_reversing'] += (not d3) and bool(hits)
            if N == 4 and (s == (-1, 1, -1) or s == (1, 0, -1) or s == (1, 1, 1) or s == (1, -1, -1)):
                detail[f'{name} s={s}'] = [dict(mirror=h[0], wires=h[1], flip=h[2], via_gate=h[3]) for h in hits]
    C[N] = tot; print('C', N, tot)
out['C_gate_of_three'] = C; out['C_detail_N4'] = detail
for k, v in detail.items(): print('  ', k, v)

# ---------- D: the rotor's sense
w = np.exp(2j*np.pi/3)
def zsum(bits3, ww): s = 2*bits3 - 1; return s[:, 0] + s[:, 1]*ww + s[:, 2]*ww**2
bits, enc, F, R = ring_tables(3)
D = {}
for nm, T, ww in [('forward', F, w), ('edges reversed', R, w), ('forward, reader conjugate', F, np.conj(w))]:
    z0 = zsum(bits, ww); z1 = zsum(bits[T], ww)
    ok = np.abs(z0) > 1e-9
    D[nm] = sorted(set(np.round(np.angle(z1[ok]/z0[ok])/(np.pi/3), 6).tolist()))
comp = 7 - np.arange(8)
z0 = zsum(bits[comp], w); z1 = zsum(bits[F[comp]], w); ok = np.abs(z0) > 1e-9
D['forward, every bit flipped'] = sorted(set(np.round(np.angle(z1[ok]/z0[ok])/(np.pi/3), 6).tolist()))
out['D_rotor_turn_in_sixths'] = D; print('D', D)
json.dump(out, open('results.json', 'w'), indent=1, default=str)
