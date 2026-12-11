"""Run 1284: the wall's complex turn built from gates. numpy only, exhaustive, no random numbers.

A bit b is read as s(b) = +1 (nought) or -1 (one). An amount is two wires (real, imaginary): z = s(x) + i s(y).
"""
import itertools, json, math
import numpy as np

def s(b): return 1 - 2 * b
def dec(x, y): return complex(s(x), s(y))
STATES = [(x, y) for x in (0, 1) for y in (0, 1)]
I = 1j

# ---------- (1) the eight signed permutations of two wires ----------
def sp(swap, fr, fi):
    """swap the wires (or not), then flip the new real wire (fr) and the new imaginary wire (fi)."""
    def f(x, y):
        a, b = (y, x) if swap else (x, y)
        return (a ^ fr, b ^ fi)
    return f

cands = {"1": lambda z: z, "-1": lambda z: -z, "conj": lambda z: z.conjugate(), "-conj": lambda z: -z.conjugate(),
         "i": lambda z: I * z, "-i": lambda z: -I * z, "i conj": lambda z: I * z.conjugate(),
         "-i conj": lambda z: -I * z.conjugate()}
table = []
for swap, fr, fi in itertools.product((0, 1), repeat=3):
    f = sp(swap, fr, fi)
    names = [n for n, g in cands.items() if all(dec(*f(x, y)) == g(dec(x, y)) for x, y in STATES)]
    # order
    order = None
    for k in range(1, 9):
        ok = True
        for st in STATES:
            w = st
            for _ in range(k): w = f(*w)
            ok &= (w == st)
        if ok: order = k; break
    still = [st for st in STATES if f(*st) == st]
    # as Twist ring at N=2 (only when swapped): new0 = x1 + f0, new1 = x0 + f1 -> f = (fr, fi), parity fr+fi
    table.append(dict(swap=swap, flip_new_real=fr, flip_new_imag=fi, acts_as=names, order=order,
                      still_states=still, twist_ring_flips=[fr, fi] if swap else None,
                      parity=(fr + fi) % 2 if swap else None))

# relabelling by conj (flip imaginary wire) conjugates the i ring into?
f_i = sp(1, 1, 0); g = lambda x, y: (x, y ^ 1)
conj_i = {st: g(*f_i(*g(*st))) for st in STATES}
conj_i_is = [n for n, h in cands.items() if all(dec(*conj_i[st]) == h(dec(*st)) for st in STATES)]

# ---------- (2)-(3) the quarter-turn body as a gate machine on a ring of L places ----------
# wire index: place x, amount a (0=A forward, 1=B back), part p (0 real, 1 imag) -> 4x + 2a + p
def coin_wires(Ar, Ai, Br, Bi, mirrored):
    # plain coin at pi/2: (A,B) -> -i(B, A).  -i(u+iv) = v - iu: real' = imag, imag' = not real
    nAr, nAi, nBr, nBi = Bi, Br ^ 1, Ai, Ar ^ 1
    if mirrored:  # coin(-pi/2) = +i swap = -(coin(pi/2)): flip all four outputs
        nAr, nAi, nBr, nBi = nAr ^ 1, nAi ^ 1, nBr ^ 1, nBi ^ 1
    return nAr, nAi, nBr, nBi

def gate_step(bits, L, S):
    """bits: array (..., L,2,2). coin at each place, then A moves up one place, B down one."""
    out = np.zeros_like(bits)
    for x in range(L):
        c = coin_wires(bits[..., x, 0, 0], bits[..., x, 0, 1], bits[..., x, 1, 0], bits[..., x, 1, 1], S[x])
        out[..., (x + 1) % L, 0, 0] = c[0]; out[..., (x + 1) % L, 0, 1] = c[1]   # A' at x+1 from coin at x
        out[..., (x - 1) % L, 1, 0] = c[2]; out[..., (x - 1) % L, 1, 1] = c[3]   # B' at x-1 from coin at x
    return out

def decode(bits):
    return (1 - 2 * bits[..., 0]) + 1j * (1 - 2 * bits[..., 1])   # shape (..., L, 2)

def walk_step(psi, theta):
    """MirrorIsSignFlip.step on a ring: A'(x) = (coin(theta(x-1)) psi(x-1))_0, B'(x) = (coin(theta(x+1)) psi(x+1))_1."""
    L = psi.shape[-2]; out = np.zeros_like(psi)
    for x in range(L):
        c, sn = np.cos(theta[x]), np.sin(theta[x])
        M = np.array([[c, -1j * sn], [-1j * sn, c]])
        v = psi[..., x, :] @ M.T
        out[..., (x + 1) % L, 0] = v[..., 0]; out[..., (x - 1) % L, 1] = v[..., 1]
    return out

def exhaustive(L, S, ticks=8):
    theta = np.array([-math.pi / 2 if S[x] else math.pi / 2 for x in range(L)])
    codes = np.arange(4 ** (2 * L))
    bits = ((codes[:, None] >> np.arange(4 * L)[None, :]) & 1).reshape(-1, L, 2, 2)
    psi = decode(bits).astype(complex); worst = 0.0
    for _ in range(ticks):
        bits = gate_step(bits, L, S); psi = walk_step(psi, theta)
        worst = max(worst, float(np.abs(decode(bits) - psi).max()))
    return len(codes), worst

def loops(L, S):
    """the wire permutation and its flips: follow each wire's value to where it goes."""
    # build: for each input wire w, (target wire, flip)
    nxt = {}
    for x in range(L):
        # coin outputs (Ar', Ai', Br', Bi') at x come from inputs (Bi, Br, Ai, Ar) with flips (0,1,0,1) (+1 if mirrored)
        m = 1 if S[x] else 0
        src = [(1, 1, 0 ^ m), (1, 0, 1 ^ m), (0, 1, 0 ^ m), (0, 0, 1 ^ m)]  # (amount, part, flip) feeding each output
        dests = [((x + 1) % L, 0, 0), ((x + 1) % L, 0, 1), ((x - 1) % L, 1, 0), ((x - 1) % L, 1, 1)]
        for (a, p, fl), d in zip(src, dests):
            nxt[(x, a, p)] = (d, fl)
    seen = set(); out = []
    for w0 in sorted(nxt):
        if w0 in seen: continue
        w, flips, cyc = w0, 0, []
        while w not in seen:
            seen.add(w); cyc.append(w); w, fl = nxt[w]; flips += fl
        places = sorted({c[0] for c in cyc})
        inS = sum(S[p] for p in places)
        out.append(dict(wires=cyc, length=len(cyc), flips=flips, parity=flips % 2, places=places, places_in_S=inS))
    return out

machine = []
for L in range(2, 6):
    for S in itertools.product((0, 1), repeat=L):
        
        n, worst = exhaustive(L, list(S), ticks=8)
        lp = loops(L, list(S))
        machine.append(dict(L=L, S=list(S), starts=n, max_diff=worst,
                            loop_lengths=sorted({l["length"] for l in lp}),
                            parity_by_inS={str(k): sorted({l["parity"] for l in lp if l["places_in_S"] == k}) for k in (0, 1, 2)}))

# loops on a longer ring with a stretch, for the table in the notes
L6 = 8; S6 = [0, 0, 1, 1, 1, 0, 0, 0]
loop_table = [dict(places=l["places"], length=l["length"], flips=l["flips"], parity=l["parity"], places_in_S=l["places_in_S"])
              for l in loops(L6, S6)]

# relabelling test: relabel by flipping B's two wires on S (WAL-160's G); count the flips left and where
def flips_after_relabel(L, S, g):
    """g[(x,a,p)] in {0,1}. moved flip on the edge w -> w' : fl + g(w') - g(w)  (Twist.moved)."""
    res = []
    for x in range(L):
        m = 1 if S[x] else 0
        src = [(1, 1, 0 ^ m), (1, 0, 1 ^ m), (0, 1, 0 ^ m), (0, 0, 1 ^ m)]
        dests = [((x + 1) % L, 0, 0), ((x + 1) % L, 0, 1), ((x - 1) % L, 1, 0), ((x - 1) % L, 1, 1)]
        for (a, p, fl), d in zip(src, dests):
            res.append(((x, a, p), d, (fl + g[d] + g[(x, a, p)]) % 2))
    return res
gG = {(x, a, p): (1 if (S6[x] and a == 1) else 0) for x in range(L6) for a in (0, 1) for p in (0, 1)}
plain = flips_after_relabel(L6, [0] * L6, {k: 0 for k in gG})
after = flips_after_relabel(L6, S6, gG)
diff_edges = [(str(w), str(d)) for (w, d, f1), (_, _, f0) in zip(after, plain) if f1 != f0]

# ---------- (4) means ----------
mean_checks = {}
for n in (1, 2, 3, 4):
    worst = 0.0; count = 0
    for code in range(4 ** n):
        st = [((code >> (2 * t)) & 1, (code >> (2 * t + 1)) & 1) for t in range(n)]
        m = np.mean([dec(*w) for w in st])
        for swap, fr, fi in itertools.product((0, 1), repeat=3):
            f = sp(swap, fr, fi)
            name = [r for r in table if (r["swap"], r["flip_new_real"], r["flip_new_imag"]) == (swap, fr, fi)][0]["acts_as"][0]
            mo = np.mean([dec(*f(*w)) for w in st])
            worst = max(worst, abs(mo - cands[name](m))); count += 1
    mean_checks[n] = dict(cases=count, max_diff=worst)

# the machine on means: streams of length 2 at each wire, L = 3, every start: mean of the gate runs vs walk on the mean
L = 3; theta = np.full(L, math.pi / 2); worstm = 0.0; cnt = 0
for c1 in range(0, 4 ** (2 * L), 37):          # a fixed stride through the starts (a choice of the experimenter)
    for c2 in range(0, 4 ** (2 * L), 53):
        b1 = np.array([(c1 >> k) & 1 for k in range(4 * L)]).reshape(L, 2, 2)
        b2 = np.array([(c2 >> k) & 1 for k in range(4 * L)]).reshape(L, 2, 2)
        psi = (decode(b1) + decode(b2)) / 2
        for _ in range(6):
            b1 = gate_step(b1, L, [0] * L); b2 = gate_step(b2, L, [0] * L); psi = walk_step(psi, theta)
            worstm = max(worstm, np.abs((decode(b1) + decode(b2)) / 2 - psi).max())
        cnt += 1

# ---------- (5) other angles ----------
def kmax(th): return 1 / (abs(math.cos(th)) + abs(math.sin(th)))
other = {}
for name, th in (("eighth", math.pi / 4), ("third", 2 * math.pi / 3), ("quarter", math.pi / 2)):
    k = kmax(th)
    other[name] = dict(theta=th, k_max=k, size_sq_kept=k * k, size_sq_lost=1 - k * k)
# the eighth by a pick clocked by a ring of two, at half rate: output stream 2n long:
# real: a_t, not b_t ; imag: a_t, b_t  (wires of the input amount z = a + ib)
worst8 = 0.0; c8 = 0
for n in (1, 2, 3):
    for code in range(4 ** n):
        st = [((code >> (2 * t)) & 1, (code >> (2 * t + 1)) & 1) for t in range(n)]
        m = np.mean([dec(*w) for w in st])
        outr = []; outi = []
        for (x, y) in st:
            outr += [x, y ^ 1]; outi += [x, y]
        mo = np.mean([s(b) for b in outr]) + 1j * np.mean([s(b) for b in outi])
        target = kmax(math.pi / 4) * np.exp(1j * math.pi / 4) * m
        worst8 = max(worst8, abs(mo - target)); c8 += 1

res = dict(eight=table, conj_relabels_i_ring_into=conj_i_is, machine=machine,
           loop_table_L8=dict(S=S6, loops=loop_table), edges_whose_flip_changes_after_relabel_G=diff_edges,
           mean_checks=mean_checks, machine_on_means=dict(pairs=cnt, max_diff=worstm),
           other_angles=other, eighth_by_clocked_pick=dict(cases=c8, max_diff=worst8))
json.dump(res, open(__file__.replace("run.py", "results.json"), "w"), indent=1, default=str)
for r in table: print(r)
print("conj relabels i ring into", conj_i_is)
for m in machine: print(m)
for l in loop_table: print(l)
print("edges changed after relabel G:", diff_edges)
print(mean_checks, cnt, worstm)
print(other); print("eighth pick", c8, worst8)
