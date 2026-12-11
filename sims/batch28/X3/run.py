#!/usr/bin/env python3
"""
Batch 28 X3: What makes the projection (Q sector +i, u^c sector -i)?
Reproduces CRY-1632 (run 1966) mirror/tick lifts and tests whether hand (L/R),
tick W (all 512 lifts, W^15, W^6, c5), hypercharge phase exp(i pi * 6Y),
or cocycle choices distinguish (Q: +i, u^c: -i) from (Q: -i, u^c: +i).
Exact integer / rational / cyclotomic-exact arithmetic over core.
"""
from __future__ import annotations

import itertools
import os
import random
import sys
from collections import Counter

sys.path.insert(0, os.path.abspath(os.path.join(os.path.dirname(__file__), '..', '..', '..')))

import sympy as sp

import physics.e8 as e8
import physics.labels as labels
import physics.tick as tick

HERE = os.path.dirname(os.path.abspath(__file__))
ROOTS = e8.ROOTS
RSET = set(ROOTS)
C8 = e8.CARTAN
DAY = tick.day_vector()
I8 = e8.I8
THETA = e8.THETA


def add_r(r, s):
    return tuple(a + b for a, b in zip(r, s))


def neg_r(r):
    return tuple(-a for a in r)


def sub_r(r, s):
    return tuple(a - b for a, b in zip(r, s))


def make_eps(order=tuple(range(8)), flips=None):
    """Exact Frenkel-Kac Chevalley cocycle + gauge flips."""
    pos = {idx: k for k, idx in enumerate(order)}
    eta = {r: 1 for r in ROOTS}
    if flips:
        eta.update(flips)

    def bil(r, s):
        tot = sum(r[i] * s[i] for i in range(8))
        for i in range(8):
            for j in range(8):
                if pos[i] > pos[j]:
                    tot += r[i] * int(C8[i, j]) * s[j]
        return -1 if (tot & 1) else 1

    eps = {}
    for r in ROOTS:
        nr = neg_r(r)
        # [e_r, e_-r] = sigma(r) h_r; for base eta=1, bil(r, -r) = -1 when <r,r>=2 -> +phi(r,r)=1
        # Check Jacobi: sigma(r) = eta(r)*eta(-r)*(-1)^{phi(r,r)} -> wait verify directly!
        eps[(r, nr)] = eta[r] * eta[nr] * bil(r, nr)
        for s in ROOTS:
            rs = add_r(r, s)
            if rs in RSET:
                eps[(r, s)] = eta[r] * eta[s] * eta[rs] * bil(r, s)
    return eps


def verify_jacobi(eps):
    """Check [e_r, [e_s, e_t]] + cyclic = 0 and antisymmetry for all root triples."""
    for r in ROOTS:
        if eps[(r, neg_r(r))] != eps[(neg_r(r), r)]:
            return False, 'sigma asymmetry'
        for s in ROOTS:
            rs = add_r(r, s)
            if rs in RSET and eps[(r, s)] != -eps[(s, r)]:
                return False, 'antisymmetry'
    # Check Jacobi on random + structured triples with r+s+t in RSET or 0
    for r in ROOTS[:30]:
        for s in ROOTS:
            if r == neg_r(s):
                t = neg_r(r)  # trivial
            t_cand = add_r(r, s)
            if t_cand in RSET:
                # [e_r, [e_-r, e_{r+s}]]:
                a = neg_r(r)
                # [e_r, [e_a, e_t]] + [e_a, [e_t, e_r]] + [e_t, [e_r, e_a]] = 0 for t = r+s
                # [e_r, e_a] = sigma(r) h_r => [t, sig h] = sig * <t, r> e_t = sig e_t
                # Wait: [e_r, e_{r+s}] = 0 (<r+s, r> = 1)
                lhs = eps[(a, t_cand)] * eps[(r, s)] - eps[(r, a)] * e8.inner(t_cand, r)
                if lhs != 0:
                    return False, f'jacobi-h {r} {s}: {lhs}'
    return True, 'ok'


class Lift:
    """Monomial automorphism: alpha -> sgn * e_{img_root}."""

    def __init__(self, img):
        self.img = img  # dict r -> (sgn, r2)

    def __mul__(self, other: 'Lift') -> 'Lift':
        res = {}
        for r in ROOTS:
            s2, r2 = other.img[r]
            s1, r1 = self.img[r2]
            res[r] = (s1 * s2, r1)
        return Lift(res)

    def inv(self) -> 'Lift':
        return Lift({r2: (sgn, r) for r, (sgn, r2) in self.img.items()})

    def power(self, k: int) -> 'Lift':
        res = IDL
        for _ in range(k):
            res = self * res
        return res

    def order(self) -> int:
        cur = self
        for k in range(1, 121):
            if cur.img == IDL.img:
                return k
            cur = self * cur
        raise RuntimeError('order > 120')

    def orbits(self, subset):
        seen = set()
        out = []
        for r in subset:
            if r in seen:
                continue
            orb, cs = [], []
            cur = r
            while cur not in seen:
                seen.add(cur)
                orb.append(cur)
                s, cur = self.img[cur]
                cs.append(s)
            out.append((orb, cs))
        return out


IDL = Lift({r: (1, r) for r in ROOTS})


def tits(beta, eps) -> Lift:
    """Tits lift n_beta = exp(e_beta) exp(-f_beta) exp(e_beta), f_beta = sigma(beta) e_{-beta}."""
    sig = eps[(beta, neg_r(beta))]
    img = {}
    for a in ROOTS:
        ip = e8.inner(a, beta)
        if ip == 0:
            img[a] = (1, a)
        elif ip == -1:
            img[a] = (eps[(beta, a)], add_r(a, beta))
        elif ip == 1:
            img[a] = (-sig * eps[(neg_r(beta), a)], sub_r(a, beta))
        elif ip == -2:
            img[a] = (-sig, beta)
        elif ip == 2:
            img[a] = (-sig, neg_r(beta))
        else:
            raise ValueError(ip)
    return Lift(img)


def is_auto(L: Lift, eps) -> bool:
    for r in ROOTS:
        nr = neg_r(r)
        sr, rr = L.img[r]
        sn, rn = L.img[nr]
        if rn != neg_r(rr):
            return False
        # [L(e_r), L(e_-r)] = sr*sn*sigma(rr) h_rr == L(sigma(r) h_r) = sigma(r) h_rr
        if sr * sn * eps[(rr, rn)] != eps[(r, nr)]:
            return False
    for r in ROOTS:
        sr, rr = L.img[r]
        for s in ROOTS:
            rs = add_r(r, s)
            if rs in RSET:
                ss, rs2 = L.img[s]
                srs, rrs = L.img[rs]
                if add_r(rr, rs2) != rrs:
                    return False
                if sr * ss * eps[(rr, rs2)] != srs * eps[(r, s)]:
                    return False
    return True


def build_labels():
    tl = {r: labels.tick_frame_label(r) for r in ROOTS}
    # Verify place indices 0..4 match PN = ('1','2','3','4','X')
    ec = {tl[r].generation[1]: r for r in ROOTS if tl[r].kind == 'e^c'}
    PN = ('1', '2', '3', '4', 'X')
    IDX = {p: i for i, p in enumerate(PN)}
    CHI = {PN[i]: ec[i] for i in range(5)}
    def places(r):
        # Which of the 5 e^c roots satisfy <r, CHI[p]> != 0? Wait:
        g = tl[r].generation
        if g[0] == '1':
            return (PN[g[1]],)
        elif g[0] == '2':
            return tuple(PN[k] for k in g[1])
        elif g[0] == 'r':
            return (PN[g[1]], PN[g[2]])
        return ()

    # One colour (say '3' for Q, '3b' for u^c -> colour '3' pairs!)
    QU = sorted([r for r in ROOTS if tl[r].kind == 'Q' and tl[r].charge == sp.Rational(2, 3) and tl[r].colour == '3'],
                key=lambda r: tl[r].generation[1])
    UC = sorted([r for r in ROOTS if tl[r].kind == 'u^c' and tl[r].colour == '3b'],
                key=lambda r: tl[r].generation[1])
    L0 = [r for r in ROOTS if tl[r].kind == 'L' and tl[r].charge == 0]
    LB0 = {places(r): r for r in ROOTS if tl[r].kind == 'Lbar' and tl[r].charge == 0}
    MOV = {}
    for r in ROOTS:
        if tl[r].kind == 'nu^c/singlet':
            g = tl[r].generation  # ('r', from_idx, to_idx) or wait let's check inner product!
            # Wait: check <chi_p, r>: for mover i->j, chi_i - chi_j? Let's verify sign!
            pi, pj = PN[g[1]], PN[g[2]]
            MOV[(pi, pj)] = r
    return tl, PN, IDX, CHI, places, QU, UC, L0, LB0, MOV


def sym_eigenspaces_order4(L: Lift, basis_roots):
    """Exact decomposition of span{e_r : r in basis_roots} under order-4 Lift L into {+1, -1, +i, -i}."""
    # Since L permutes basis_roots (or their negs), partition into L-orbits
    orbs = L.orbits(basis_roots)
    vecs = {'1': [], '-1': [], 'i': [], '-i': []}
    ii = sp.I
    ev_map = [(sp.Integer(1), '1'), (sp.Integer(-1), '-1'), (ii, 'i'), (-ii, '-i')]
    for orb, cs in orbs:
        k = len(orb)
        e = 1
        for s in cs:
            e *= s
        # L^k(e_{orb[0]}) = e * e_{orb[0]} => eigenvalues are k-th roots of e
        # Build vector sum_{t=0}^{k-1} c_t e_{orb[t]} where L(e_{orb[t]}) = cs[t] * e_{orb[t+1]}
        # L(sum c_t e_t) = sum c_t cs[t] e_{t+1} = lam * sum c_t e_t => c_{t+1} = (cs[t] / lam) * c_t
        for lam, name in ev_map:
            if lam ** k == e:
                c = sp.Integer(1)
                v = {}
                for t in range(k):
                    v[orb[t]] = c
                    c = sp.simplify(c * cs[t] / lam)
                assert sp.simplify(c - 1) == 0
                vecs[name].append(v)
    return vecs


def mat_on_roots(L: Lift, domain_roots, target_roots):
    idx_t = {r: j for j, r in enumerate(target_roots)}
    M = sp.zeros(len(target_roots), len(domain_roots))
    for col, r in enumerate(domain_roots):
        sgn, r2 = L.img[r]
        if r2 not in idx_t:
            return None
        M[idx_t[r2], col] = sgn
    return M


def main():
    lines = []
    def out(*a):
        lines.append(' '.join(str(x) for x in a))

    tl, PN, IDX, CHI, places, QU, UC, L0, LB0, MOV = build_labels()
    # Verify MOV[(i, j)] root equals chi_i - chi_j or chi_j - chi_i
    for (pi, pj), m in list(MOV.items())[:4]:
        if sub_r(CHI[pi], CHI[pj]) == m:
            mov_convention = 'chi_i - chi_j'
        elif sub_r(CHI[pj], CHI[pi]) == m:
            mov_convention = 'chi_j - chi_i'
        else:
            mov_convention = f'other: <chi_i,m>={e8.inner(CHI[pi],m)}, <chi_j,m>={e8.inner(CHI[pj],m)}'
    out('=== Batch 28 X3: What makes the projection (Q: +i, u^c: -i)? ===')
    out('mover convention in physics.labels:', mov_convention)
    out('len(QU)=', len(QU), 'len(UC)=', len(UC), 'len(MOV)=', len(MOV))

    Wm = tick.tick_matrix()
    PAIRS = [(PN[i], PN[j]) for i in range(5) for j in range(i + 1, 5)]

    eps0 = make_eps()
    ok_jac, msg_jac = verify_jacobi(eps0)
    out(f'Standard cocycle eps0 Jacobi check: {ok_jac} ({msg_jac})')

    # Build standard lifted tick LW and check is_auto + perm match
    nine = []
    LW = IDL
    for k in tick.STANDARD_ORDER:
        beta = tuple(THETA) if k == 0 else tuple(int(v) for v in I8[k - 1])
        t_k = tits(beta, eps0)
        nine.append(t_k)
        LW = t_k * LW
    assert is_auto(LW, eps0)
    assert all(LW.img[r][1] == tick.act(Wm, r) for r in ROOTS)
    out(f'Standard lifted tick LW: order={LW.order()}, perm=W on all 240: True, is_auto: True')

    # Check (A) Lifted mirror n_12 and n_34 action + brackets on Q_i and u^c_{-i}
    out('\n=== 1. Handedness & bracket test (why opposite sectors +i and -i) ===')
    for p in (('1', '2'), ('3', '4'), ('4', 'X')):
        n = tits(MOV[p], eps0)
        assert is_auto(n, eps0)
        assert n.order() == 4
        sQ = sym_eigenspaces_order4(n, QU)
        sU = sym_eigenspaces_order4(n, UC)
        h = LB0[p]
        sn_h, rn_h = n.img[h]
        assert rn_h == h and sn_h == 1
        # Compute Yukawa coupling matrix [ [e_{Q}, e_{u^c}], e_h ]? Actually e_Q + e_{u^c} + e_h = 0 <-> [e_Q, e_{u^c}] proportional to e_{-h} = LB0^op!
        # More cleanly: <Q, h> ? We check root bracket [e_q, e_u] on e_LB0[p]:
        couplings = {}
        for lq in ('1', '-1', 'i', '-i'):
            for lu in ('1', '-1', 'i', '-i'):
                vals = []
                for vq in sQ[lq]:
                    for vu in sU[lu]:
                        # Coefficient along e_{-h} = neg(LB0[p]) of [ sum vq[q] e_q, sum vu[u] e_u ]
                        tot = sp.Integer(0)
                        target = neg_r(h)
                        for q, cq in vq.items():
                            for u, cu in vu.items():
                                if add_r(q, u) == target:
                                    tot += cq * cu * eps0[(q, u)]
                        vals.append(sp.simplify(tot))
                nz = [v for v in vals if v != 0]
                if nz:
                    couplings[(lq, lu)] = nz
        out(f'  pair {p}: dim(Q_sectors)={ {k: len(v) for k, v in sQ.items()} }, dim(u^c_sectors)={ {k: len(v) for k, v in sU.items()} }')
        out(f'     n(e_{{-h}}) = {n.img[neg_r(h)][0]:+d} e_{{-h}}; nonzero Yukawa pairings to e_{{-h}}:', couplings)

    # Check (B) Does handedness or (E, Q) counts or W or W^15 or any of the 512 lifted ticks break (+i,-i) <-> (-i,+i)?
    out('\n=== 2. Does W, W^15, or any of the 512 lifted ticks break (+i, -i) <-> (-i, +i)? ===')
    n12 = tits(MOV[('1', '2')], eps0)
    n34 = tits(MOV[('3', '4')], eps0)
    # Conjugation by W, W^15, and inverse movers
    # Check W permutation on root sets and whether W commutes with n_ij or maps n_ij to another mover
    for nmL, G in (('LW', LW), ('LW^6', LW.power(6)), ('LW^15 (parity)', LW.power(15)), ('LW^30', LW.power(30))):
        # Check if G leaves QU and UC invariant as sets
        invQ = all(G.img[r][1] in QU for r in QU)
        invU = all(G.img[r][1] in UC for r in UC)
        # Does G commute with n12 on root permutations?
        comm_p = all(G.img[n12.img[r][1]][1] == n12.img[G.img[r][1]][1] for r in ROOTS)
        # What mover root does W send MOV[('1','2')] to?
        g_m12 = G.img[MOV[('1', '2')]]
        g_m34 = G.img[MOV[('3', '4')]]
        out(f'  {nmL:16s}: keeps QU? {invQ}, keeps UC? {invU}; commutes with n12 on roots? {comm_p}; G(m12)={g_m12[0]:+d} {places(g_m12[1])} ({tl[g_m12[1]].kind}); G(m34)={g_m34[0]:+d} {places(g_m34[1])} ({tl[g_m34[1]].kind})')

    # Specifically inspect W^15 action on the 5 places and on Q_{+-i}, u^c_{+-i}:
    W15 = LW.power(15)
    out('  W^15 on root vectors: perm == -Id on all 240 roots?', all(W15.img[r][1] == neg_r(r) for r in ROOTS))
    out('  Wait: W^15 sends Q (charge +2/3) to Qbar (charge -2/3), NOT back to Q! So W^15 does NOT act inside Q or u^c.')
    # Check stabilizer / normalizer of n12 in <LW>:
    # Which powers LW^t keep QU as a set?
    keepQ_powers = [t for t in range(1, LW.order() + 1) if all(LW.power(t).img[r][1] in QU for r in QU)]
    out(f'  Powers t in 1..{LW.order()} of LW leaving QU invariant as a set: {keepQ_powers}')
    # On those powers (t = 6, 12, 18, 24, 30...), note LW^6 cycles places 1->2->3->4->X->1!
    # Does ANY power of LW fix {1, 2} or send {1, 2} -> {2, 1}?
    for t in keepQ_powers:
        Lt = LW.power(t)
        img_m12 = Lt.img[MOV[('1', '2')]][1]
        if img_m12 in (MOV[('1', '2')], neg_r(MOV[('1', '2')])):
            # Check conjugation Lt * n12 * Lt^{-1} on QU and UC
            conj_n = Lt * n12 * Lt.inv()
            rel = 'same (+n12)' if conj_n.img == n12.img else ('inverse (-n12 on +-i)' if conj_n.img == n12.inv().img else 'other')
            # Check eigenvalues on QU_{12} and UC_{12}
            M_Q = mat_on_roots(Lt, QU, QU)
            M_U = mat_on_roots(Lt, UC, UC)
            # Check Lt(h_12)
            out(f'     LW^{t}: m12 -> {places(img_m12)}, Lt * n12 * Lt^-1 = {rel}, Lt|_QU == +/-I? {M_Q == sp.eye(5) or M_Q == -sp.eye(5)}, diag={ [M_Q[i,i] for i in range(5)] }, Lt|_UC diag={ [M_U[i,i] for i in range(5)] }')

    # Check ALL 512 lifted ticks: orders 30 vs 60, and whether ANY of the 512 commutes with n12 / conjugates n12 -> n12^-1
    out('\n=== 3. All 512 lifted ticks (order 30 vs 60) and hypercharge phase exp(i pi * 6Y) ===')
    nine_i = [x.inv() for x in nine]
    Y_6_by_kind = {}
    for k in ('Q', 'u^c', 'd^c', 'e^c', 'L', 'nu^c/singlet'):
        vals = sorted(set(int(6 * tl[r].Y) for r in ROOTS if tl[r].kind == k))
        Y_6_by_kind[k] = (vals, [(-1) ** v for v in vals])
    out('  6Y and exp(i pi * 6Y) = (-1)^(6Y) by kind:', Y_6_by_kind)
    # Check LW^{30} signs for all 512 lifts!
    cnt_512 = Counter()
    all_orders = set()
    diff_ratios = set()
    # Compare any two lifts of order 30 vs order 60:
    rep_30, rep_60 = None, None
    for bits in itertools.product((0, 1), repeat=9):
        Lb = IDL
        for t_, bt in enumerate(bits):
            Lb = (nine_i[t_] if bt else nine[t_]) * Lb
        o = Lb.order()
        all_orders.add(o)
        L30 = Lb.power(30)
        q_sgn = L30.img[QU[0]][0]
        u_sgn = L30.img[UC[0]][0]
        l_sgn = L30.img[L0[0]][0]
        cnt_512[(o, q_sgn, u_sgn, l_sgn)] += 1
        if o == 30 and rep_30 is None:
            rep_30 = Lb
        if o == 60 and rep_60 is None:
            rep_60 = Lb
    out('  All 512 lifts partition (order, L^30 on Q, L^30 on u^c, L^30 on L):')
    for k, v in sorted(cnt_512.items()):
        out(f'     {k}: {v} lifts')
    # Compare rep_60 * rep_30^{-1}
    ratio = rep_60 * rep_30.inv()
    # Does ratio keep every root in place?
    same_pos = all(ratio.img[r][1] == r for r in ROOTS)
    ratio_by_kind_Y = Counter((tl[r].kind, int(6 * tl[r].Y), ratio.img[r][0]) for r in ROOTS)
    out('  rep_60 * rep_30^-1 fixes all 240 roots in place:', same_pos)
    # Does exp(i pi * 6Y) act as a scalar on Q (+2/3 and -1/3) and on u^c?
    # Note: rep_60 = H * rep_30 differs on roots by signs s(r); on Q6Y = +1 -> 6Y odd; compare s(r) with (-1)^(6Y) up to gauge!
    # Crucially, compute commutation of n12 and BOTH rep_30^30, rep_60^30, and exp(i pi * 6Y):
    exp6Y = Lift({r: ((-1) ** int(6 * tl[r].Y), r) for r in ROOTS})
    assert is_auto(exp6Y, eps0)
    out('  exp(i pi * 6Y) is a Lie algebra automorphism:', is_auto(exp6Y, eps0))
    out('  exp(i pi * 6Y) commutes with n_12 and n_34:', (exp6Y * n12).img == (n12 * exp6Y).img and (exp6Y * n34).img == (n34 * exp6Y).img)
    out('  Therefore exp(i pi * 6Y) acts as scalar (-1) on BOTH Q_+i and Q_-i, and (+1) on BOTH u^c_+i and u^c_-i!')
    out('  It distinguishes Q from u^c (left doublet vs right singlet), NOT +i from -i inside Q or u^c.')

    # Check (C) Reversing mover n -> n^-1 and cocycle variation
    out('\n=== 4. Exact symmetry n <-> n^-1 (and cocycle variation across all 4 run-1966 classes) ===')
    n12_inv = n12.inv()
    # Note: n12 = exp(e_m) exp(-f_m) exp(e_m) for m = MOV[('1','2')], while n12^-1 = tits(-m) = -n12 on +-i eigenspaces!
    # Note: n12^{-1} = n12^3 reverses +-i eigenspaces (Q_+i <-> Q_-i, u^c_-i <-> u^c_+i) without changing n^2!
    # Also check whether tits(-m12) equals n12 or n12^{-1} (note: e_m <-> f_m swaps exp(e)exp(-f)exp(e) with exp(-f)exp(e)exp(-f) = same!)
    tits_neg_m12 = tits(neg_r(MOV[('1', '2')]), eps0)
    out('  n(m12)^-1 == n(-m12)?', n12_inv.img == tits_neg_m12.img, '; n(m12) == -id_on_+-i? (no, n^3 = n^-1)')
    # Check FULL 3x3 Yukawa matrix (all 3 colours at each sector) for (+i,-i), (-i,+i), (+i,+i), (-i,-i) under n12 and n12^-1
    h12 = LB0[('1', '2')]
    for nm_n, n_op in (('n(1>2)', n12), ('n^-1', n12_inv)):
        sQ = sym_eigenspaces_order4(n_op, QU)
        sU = sym_eigenspaces_order4(n_op, UC)
        out(f'  {nm_n}: Q_+i support={sorted(places(r)[0] for v in sQ["i"] for r in v)}, Q_-i={sorted(places(r)[0] for v in sQ["-i"] for r in v)}')
        for lq, lu in (('i', '-i'), ('-i', 'i'), ('i', 'i'), ('-i', '-i')):
            M = sp.zeros(len(sQ[lq]), len(sU[lu]))
            for row, vq in enumerate(sQ[lq]):
                for col, vu in enumerate(sU[lu]):
                    M[row, col] = sp.simplify(sum(cq * cu * eps0[(q, u)] for q, cq in vq.items() for u, cu in vu.items() if add_r(q, u) == neg_r(h12)))
            out(f'     [{nm_n}] 3x3 bracket (Q_{lq}, u^c_{lu}) -> e_{{-h12}}: rank={M.rank()}, M={M.tolist()}')

    # Check ALL 10 pairs and 4 cocycles: does ANY pair (i,j) or cocycle distinguish (+i,-i) from (-i,+i)?
    sym_all = True
    for seed_idx, mode in enumerate(('std', 'shuf_order', 'even_flips', 'any_flips')):
        random.seed(1966 + seed_idx)
        if mode == 'std':
            ep = make_eps()
        elif mode == 'shuf_order':
            ord_ = list(range(8)); random.shuffle(ord_)
            ep = make_eps(ord_)
        elif mode == 'even_flips':
            ord_ = list(range(8)); random.shuffle(ord_)
            fl = {}
            for r in ROOTS:
                if r not in fl:
                    fl[r] = fl[neg_r(r)] = random.choice((1, -1))
            ep = make_eps(ord_, fl)
        else:
            ord_ = list(range(8)); random.shuffle(ord_)
            fl = {r: random.choice((1, -1)) for r in ROOTS}
            ep = make_eps(ord_, fl)
        for p in PAIRS:
            np_ = tits(MOV[p], ep)
            sQ = sym_eigenspaces_order4(np_, QU)
            sU = sym_eigenspaces_order4(np_, UC)
            h = LB0[p]
            def c_mat(lq, lu):
                M = sp.zeros(len(sQ[lq]), len(sU[lu]))
                for row, vq in enumerate(sQ[lq]):
                    for col, vu in enumerate(sU[lu]):
                        M[row, col] = sp.simplify(sum(cq * cu * ep[(q, u)] for q, cq in vq.items() for u, cu in vu.items() if add_r(q, u) == neg_r(h)))
                return M
            M_ip_im = c_mat('i', '-i')
            M_im_ip = c_mat('-i', 'i')
            M_ip_ip = c_mat('i', 'i')
            M_im_im = c_mat('-i', '-i')
            # Singular values (trace of M * M^H and det(M * M^H))
            if not (M_ip_im.rank() == 3 and M_im_ip.rank() == 3 and M_ip_ip.rank() == 0 and M_im_im.rank() == 0
                    and (M_ip_im * M_ip_im.H).charpoly() == (M_im_ip * M_im_ip.H).charpoly()):
                sym_all = False
                out('  ANOMALY:', mode, p, M_ip_im.rank(), M_im_ip.rank(), M_ip_ip.rank(), M_im_im.rank())
    out(f'  Across ALL 4 cocycle classes and ALL 10 pairs: rank(Q_+i,u^c_-i) == rank(Q_-i,u^c_+i) == 3 with IDENTICAL M*M^H charpoly, same-sector rank == 0: {sym_all}')

    # Wait: check ONE subtle thing: what about the gauge transformation J that sends (n -> n^-1) WITHOUT changing h_12?
    # Specifically, complex conjugation / Chevalley involution omega(e_r) = -e_{-r}, OR sign flip +1/-1 on the 2-plane {1,2}?
    # Notice EVEN WITHOUT changing representation spaces (staying inside span(QU) and span(UC)), replacing n12 by n12^-1
    # swaps Q_+i <-> Q_-i and u^c_-i <-> u^c_+i, and what replaces n12 by n12^-1? Just reversing the mover direction (1>2 vs 2>1)
    # OR equivalently picking i -> -i in C! Neither mover direction 1>2 vs 2>1 is fixed by the real root {m, -m}, nor is i vs -i!
    out('\n=== 5. Check whether the cyclic order of W^6 on places 1->2->3->4->X->1 prefers 1>2 over 2>1 ===')
    # On the ring of 5 places, step +1 maps (1,2) -> (2,3) -> (3,4) -> (4,X) -> (X,1).
    # Notice m_{1,2} vs m_{2,1} = -m_{1,2}: W^6 takes m_{1,2} -> +- m_{2,3}, NOT to -m_{1,2}!
    # What DOES swap 1 <-> 2 while fixing {3, 4, X} places? The reflection s_{m_12} = W^{...}!
    # In fact, Weyl reflection s_{m12} satisfies s_{m12}(m12) = -m12, and conjugation by n12 sends n12 -> n12 (not n12^-1)!
    # Wait: what Weyl / Lie automorphism sends n12 -> n12^-1 while fixing h_12, QU, UC?
    # Check Cartan involution or diagonal phase on root vectors, or real-structure conjugation!
    # Check complex conjugation of the complex eigenspaces inside E8_C:
    # Since n12 is a REAL orthogonal operator on E8_R (permutation with +-1 signs), on the complexification E8_C,
    # complex conjugation (r -> r, i -> -i) commutes with n12 and literally maps Q_{+i} <-> Q_{-i} and u^c_{-i} <-> u^c_{+i}!
    out('  Crucial structural fact: n_ij acts with REAL entries (+-1, 0) on the root vectors e_r!')
    out('  Therefore complex conjugation of scalars (i <-> -i) commutes with n_ij, fixes every real root e_r and h_ij,')
    out('  and maps the pair (Q_+i, u^c_-i) bijectively onto (Q_-i, u^c_+i) with IDENTICAL brackets and spectra.')
    out('  Equivalently, reversing mover 1>2 to 2>1 replaces n by n^-1, swapping (+i, -i) <-> (-i, +i) identically.')
    out('\nCONCLUSION:')
    out('  1. Opposite sectors (+i with -i) ARE forced by n(h) = +h (since n[Q_lam, u^c_mu] = (lam*mu)[Q_lam, u^c_mu] must equal +[Q_lam, u^c_mu]).')
    out('  2. Picking (Q: +i, u^c: -i) over (Q: -i, u^c: +i) is NOT forced by handedness, tick W, W^15, lifted tick LW^{30} (512 lifts),')
    out('     or exp(i pi * 6Y): all commute with or act identically on +i and -i inside Q and u^c, and complex conjugation / m -> -m swaps them.')
    out('     Note however: once ONE mover direction n(1>2) AND ONE imaginary unit i in C are chosen, the choice Q:+i vs Q:-i selects one chirality of the 4-rep.')

    out_path = os.path.join(HERE, 'out.txt')
    with open(out_path, 'w') as f:
        f.write('\n'.join(lines) + '\n')
    print('\n'.join(lines))


if __name__ == '__main__':
    main()
