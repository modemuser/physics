"""Part 3 one-round exploration (run 2406): a C4 at every point on a small periodic BCC net (L = 8, 128 sites).

Tests two parameter-free probes suggested by CRY-NEW-192, CRY-NEW-193, and physics.quantum.walk:
  Probe A: Link-routed C4 frames (F_i stepping along tetrahedral BCC links e_0..e_3 = screen.S2_TAU,
           with and without the BCC walk's S8 scattering) and the retarded four-link window.
  Probe B: The CRY-NEW-192/193 field step
               Phi(x, t+1) = W Phi(x, t) + sum_c ad(E_c) Phi(x - e_c, t)
           where c ranges over the 12 dictionary carriers tau_j - tau_k on space steps n_(5-j) - n_(5-k)
           mapped to e_(4-j) - e_(4-k) on the BCC net, read site-by-site via screen.arrives_as.

Kept in sims/run2406/ rather than src/python/physics/ because this is an un-tuned, one-round exploration.
"""
from __future__ import annotations

from collections import Counter, defaultdict
from fractions import Fraction
from typing import Any

from physics import e8, particles as PA
from physics.machine import tick
from physics.nuclei import seesaws as S
from physics.modem import screen
from physics.particles import feynman
from physics.spacetime import dictionary as D

L = 8
LINKS = screen.S2_TAU  # ((1,1,1), (1,-1,-1), (-1,1,-1), (-1,-1,1))
ROOTS = [tuple(r) for r in e8.ROOTS]
ROOT_INDEX = e8.INDEX
W_MAT = tick.tick_matrix()
C4_MAT = tick.turn_of_four()
ETA = feynman.tick_signs(30)


def wrap(pt: tuple[int, int, int]) -> tuple[int, int, int]:
    return (pt[0] % L, pt[1] % L, pt[2] % L)


def add_pt(a: tuple[int, int, int], b: tuple[int, int, int]) -> tuple[int, int, int]:
    return wrap((a[0] + b[0], a[1] + b[1], a[2] + b[2]))


def sub_pt(a: tuple[int, int, int], b: tuple[int, int, int]) -> tuple[int, int, int]:
    return wrap((a[0] - b[0], a[1] - b[1], a[2] - b[2]))


def bcc_sites() -> list[tuple[int, int, int]]:
    return [
        (x, y, z)
        for x in range(L)
        for y in range(L)
        for z in range(L)
        if (x % 2 == y % 2) and (y % 2 == z % 2)
    ]


def v_add(a: tuple[Fraction, ...], b: tuple[Fraction, ...], scale: Fraction = Fraction(1)) -> tuple[Fraction, ...]:
    return tuple(x + scale * y for x, y in zip(a, b))


def v_zero() -> tuple[Fraction, ...]:
    return (Fraction(0),) * 8


def g_bit_t(v: tuple[Fraction, ...], t: int) -> Fraction:
    w_t = tick._powers(tick.STANDARD_ORDER)[t % tick.DAY]
    wx = [sum((Fraction(int(w_t[i, j])) * v[j] for j in range(8)), Fraction(0)) for i in range(8)]
    res = screen._dot_theta(wx)
    return Fraction(res)


def sample_roots() -> list[tuple[str, tuple[int, ...]]]:
    sl = S.all_slots()
    # At-rest deuteron (-6,-6,-6,-6) and moving deuteron (-6,-3,-4,-5)
    d_rest = next(S.place(k, l) for k, l in S.deuterons() if screen.over_four_frames(S.place(k, l))["at_rest"])
    d_move = next(S.place(k, l) for k, l in S.deuterons() if not screen.over_four_frames(S.place(k, l))["at_rest"])
    # Forward-18 hydrogen (one root, day=body, sum < 0)
    h_fwd = next(
        S._plus(S.proton(k), S.electron(l))
        for k in sl for l in sl
        if len(k & l) == 1
        and screen.over_four_frames(S._plus(S.proton(k), S.electron(l)))["form"] == "body"
        and sum(screen.over_four_frames(S._plus(S.proton(k), S.electron(l)))["links"]) < 0
    )
    # Lonely roots: bare proton (1-frame null/light), L neutrino, d^c quark, chronon (-e^c = e)
    p_root = S.proton(sl[0])
    nu_root = S.neutrino(sl[0])
    dc_root = PA.of("d^c")[0].root
    e_root = S.electron(sl[0])
    return [
        ("deuteron_rest", d_rest),
        ("deuteron_move", d_move),
        ("hydrogen_fwd", h_fwd),
        ("proton", p_root),
        ("neutrino_Lbar", nu_root),
        ("quark_dc", dc_root),
        ("electron", e_root),
    ]


# ---- Probe A: Link-routed C4 frames & walk scattering on BCC net ---------------------------------

def probe_a() -> None:
    print("=== PROBE A: Link-routed C4 frames on periodic BCC net (L=8, 128 sites) ===")
    samples = sample_roots()

    # A1: Retarded window from local W-ticking source at origin
    print("\n-- A1: Local Phi(0,t)=W^t v0, retarded window V_ret(x,t) = (g_t(C4^i Phi(x-e_i,t))) --")
    for label, v0 in samples:
        # Nonzero sites are strictly x in LINKS (single link active at each neighbour!)
        forms = Counter()
        for t in range(tick.DAY):
            for link_idx in range(4):
                m = [Fraction(0)] * 4
                vt = tuple(Fraction(x) for x in e8.act(tick._powers(tick.STANDARD_ORDER)[t], v0))
                ci = vt
                for _ in range(link_idx):
                    ci = tuple(Fraction(x) for x in e8.act(C4_MAT, tuple(int(z) for z in ci)))
                m[link_idx] = g_bit_t(ci, t)
                forms[screen._link_form(m)[0]] += 1
        print(f"  {label:15s}: 4 neighbours x 30 ticks = {dict(forms)}")

    # A2: Link-routed frames F_i(x, t+1) = W F_i(x - e_i, t), with S8/4-link scattering J/2 - I
    # On 4 forward links, the symmetric orthogonal scatterer is S4 = J/2 - I_4 (eigenvalues +1, -1,-1,-1).
    print("\n-- A2: Four C4 frames routed along e_0..e_3 with S4 = J/2 - I4 scattering at each site (T=1..4) --")
    origin = (0, 0, 0)
    for label, v0 in samples[:4]:
        # State: dict[site, list of 4 E8 vectors]
        gens = tick.generations(v0)
        state: dict[tuple[int, int, int], list[tuple[Fraction, ...]]] = {
            origin: [tuple(Fraction(x) for x in g) for g in gens]
        }
        print(f"  [{label}] init(0,0,0) day_form={screen.arrives_as(v0)['form']}")
        for step in range(1, 5):
            # 1. Hop each frame i along e_i and tick by W
            hopped: dict[tuple[int, int, int], list[tuple[Fraction, ...]]] = defaultdict(
                lambda: [v_zero(), v_zero(), v_zero(), v_zero()]
            )
            for pt, vecs in state.items():
                for i in range(4):
                    if any(vecs[i]):
                        nxt = add_pt(pt, LINKS[i])
                        w_vec = tuple(
                            sum((Fraction(int(W_MAT[r, c])) * vecs[i][c] for c in range(8)), Fraction(0))
                            for r in range(8)
                        )
                        hopped[nxt][i] = v_add(hopped[nxt][i], w_vec)
            # 2. Scatter locally with S4 = J/2 - I_4: S4(u)_i = (sum u)/2 - u_i
            new_state: dict[tuple[int, int, int], list[tuple[Fraction, ...]]] = {}
            for pt, vecs in hopped.items():
                tot = tuple(sum((vecs[j][c] for j in range(4)), Fraction(0)) for c in range(8))
                sc = [
                    tuple(tot[c] / 2 - vecs[i][c] for c in range(8))
                    for i in range(4)
                ]
                if any(any(v) for v in sc):
                    new_state[pt] = sc
            state = new_state

            # Read each occupied site at tick t=step via g_step(F_i(x, step))
            site_forms = Counter()
            norm2_sites = 0
            for pt, vecs in state.items():
                m = tuple(g_bit_t(vecs[i], step) for i in range(4))
                site_forms[screen._link_form(m)[0]] += 1
                if any(vecs[i] != v_zero() for i in range(4)):
                    norm2_sites += 1
            # Also check day-sum of F_i at each site: (f(F_i(x)))_i
            day_forms = Counter()
            b = tick.day_vector()
            for pt, vecs in state.items():
                m_day = tuple(
                    sum((Fraction(b[c]) * int(e8.CARTAN[c, d]) * vecs[i][d] for c in range(8) for d in range(8)), Fraction(0))
                    for i in range(4)
                )
                day_forms[screen._link_form(m_day)[0]] += 1
            print(f"    step {step}: sites={len(state):3d}  tick@{step}={dict(site_forms)}  day_form={dict(day_forms)}")


# ---- Probe B: CRY-NEW-192/193 dictionary carrier field step on BCC net ---------------------------

def dictionary_carriers_on_bcc() -> list[tuple[tuple[int, ...], tuple[int, int, int]]]:
    """The 12 carriers tau_j - tau_k mapped to BCC steps e_(4-j) - e_(4-k) (from CRY-NEW-193)."""
    cars = D.carriers()
    out: list[tuple[tuple[int, ...], tuple[int, int, int]]] = []
    for (j, k), c12 in sorted(cars.items()):
        c8 = tuple(int(x.numerator) for x in c12[:8])
        assert c8 in ROOT_INDEX
        step = tuple(LINKS[4 - j][d] - LINKS[4 - k][d] for d in range(3))
        out.append((c8, step))
    return out


def ad_ec(c: tuple[int, ...], roots_c: dict[int, Fraction], cartan_c: tuple[Fraction, ...]) -> tuple[dict[int, Fraction], tuple[Fraction, ...]]:
    """Compute [E_c, X] for X = sum coeff_a E_a + sum h_i H_i."""
    new_r: dict[int, Fraction] = defaultdict(Fraction)
    new_h = [Fraction(0)] * 8
    neg_c_idx = ROOT_INDEX[tuple(-x for x in c)]
    c_idx = ROOT_INDEX[c]

    for a_idx, coeff in roots_c.items():
        if coeff == 0:
            continue
        a = ROOTS[a_idx]
        if a_idx == neg_c_idx:
            # [E_c, E_-c] = H_c (in simple-root Cartan basis, vector c)
            for i in range(8):
                new_h[i] += coeff * Fraction(c[i])
        elif e8.inner(a, c) == -1:
            b = tuple(x + y for x, y in zip(a, c))
            b_idx = ROOT_INDEX[b]
            new_r[b_idx] += coeff * Fraction(feynman.eps(c, a))

    # [E_c, H_h] = -<c, h> E_c
    if any(cartan_c):
        ch = sum((Fraction(c[i]) * int(e8.CARTAN[i, j]) * cartan_c[j] for i in range(8) for j in range(8)), Fraction(0))
        if ch != 0:
            new_r[c_idx] -= ch

    return ({k: v for k, v in new_r.items() if v != 0}, tuple(new_h))


def tick_lie(roots_c: dict[int, Fraction], cartan_c: tuple[Fraction, ...]) -> tuple[dict[int, Fraction], tuple[Fraction, ...]]:
    """Apply lifted tick S(E_a) = eta(a) E_(W a) and W(H_h) = H_(W h)."""
    new_r: dict[int, Fraction] = {}
    for a_idx, coeff in roots_c.items():
        if coeff == 0:
            continue
        wa_idx = ROOT_INDEX[e8.act(W_MAT, ROOTS[a_idx])]
        new_r[wa_idx] = new_r.get(wa_idx, Fraction(0)) + coeff * Fraction(ETA[a_idx])
    new_h = tuple(
        sum((Fraction(int(W_MAT[i, j])) * cartan_c[j] for j in range(8)), Fraction(0))
        for i in range(8)
    )
    return new_r, new_h


def lie_to_lattice(roots_c: dict[int, Fraction], cartan_c: tuple[Fraction, ...]) -> tuple[Fraction, ...]:
    """Sum active root vectors weighted by coefficients, plus Cartan vector."""
    v = list(cartan_c)
    for a_idx, coeff in roots_c.items():
        r = ROOTS[a_idx]
        for i in range(8):
            v[i] += coeff * Fraction(r[i])
    return tuple(v)


def probe_b() -> None:
    print("\n=== PROBE B: Dictionary carrier field step Phi(x,t+1) = W Phi(x,t) + sum_c ad(E_c) Phi(x - e_c, t) ===")
    car_steps = dictionary_carriers_on_bcc()
    origin = (0, 0, 0)
    samples = sample_roots()

    for label, r0 in samples:
        # Initialize Phi(0, 0) = E_{r0}
        state: dict[tuple[int, int, int], tuple[dict[int, Fraction], tuple[Fraction, ...]]] = {
            origin: ({ROOT_INDEX[r0]: Fraction(1)}, v_zero())
        }
        print(f"\n  [{label}] start root: 1-frame={screen.arrives_as(r0, frames=1)['form']}, "
              f"day={screen.arrives_as(r0)['form']}, ticks={screen.arrives_as(r0, frames='ticks')['ticks']}")

        for step in range(1, 4):
            nxt_state: dict[tuple[int, int, int], tuple[dict[int, Fraction], list[Fraction]]] = defaultdict(
                lambda: (defaultdict(Fraction), [Fraction(0)] * 8)
            )
            for pt, (rc, hc) in state.items():
                # Local W term at pt
                w_r, w_h = tick_lie(rc, hc)
                dr, dh = nxt_state[pt]
                for idx, val in w_r.items():
                    dr[idx] += val
                for i in range(8):
                    dh[i] += w_h[i]

                # Carrier hops from pt -> pt + e_c
                for c8, e_step in car_steps:
                    ad_r, ad_h = ad_ec(c8, rc, hc)
                    if not ad_r and not any(ad_h):
                        continue
                    dst = add_pt(pt, e_step)
                    dr2, dh2 = nxt_state[dst]
                    for idx, val in ad_r.items():
                        dr2[idx] += val
                    for i in range(8):
                        dh2[i] += ad_h[i]

            state = {
                pt: ({k: v for k, v in dr.items() if v != 0}, tuple(dh))
                for pt, (dr, dh) in nxt_state.items()
                if any(v != 0 for v in dr.values()) or any(dh)
            }

            f1_cnt = Counter()
            f4_cnt = Counter()
            ft_cnt = Counter()
            nz_lat = 0
            origin_info = None
            nbr_sample = []
            for pt, (rc, hc) in state.items():
                v = lie_to_lattice(rc, hc)
                if any(v):
                    nz_lat += 1
                f1 = screen.arrives_as(v, frames=1)["form"]
                f4 = screen.arrives_as(v, frames=4)["form"]
                ft = screen.arrives_as(v, frames="ticks")["form"]
                f1_cnt[f1] += 1
                f4_cnt[f4] += 1
                ft_cnt[ft] += 1
                if pt == origin:
                    origin_info = (f1, f4, ft, len(rc))
                elif len(nbr_sample) < 3 and any(v):
                    nbr_sample.append((pt, f1, f4, ft, len(rc)))
            print(f"    step {step}: occupied={len(state):3d} (nz_lat={nz_lat:3d})  "
                  f"1-frame={dict(f1_cnt)}  day={dict(f4_cnt)}  ticks={dict(ft_cnt)}")
            print(f"      origin={origin_info}  sample_nbrs={nbr_sample}")


def main() -> None:
    probe_a()
    probe_b()


if __name__ == "__main__":
    main()
