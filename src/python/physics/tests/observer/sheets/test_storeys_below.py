"""Storeys below the holon (E0 and E1..E7, run 2540): what is born at each storey and what cannot be."""
from __future__ import annotations

import math
import sys
from fractions import Fraction

from physics import config
from physics.math import e8
from physics.observer import dictionary
from physics.observer.sheets import storeys
from physics.math.alphabet import ALEPH, BETH, DALETH, GIMEL
from physics.math.e8 import series as S
from physics.modem.modulation import tick_laws


def test_e0_cannot_hold_higher_durations_or_tick_laws() -> None:
    """E0 (the One): det = 1, |W| = 1 = aleph, 0 roots, no clocks. Thus gimel, daleth, beth and all six tick laws
    (E_k, kappa, alpha_em, alpha_W/alpha_s, alpha_G, N alpha_G^2) cannot exist at E0."""
    s0 = storeys.e0_summary()
    assert s0 == {"det": 1, "weyl": ALEPH, "roots": 0, "clocks": {}}
    assert S.positive_real_roots(0, DALETH) == 0
    assert s0["weyl"] < GIMEL < DALETH < BETH
    assert s0["clocks"] == {}
    assert s0["weyl"] < config.get("universe_combinations")


def test_e1_to_e7_alphabet_born_and_cannot_be() -> None:
    """Alphabet births on E1..E7:
    - aleph (alpha, omega): born at E2 (3/5, 2/5), E4 ((2/5, 3/5), (9/19, 10/19), (10/19, 9/19)),
      E5 (2/3, 1/3), E6 (1/3, 2/3); E3 and E7 add nothing new.
    - gimel (mu, xi colour pair): born at E1 (+-(1/3, -1/3), b3=2/3), E2 ((0, 0), b3=0),
      E3 (4 pairs, u/u^c/d/d^c), E7 (+-(1, 1), b3=2 gluons); E5 and E6 add nothing new.
    - daleth (primes of 30): 2 born at E1, 3 at E3, 5 at E4; E2, E5, E6, E7 add no prime of 30.
    - beth (120): |W(E4)| = 120 born at E4; E1..E3 have |W| < 120; E5..E7 add no new 120."""
    ab = storeys.storey_alphabet_born()
    sh = storeys.storey_shares_born()["side_shares"]
    assert sh[2] == {(Fraction(3, 5), Fraction(2, 5))}
    assert sh[3] == set()
    assert sh[4] == {(Fraction(2, 5), Fraction(3, 5)), (Fraction(9, 19), Fraction(10, 19)), (Fraction(10, 19), Fraction(9, 19))}
    assert sh[5] == {(Fraction(2, 3), Fraction(1, 3))}
    assert sh[6] == {(Fraction(1, 3), Fraction(2, 3))}
    assert sh[7] == set()

    hp = ab["hour_pair"]
    assert hp[1] == {(Fraction(-1, 3), Fraction(1, 3)), (Fraction(1, 3), Fraction(-1, 3))}
    assert hp[2] == {(Fraction(0), Fraction(0))}
    assert len(hp[3]) == 4
    assert hp[5] == set() and hp[6] == set()
    assert hp[7] == {(Fraction(-1), Fraction(-1)), (Fraction(1), Fraction(1))}

    b3 = ab["b3"]
    assert b3[1] == {Fraction(2, 3)} and b3[2] == {Fraction(0)} and b3[7] == {Fraction(2)}
    assert b3[3] == b3[4] == b3[5] == b3[6] == set()

    assert ab["daleth_primes_born"] == {1: {2}, 2: set(), 3: {3}, 4: {5}, 5: set(), 6: set(), 7: set(), 8: set()}
    assert ab["weyl_orders"][1] == 2 and ab["weyl_orders"][2] == 4 and ab["weyl_orders"][3] == 12
    assert ab["weyl_orders"][4] == BETH
    assert all(ab["weyl_orders"][n] < BETH for n in (1, 2, 3))
    assert all(S.coxeter_order(n) != DALETH for n in range(1, 8))


def test_e1_to_e7_shares_born_and_empty_storeys() -> None:
    """Signed shares born on E1..E7 (empty sets where nothing new enters):
    - u: E2 {-1/5}, E4 {-1/19, 1/19, 1/5}, E5 {-1/3}, E6 {1/3}; E3, E7 empty.
    - N = E_o/E_e: E2 {3/2}, E4 {2/3, 9/10, 10/9}, E5 {2}, E6 {1/2}; E3, E7 empty.
    - 4 sigma_e sigma_o (the side shares' product): E2 {24/25}, E4 {360/361}; E3, E6, E7 empty.
    - 1/T ratio E_o/E_e: E2 {3/2}, E4 {2/3, 9/10, 10/9}, E5 {2}, E6 {1/2}; E3, E7 empty.
    - psi = 2 omega: E2 {4/5}, E4 {18/19, 20/19, 6/5}, E5 {2/3}, E6 {4/3}; E3, E7 empty.
    - chi sides (E_e, E_o): E2 {(6,9)}, E3 {(6,6)}, E4 {(3,3),(9,6),(9,10),(10,9)}, E5 {(5,10)}, E6 {(10,5)}, E7 {(10,10)}."""
    sh = storeys.storey_shares_born()
    assert sh["u"] == {
        1: {Fraction(0)}, 2: {Fraction(-1, 5)}, 3: set(),
        4: {Fraction(-1, 19), Fraction(1, 19), Fraction(1, 5)},
        5: {Fraction(-1, 3)}, 6: {Fraction(1, 3)}, 7: set(), 8: set(),
    }
    assert sh["N"] == {
        1: {Fraction(1)}, 2: {Fraction(3, 2)}, 3: set(),
        4: {Fraction(2, 3), Fraction(9, 10), Fraction(10, 9)},
        5: {Fraction(2)}, 6: {Fraction(1, 2)}, 7: set(), 8: set(),
    }
    assert sh["four_sigma_e_sigma_o"] == {
        1: {Fraction(1)}, 2: {Fraction(24, 25)}, 3: set(),
        4: {Fraction(360, 361)}, 5: {Fraction(8, 9)}, 6: set(), 7: set(), 8: set(),
    }
    assert sh["psi"] == {
        1: {Fraction(1)}, 2: {Fraction(4, 5)}, 3: set(),
        4: {Fraction(18, 19), Fraction(20, 19), Fraction(6, 5)},
        5: {Fraction(2, 3)}, 6: {Fraction(4, 3)}, 7: set(), 8: set(),
    }
    assert sh["sides"] == {
        1: {(7, 7)}, 2: {(6, 9)}, 3: {(6, 6)},
        4: {(3, 3), (9, 6), (9, 10), (10, 9)},
        5: {(5, 10)}, 6: {(10, 5)}, 7: {(10, 10)}, 8: {(15, 15)},
    }
    assert sh["B"] == {1: {14}, 2: {15}, 3: {12}, 4: {6, 19}, 5: set(), 6: set(), 7: {20}, 8: {DALETH}}


def test_e1_to_e7_concepts_born_and_cannot_be() -> None:
    """Concepts below the holon (E1..E7):
    - light cannot be on E1..E7 (|u| <= 1/3 < 1, positive-definite form).
    - gravity and area cannot be on E1..E7 (positive-definite Cartan form (n, 0, 0), det > 0).
    - distance: |u| swing per tick born at E1 (0), E2 (1/5), E4 (1/19), E5 (1/3); E3, E6, E7 empty.
    - velocity: E6 brings +1/3 (mirror of E5); E3, E7 empty.
    - energy empty at E5, E6; momentum empty at E3, E7; mass empty at E6; temperature empty at E3, E7.
    - entropy: day bit-count Q born at E1 (14), E2 (15), E3 (12), E4 (6, 16), E7 (20); E5 brings side-share entropy
      h(1/3) = ln 3 - (2/3) ln 2; E6 adds nothing new."""
    chk = storeys.e1_to_e7_cannot_be_checks()
    for n in range(1, 8):
        assert chk[n]["inertia"] == (n, 0, 0)
        assert chk[n]["det"] > 0
        assert chk[n]["max_abs_u"] <= Fraction(1, 3) < 1
        assert chk[n]["has_light"] is False
        assert chk[n]["has_gravity_or_area"] is False

    sh = storeys.storey_shares_born()
    assert sh["abs_u"] == {1: {Fraction(0)}, 2: {Fraction(1, 5)}, 3: set(), 4: {Fraction(1, 19)}, 5: {Fraction(1, 3)}, 6: set(), 7: set(), 8: set()}
    assert sh["p"] == {1: {0}, 2: {-3}, 3: set(), 4: {-1, 1, 3}, 5: {-5}, 6: {5}, 7: set(), 8: set()}
    assert sh["m2"] == {1: {196}, 2: {216}, 3: {144}, 4: {36, 360}, 5: {200}, 6: set(), 7: {400}, 8: {900}}
    assert sh["Q_day"] == {1: {14}, 2: {15}, 3: {12}, 4: {6, 16}, 5: set(), 6: set(), 7: {20}, 8: {DALETH}}
    assert sh["ways"][1] == {math.comb(DALETH, 14)}
    assert sh["ways"][2] == {math.comb(DALETH, 15)}
    assert sh["ways"][3] == {math.comb(DALETH, 12)}
    assert sh["ways"][4] == {math.comb(DALETH, 6)}  # comb(30, 16) == comb(30, 14) already in E1!
    assert sh["ways"][5] == set() and sh["ways"][6] == set()
    assert sh["ways"][7] == {math.comb(DALETH, 20)}
    # Side-share entropy min(E_e, E_o)/B: E5 introduces 1/3, E6 mirrors to 1/3 (already seen)
    assert sh["min_share"] == {
        1: {Fraction(1, 2)}, 2: {Fraction(2, 5)}, 3: set(),
        4: {Fraction(9, 19)}, 5: {Fraction(1, 3)}, 6: set(), 7: set(), 8: set(),
    }


def test_e1_to_e7_tick_laws_and_couplings() -> None:
    """Tick laws and couplings on E1..E7:
    - E_k and kappa cannot exist on E1..E7 (coxeter_order < daleth = 30).
    - c cannot exist on E1..E7 (|u| <= 1/3 < 1, positive-definite form).
    - k_B: E1 has 1/T = 0 only; E2 brings first finite 1/T = ln(3/2) with k_B = 1; E3..E7 add no new rate.
    - alpha_em and alpha: cannot exist on E1..E3 (|W| < beth = 120); born at E4 (1/120, 1/125, 3/361) and E5 (1/135);
      E6, E7 empty.
    - alpha_W, alpha_s: cannot exist on E1, E2; E3 brings clock 3 (alpha_s/alpha_W = 3); E4 brings gimel = 10
      (alpha_s = 1/10, put in); E5, E6 empty; E7 brings gluons (b3 = 2) while W waits for E8.
    - alpha_G and G: cannot exist on E1..E3 (|W| < beth); E4 brings beth = 120 (alpha_G = 2^-120/120, put in);
      E5 brings 2^-120/135 in alpha_G; E6, E7 empty.
    - N alpha_G^2: cannot exist on E1..E4 (|W| < 16 beth = 1920); E6, E7 empty.
    - sin^2 theta_W: cannot exist on E1 (T3 = 0 on d, d^c); exact Tr(T3^2)/Tr(Q^2) on E2..E7 is
      9/40, 3/20, 9/34 (NOT 3/8 on E4!), 9/40, 3/10, 27/92, with 0 complete 15-root families on E1..E7 (50 and 3/8 at E8)."""
    cp = storeys.storey_couplings_summary()
    for n in range(1, 8):
        assert S.coxeter_order(n) < DALETH
        assert cp[n]["complete_families"] == 0
    assert cp[8]["complete_families"] == 50

    assert cp[1]["tr_t3_sq"] == 0 and cp[1]["weak_mixing_trace"] is None
    assert cp[2]["weak_mixing_trace"] == Fraction(9, 40)
    assert cp[3]["weak_mixing_trace"] == Fraction(3, 20)
    assert cp[4]["weak_mixing_trace"] == Fraction(9, 34)
    assert cp[4]["weak_mixing_trace"] != Fraction(3, 8)
    assert cp[5]["weak_mixing_trace"] == Fraction(9, 40)
    assert cp[6]["weak_mixing_trace"] == Fraction(3, 10)
    assert cp[7]["weak_mixing_trace"] == Fraction(27, 92)
    assert cp[8]["weak_mixing_trace"] == Fraction(3, 8)

    assert cp[4]["alpha_em_born"] == {Fraction(1, BETH), Fraction(1, 125), Fraction(3, 361)}
    for n in range(1, 9):                                                   # the package's, for the sheets
        for key in ("alpha_em_born", "weak_mixing_trace"):
            v = cp[n][key]
            assert storeys.coupling(key, n) == (sorted(v) if isinstance(v, (set, frozenset)) else [] if v is None else [v]), (n, key)
    assert cp[5]["alpha_em_born"] == {Fraction(1, 135)}
    assert cp[6]["alpha_em_born"] == set() and cp[7]["alpha_em_born"] == set()
    assert cp[4]["grav_born"] == {Fraction(1, BETH) / (2 ** config.get("gravity_halvings")),
                                   Fraction(1, 125) / (2 ** config.get("gravity_halvings")),
                                   Fraction(3, 361) / (2 ** config.get("gravity_halvings"))}
    assert cp[5]["grav_born"] == {Fraction(1, 135) / (2 ** config.get("gravity_halvings"))}
    assert tick_laws.strong_coupling() == Fraction(1, GIMEL)
    assert cp[4]["has_beth"] is True and cp[3]["has_beth"] is False
    assert cp[4]["has_universe_count"] is False and cp[5]["has_universe_count"] is True
    k_b = float(config.get("k_B"))
    assert k_b == 1.0
    sh_n = storeys.storey_shares_born()["N"]
    assert sh_n[1] == {Fraction(1)} and math.log(float(next(iter(sh_n[1])))) == 0.0
    assert sh_n[2] == {Fraction(3, 2)} and math.isclose(k_b * math.log(float(next(iter(sh_n[2])))), math.log(3 / 2), rel_tol=1e-12)


def main() -> int:
    for k, t in list(globals().items()):
        if k.startswith("test_"):
            t()
            print("ok", k, flush=True)
    return 0


if __name__ == "__main__":
    sys.exit(main())
