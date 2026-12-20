"""One spin law on E8's gauge roots gives the W's share in the photon's screening and the gluons' 11 (run 2539)."""
from __future__ import annotations

from fractions import Fraction

from physics.observer import dictionary
from physics import config
from physics.modem.translation import screening as SC


def test_the_w_is_two_roots_of_charge_one_and_the_force_roots_hold_ten_fifths() -> None:
    """Sum of Q^2 over E8's force roots: W 2, gluon 0, X 34/3; all 40/3 = 10 x 4/3, the adjoint of SU(5) against its 5."""
    t = {k: SC.gauge_root_trace(dictionary.kind_of_name(k), SC.photon_charge) for k in ("W", "gluon", "X")}
    assert t == {"W": 2, "gluon": 0, "X": Fraction(34, 3)}, t
    assert sum(t.values()) == Fraction(40, 3)


def test_one_spin_law_gives_the_ws_minus_twenty_one_quarters_and_its_matching() -> None:
    """c(s) = -(-1)^(2s)((2s)^2 - 1/3): 2/3 a Weyl fermion, 1/3 a complex scalar, -11/3 a gauge root. The W's two roots
    and the one Goldstone they eat: -22/3 + 1/3 = -7, in a Dirac pair's 4/3: -21/4; matching (1/12) x 2 = 1/6."""
    assert [SC.spin_weight(n) for n in (0, 1, 2)] == [Fraction(1, 3), Fraction(2, 3), Fraction(-11, 3)]
    assert SC.w_weight() == Fraction(-21, 4)
    assert SC.w_matching() == Fraction(1, 6)


def test_the_same_law_on_the_gluon_roots_gives_eleven() -> None:
    """Sum over the gluon roots of T3c^2 = 3 (the adjoint's Casimir against the 3's 1/2): b0 = 11 - (2/3) n_f, which
    strong_inverse_coupling now takes from the roots."""
    assert SC.gauge_root_trace(dictionary.kind_of_name("gluon"), SC.colour_t3) == 3
    assert [SC.strong_b0_from_roots(nf) for nf in (0, 5, 6)] == [11, Fraction(23, 3), 7]
    assert config.get("spin_screening_law") == (Fraction(1, 3), Fraction(1, 12))
    import inspect
    assert "11 *" not in inspect.getsource(SC.strong_inverse_coupling)


def main() -> int:
    for name, fn in list(globals().items()):
        if name.startswith("test_") and callable(fn):
            fn()
            print("ok", name, flush=True)
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
