"""Pin and sweep (run 2393): the allow-list in a window, the nuclei from curves, the window of a setting."""
from __future__ import annotations

from physics.observer.nuclei import sweep as W
from physics.machine.tick import DAY


def test_the_allow_list_in_a_window() -> None:
    assert [n for n, _ in W.allowed(0.24, 0.26, 4)] == ["1/4"]
    names = [n for n, _ in W.allowed(9.2661, 9.3954, 10)]
    assert names == ["65/7", "93/10", "28/3", "75/8"]          # the alpha_s window of run 2392: four, not one
    assert W.allowed(0.5, 0.5, 2, forms=[("half", 0.5)]) == [("1/2", 0.5), ("half", 0.5)]
    assert W.density(0, 1, 3) == 5                             # 0, 1/3, 1/2, 2/3, 1


def test_the_nuclei_read_the_curves_at_x() -> None:
    """with curves gain = x and <1/r> = 1, kappa = 1, light = 0: each nucleus is its own x = pull w/kappa"""
    rows = {A: [(x / 10, x / 10, 1.0) for x in range(0, 21)] for A in (2, 3, 4)}
    c = W.Curves.from_rows(rows)
    out = W.nuclei(c, 1 / 40, 0.25, 1.0, 0.0)
    assert abs(out["d"] - W.pull(0.25, 54.0) / 40) < 1e-12 and abs(out["t"] - W.pull(0.25, 30.524) / 40) < 1e-12
    assert abs(W.nuclei(c, 1 / 40, 0.25, 1.0, 0.1)["He-3"] - (out["t"] - 0.1)) < 1e-12
    assert W.pull(0, 99) == DAY and W.pull(1, 54) == 54


def test_the_window_of_a_setting() -> None:
    lo, hi = W.window(lambda v: 2 * v, 1.0, 0.1, 0.0, 1.0)
    assert abs(lo - 0.45) < 1e-3 and abs(hi - 0.55) < 1e-3
    assert W.chi2({"a": 2.0}, {"a": 1.0}, {"a": 0.5}) == 4.0


if __name__ == "__main__":
    for name, f in list(globals().items()):
        if name.startswith("test_") and callable(f):
            f()
            print("ok", name)
