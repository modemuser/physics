"""Tests for physics.quantum.exchange: two-walker exchange phase from hop8 vs V_L/W16 (run 2278).

Run: .venv/bin/python -m physics.tests.quantum.test_exchange
"""
from __future__ import annotations

from physics.quantum import exchange

SLOW: list[str] = []


def test_half_turn_exchange_hop_vs_full() -> None:
    res = exchange.half_turn_exchange_audit()
    for err in res["comm_errs"].values():
        assert float(err) < 1e-13
    h = res["hop8"]
    assert h["R4_sign_vs_I"] == "-1"
    assert abs(float(h["same_state_U_half_min"]) + 1.0) < 1e-12
    assert abs(float(h["same_state_U_half_max"]) + 1.0) < 1e-12
    assert h["E_y_minus1_count"] == 36 and h["E_y_plus1_count"] == 28

    for key in ("V_L", "W16"):
        d = res[key]
        assert d["R4_sign_vs_I"] == "+1"
        assert abs(float(d["same_state_U_half_min"]) - 1.0) < 1e-12
        assert abs(float(d["same_state_U_half_max"]) - 1.0) < 1e-12


def test_real_space_fourier_reconstruction() -> None:
    rl = exchange.real_space_loop_audit()
    assert rl["fourier_recon_err_hop8"] < 1e-13
    assert rl["fourier_recon_err_vl"] < 1e-13


def run() -> None:
    for name, fn in list(globals().items()):
        if name.startswith("test_") and callable(fn):
            fn()
            print("ok", name)


if __name__ == "__main__":
    run()
