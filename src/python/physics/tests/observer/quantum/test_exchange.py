"""Tests for physics.observer.quantum.exchange: two-walker exchange phase from hop8 vs V_L/W16 (run 2278).

Run: .venv/bin/python -m physics.tests.observer.quantum.test_exchange
"""
from __future__ import annotations

from physics.observer.quantum import exchange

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


def test_CRY_NEW_36_a_loop_in_momentum_turns_the_hops_band_by_minus_one() -> None:
    """Target: a spin-1/2 carried once round a loop picks up -1 (the spinor sign of a full turn). Carried round the
    circle |q| = 0.2 in the (q_x, q_z) plane (run 2278, CRY-NEW-36), the hop's positive-frequency band (hop8, without
    S8) returns as -I_4, every phase a half turn; the full tick V_L does not (phases 0 and about +-0.997 pi)."""
    res = exchange.momentum_berry_holonomy()
    hop = res["hop8_pos_freq"]
    assert hop["band_dim"] == 4
    assert all(abs(abs(ph) - 1.0) < 1e-6 for ph in hop["holonomy_eigenphases_over_pi"]), hop
    vl = res["V_L_pos_freq"]
    assert vl["band_dim"] == 3
    assert any(abs(ph) < 1e-6 for ph in vl["holonomy_eigenphases_over_pi"]), vl
    assert res["V_L_omega_branch"]["band_dim"] == 1


def run() -> None:
    for name, fn in list(globals().items()):
        if name.startswith("test_") and callable(fn):
            fn()
            print("ok", name)


if __name__ == "__main__":
    run()
