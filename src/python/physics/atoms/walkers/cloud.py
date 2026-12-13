"""The atom's shape from signed walkers: a cloud of electron positions in 3D.

The walkers of `physics.atoms.walkers.signed` carry every electron's place on the four-link net; no wavefunction is stored. Where
they sit is the atom, read in two ways:

  mixed:  the walkers themselves, sampled after each resampling. Guided walkers are distributed as psi_T psi, the
          guide (put in) times the true state, so this leans toward the guess.
  pure:   forward walking. Each recorded walker is weighted by the number of its descendants `forward_steps` later;
          the weighted cloud is distributed as |psi|^2, the true state (within the fixed nodes of the guide).

Positions are in links with the nucleus at the origin; one Bohr radius is 1/alpha links (Z = 1 units, as in run 2264).
Electrons are ranked by distance within each walker (rank 0 nearest), which is how shells are told apart.
"""
from __future__ import annotations

from dataclasses import dataclass
import json
import math
from pathlib import Path
from typing import Any

import numpy as np
from numpy.typing import NDArray

from physics.atoms.walkers import signed as manybody


@dataclass
class Cloud:
    state: str
    Z: int
    alpha: float
    L: int
    n_e: int
    points: NDArray[np.int64]  # (n_rec, n_e, 3) links, nucleus at origin
    w_pure: NDArray[np.float64]  # (n_rec,) descendants after forward walking
    energy_ry: float
    se_ry: float
    forward_time_ry: float


def walker_cloud(
    L: int,
    Z: int,
    alpha: float,
    state: str,
    n_e: int,
    n_walkers: int = 1600,
    t_burn_ry: float = 2.5,
    t_meas_ry: float = 8.0,
    n_blocks: int = 16,
    substeps_per_block: int = 8,
    record_every: int = 2,
    forward_steps: int = 24,
    seed: int = 7,
) -> Cloud:
    """Run the signed walkers and record their electron positions, with forward-walking weights."""
    live: list[list[Any]] = []  # [positions, tag, age]
    pts: list[NDArray[np.int64]] = []
    wts: list[NDArray[np.float64]] = []

    def rec(step: int, n_burn: int, n_steps: int, pos: NDArray[np.int64], sel: NDArray[np.int64]) -> None:
        for s in live:
            s[1] = s[1][sel]
            s[2] += 1
        for s in [s for s in live if s[2] >= forward_steps]:
            pts.append(s[0])
            wts.append(np.bincount(s[1], minlength=len(sel)).astype(np.float64))
        live[:] = [s for s in live if s[2] < forward_steps]
        if step >= n_burn and (step - n_burn) % record_every == 0 and step + forward_steps < n_steps:
            live.append([manybody._wrap_coords(pos, L).copy(), np.arange(len(sel)), 0])  # pyright: ignore[reportPrivateUsage]

    res = manybody.run_ct_gfmc_walkers(
        L, Z, alpha, state, n_e=n_e, n_walkers=n_walkers, t_burn_ry=t_burn_ry, t_meas_ry=t_meas_ry,
        n_blocks=n_blocks, substeps_per_block=substeps_per_block, seed=seed, recorder=rec,
    )
    n_meas = n_blocks * substeps_per_block
    t_step_ry = t_meas_ry / float(n_meas)
    return Cloud(
        state=state, Z=Z, alpha=alpha, L=L, n_e=n_e,
        points=np.concatenate(pts, axis=0), w_pure=np.concatenate(wts),
        energy_ry=float(res["E_Ry"]), se_ry=float(res["se_Ry"]),
        forward_time_ry=forward_steps * t_step_ry,
    )


def ranked_radii_bohr(c: Cloud) -> NDArray[np.float64]:
    """(n_rec, n_e) electron distances from the nucleus in Bohr radii, sorted within each walker."""
    r = np.sqrt((c.points.astype(np.float64) ** 2).sum(-1)) * c.alpha
    return np.sort(r, axis=1)


def radial_profile(c: Cloud, r_max: float = 12.0, bins: int = 48, pure: bool = True) -> dict[str, list[float]]:
    """D(r) = 4 pi r^2 rho(r) of all electrons (normalised to n_e), in Bohr radii, mixed or pure."""
    r = np.sqrt((c.points.astype(np.float64) ** 2).sum(-1)) * c.alpha  # (n_rec, n_e)
    w = np.repeat((c.w_pure if pure else np.ones(len(c.w_pure)))[:, None], c.n_e, axis=1)
    h, edges = np.histogram(r.ravel(), bins=bins, range=(0.0, r_max), weights=w.ravel())
    dr = edges[1] - edges[0]
    h = h / (w.sum() / c.n_e) / dr
    return {"r": [float(x) for x in 0.5 * (edges[1:] + edges[:-1])], "D": [float(x) for x in h]}


def effective_samples(c: Cloud) -> float:
    """Kish effective sample size of the forward-walking weights (how much of the cloud the pure view really uses)."""
    w = c.w_pure
    return float(w.sum() ** 2 / max((w * w).sum(), 1e-300))


def export_points(c: Cloud, n_show: int = 40000, seed: int = 1) -> dict[str, Any]:
    """Equal-weight samples for a viewer: mixed (uniform) and pure (drawn by forward-walking weight), in Bohr radii,
    with each electron's rank by distance. Coordinates are lattice sites times alpha (no smoothing here)."""
    rng = np.random.default_rng(seed)
    n = len(c.w_pure)
    out: dict[str, Any] = {
        "state": c.state, "Z": c.Z, "alpha": c.alpha, "L": c.L, "n_e": c.n_e,
        "energy_ry": c.energy_ry, "se_ry": c.se_ry, "link_bohr": c.alpha,
        "forward_time_ry": c.forward_time_ry, "n_recorded": n, "ess_pure": effective_samples(c),
    }
    order = np.argsort(np.sqrt((c.points.astype(np.float64) ** 2).sum(-1)), axis=1)
    for name, p in (("mixed", None), ("pure", c.w_pure / c.w_pure.sum())):
        idx = rng.choice(n, size=max(1, n_show // c.n_e), replace=True, p=p)
        flat: list[int] = []
        for i in idx:
            for rank, e in enumerate(order[i]):
                x, y, z = (int(v) for v in c.points[i, e])
                flat.extend((x, y, z, rank))
        out[name] = flat
    out["radial_pure"] = radial_profile(c, pure=True)
    out["radial_mixed"] = radial_profile(c, pure=False)
    return out


def write_json(clouds: list[dict[str, Any]], path: Path) -> Path:
    """Write the clouds as JSON, and beside it as `<name>.js` (window.CLOUDS = ...) so a page opened from disk can load
    them with a plain script tag."""
    text = json.dumps(clouds, separators=(",", ":"))
    path.write_text(text, encoding="utf-8")
    path.with_suffix(".js").write_text("window.CLOUDS = " + text + ";\n", encoding="utf-8")
    return path


def peaks(profile: dict[str, list[float]]) -> list[float]:
    """Radii (Bohr) of the local maxima of D(r), smoothed over five bins."""
    d = np.convolve(np.array(profile["D"]), np.ones(5) / 5.0, mode="same")
    r = profile["r"]
    top = float(d.max())
    return [r[i] for i in range(1, len(d) - 1) if d[i] > d[i - 1] and d[i] >= d[i + 1] and d[i] > 0.05 * top and not math.isnan(d[i])]
