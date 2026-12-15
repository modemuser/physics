#!/usr/bin/env python3
"""Validate scoreboard light & dark diverging palette for WCAG contrast, perceptual ΔE, and CVD safety.

Checks:
1. All required diverging & non-colour tokens exist in both :root (light) and :root[data-theme="dark"].
2. WCAG 2.1 contrast of endpoints, ring, and hatch against --bg/--panel meets legibility thresholds.
3. CIELAB ΔE separation between negative ramp, neutral midpoint, and positive ramp is well above JND.
4. Viénot/Brettel CVD simulation (deuteranopia, protanopia, tritanopia) keeps neg_full vs pos_full
   distinct (ΔE >= 20 and distinguishable from neutral) in both light and dark themes.
5. Non-colour encodings (ring for within error, 45° hatch for input, empty outline for not yet)
   are present in tools/build_scoreboard.py and paper/site-words.tex.
"""
from __future__ import annotations

import json
import math
import os
import re
import statistics
import sys

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))

REQUIRED_TOKENS = (
    "--bg",
    "--panel",
    "--sb-neg-full",
    "--sb-neg-mid",
    "--sb-neutral",
    "--sb-pos-mid",
    "--sb-pos-full",
    "--sb-ring",
    "--sb-hatch",
    "--sb-notyet",
    "--sb-notyet-stroke",
)


def _hex_to_rgb01(hx: str) -> tuple[float, float, float]:
    h = hx.strip().lstrip("#")
    if len(h) == 3:
        h = "".join(c * 2 for c in h)
    if len(h) != 6:
        raise ValueError(f"Expected 6-digit hex colour, got {hx!r}")
    return (int(h[0:2], 16) / 255.0, int(h[2:4], 16) / 255.0, int(h[4:6], 16) / 255.0)


def _srgb_to_lin(c: float) -> float:
    return c / 12.92 if c <= 0.04045 else ((c + 0.055) / 1.055) ** 2.4


def _lin_to_srgb(c: float) -> float:
    c = max(0.0, min(1.0, c))
    return 12.92 * c if c <= 0.0031308 else 1.055 * (c ** (1.0 / 2.4)) - 0.055


def relative_luminance(rgb: tuple[float, float, float]) -> float:
    r, g, b = (_srgb_to_lin(x) for x in rgb)
    return 0.2126 * r + 0.7152 * g + 0.0722 * b


def contrast_ratio(c1: tuple[float, float, float], c2: tuple[float, float, float]) -> float:
    l1, l2 = relative_luminance(c1), relative_luminance(c2)
    hi, lo = max(l1, l2), min(l1, l2)
    return (hi + 0.05) / (lo + 0.05)


def rgb_to_lab(rgb: tuple[float, float, float]) -> tuple[float, float, float]:
    r, g, b = (_srgb_to_lin(x) for x in rgb)
    # sRGB D65 -> XYZ
    x = (0.4124564 * r + 0.3575761 * g + 0.1804375 * b) / 0.95047
    y = (0.2126729 * r + 0.7151522 * g + 0.0721750 * b) / 1.00000
    z = (0.0193339 * r + 0.1191920 * g + 0.9503041 * b) / 1.08883

    def f(t: float) -> float:
        return t ** (1.0 / 3.0) if t > (6.0 / 29.0) ** 3 else (t / (3.0 * (6.0 / 29.0) ** 2)) + 4.0 / 29.0

    fx, fy, fz = f(x), f(y), f(z)
    return (116.0 * fy - 16.0, 500.0 * (fx - fy), 200.0 * (fy - fz))


def delta_e(rgb1: tuple[float, float, float], rgb2: tuple[float, float, float]) -> float:
    l1, a1, b1 = rgb_to_lab(rgb1)
    l2, a2, b2 = rgb_to_lab(rgb2)
    return math.sqrt((l1 - l2) ** 2 + (a1 - a2) ** 2 + (b1 - b2) ** 2)


# Viénot, Brettel & Mollon (1999) linear sRGB CVD simulation matrices (Machado 2009 severe / full)
_CVD_MATRICES: dict[str, tuple[tuple[float, float, float], ...]] = {
    "deuteranopia": (
        (0.367322, 0.860646, -0.227968),
        (0.280085, 0.672501, 0.047413),
        (-0.011820, 0.042940, 0.968881),
    ),
    "protanopia": (
        (0.152286, 1.052583, -0.204868),
        (0.114503, 0.786281, 0.099216),
        (-0.003882, -0.048116, 1.051998),
    ),
    "tritanopia": (
        (1.255528, -0.076749, -0.178779),
        (-0.078411, 0.930809, 0.147602),
        (0.004733, 0.691367, 0.303900),
    ),
}


def simulate_cvd(rgb: tuple[float, float, float], kind: str) -> tuple[float, float, float]:
    lin = [_srgb_to_lin(c) for c in rgb]
    m = _CVD_MATRICES[kind]
    out_lin = [m[i][0] * lin[0] + m[i][1] * lin[1] + m[i][2] * lin[2] for i in range(3)]
    return tuple(_lin_to_srgb(v) for v in out_lin)  # type: ignore[return-value]


def _extract_block(css: str, pattern: str) -> dict[str, str]:
    m = re.search(pattern, css, re.S)
    if not m:
        raise AssertionError(f"CSS block not found for pattern: {pattern}")
    block = m.group(1)
    vars_out: dict[str, str] = {}
    for vm in re.finditer(r"(--[a-z0-9-]+)\s*:\s*([^;]+);", block):
        vars_out[vm.group(1)] = vm.group(2).strip()
    return vars_out


def validate_themes() -> list[str]:
    sc_path = os.path.join(ROOT, "tools", "site_common.py")
    src = open(sc_path, encoding="utf-8").read()
    m_css = re.search(r'SITE_CSS_BODY\s*=\s*"""\\\n(.*?)"""', src, re.S)
    assert m_css, "SITE_CSS_BODY not found in tools/site_common.py"
    css = m_css.group(1)

    light = _extract_block(css, r":root,\s*:root\[data-theme=\"light\"\]\s*\{(.*?)\}")
    dark = _extract_block(css, r":root\[data-theme=\"dark\"\]\s*\{(.*?)\}")

    errors: list[str] = []
    report: list[str] = []

    for theme_name, tv in (("light", light), ("dark", dark)):
        missing = [tok for tok in REQUIRED_TOKENS if tok not in tv]
        if missing:
            errors.append(f"{theme_name} theme missing CSS tokens: {missing}")
            continue

        bg = _hex_to_rgb01(tv["--bg"])
        neg_full = _hex_to_rgb01(tv["--sb-neg-full"])
        neg_mid = _hex_to_rgb01(tv["--sb-neg-mid"])
        neutral = _hex_to_rgb01(tv["--sb-neutral"])
        pos_mid = _hex_to_rgb01(tv["--sb-pos-mid"])
        pos_full = _hex_to_rgb01(tv["--sb-pos-full"])
        ring = _hex_to_rgb01(tv["--sb-ring"])
        hatch = _hex_to_rgb01(tv["--sb-hatch"])
        stroke = _hex_to_rgb01(tv["--sb-notyet-stroke"])

        # 1. Contrast checks against theme background
        for label, col, min_cr in (
            ("--sb-neg-full vs --bg", neg_full, 3.0),
            ("--sb-pos-full vs --bg", pos_full, 3.0),
            ("--sb-ring vs --bg", ring, 7.0),
            ("--sb-hatch vs --bg", hatch, 3.0),
            ("--sb-notyet-stroke vs --bg", stroke, 1.8),
        ):
            cr = contrast_ratio(col, bg)
            if cr < min_cr:
                errors.append(f"{theme_name} {label}: contrast {cr:.2f} < {min_cr}")

        # 2. Normal-vision perceptual separation along diverging ramp
        de_ends = delta_e(neg_full, pos_full)
        de_n_mid = delta_e(neg_mid, pos_mid)
        de_neg_neu = delta_e(neg_full, neutral)
        de_pos_neu = delta_e(pos_full, neutral)
        if de_ends < 35.0:
            errors.append(f"{theme_name} ΔE(neg_full, pos_full) = {de_ends:.1f} < 35")
        if de_n_mid < 22.0:
            errors.append(f"{theme_name} ΔE(neg_mid, pos_mid) = {de_n_mid:.1f} < 22")
        if min(de_neg_neu, de_pos_neu) < 20.0:
            errors.append(f"{theme_name} ΔE to neutral too small: neg={de_neg_neu:.1f}, pos={de_pos_neu:.1f}")

        # 3. Color-vision deficiency simulation checks
        cvd_summary = []
        for cvd_kind in ("deuteranopia", "protanopia", "tritanopia"):
            nf_c = simulate_cvd(neg_full, cvd_kind)
            pf_c = simulate_cvd(pos_full, cvd_kind)
            nm_c = simulate_cvd(neg_mid, cvd_kind)
            pm_c = simulate_cvd(pos_mid, cvd_kind)
            nu_c = simulate_cvd(neutral, cvd_kind)
            de_c = delta_e(nf_c, pf_c)
            de_cm = delta_e(nm_c, pm_c)
            if de_c < 22.0:
                errors.append(f"{theme_name} {cvd_kind}: ΔE(neg_full, pos_full) = {de_c:.1f} < 22")
            if de_cm < 14.0:
                errors.append(f"{theme_name} {cvd_kind}: ΔE(neg_mid, pos_mid) = {de_cm:.1f} < 14")
            if min(delta_e(nf_c, nu_c), delta_e(pf_c, nu_c)) < 14.0:
                errors.append(f"{theme_name} {cvd_kind}: endpoint indistinguishable from neutral")
            cvd_summary.append(f"{cvd_kind[:4]} ΔE={de_c:.1f}")

        report.append(
            f"{theme_name}: ΔE(neg,pos)={de_ends:.1f}, CR(neg/bg)={contrast_ratio(neg_full, bg):.2f}, "
            f"CR(pos/bg)={contrast_ratio(pos_full, bg):.2f}, {', '.join(cvd_summary)}"
        )

    # 4. Per-dataset colour-pair and spread validation (light & dark themes)
    sys.path.insert(0, os.path.join(ROOT, "tools"))
    sys.path.insert(0, os.path.join(ROOT, "src", "python"))
    import build_scoreboard as bs

    sb_json_path = os.path.join(ROOT, "site", "status", "scoreboard.json")
    if os.path.isfile(sb_json_path):
        sb_data = json.load(open(sb_json_path, encoding="utf-8"))
    else:
        sb_data = bs.build_scoreboard_data(ROOT)

    def _lerp_rgb(a: tuple[float, float, float], b: tuple[float, float, float], f: float) -> tuple[float, float, float]:
        t = max(0.0, min(1.0, f))
        return (a[0] + (b[0] - a[0]) * t, a[1] + (b[1] - a[1]) * t, a[2] + (b[2] - a[2]) * t)

    def _div_rgb(t: float, tv_map: dict[str, str]) -> tuple[float, float, float]:
        neu = _hex_to_rgb01(tv_map["--sb-neutral"])
        if t >= 0.0:
            pm = _hex_to_rgb01(tv_map["--sb-pos-mid"])
            pf = _hex_to_rgb01(tv_map["--sb-pos-full"])
            return _lerp_rgb(neu, pm, t * 2.0) if t <= 0.5 else _lerp_rgb(pm, pf, (t - 0.5) * 2.0)
        a = -t
        nm = _hex_to_rgb01(tv_map["--sb-neg-mid"])
        nf = _hex_to_rgb01(tv_map["--sb-neg-full"])
        return _lerp_rgb(neu, nm, a * 2.0) if a <= 0.5 else _lerp_rgb(nm, nf, (a - 0.5) * 2.0)

    for ds_key in bs.DATASETS:
        ds_obj = sb_data.get("datasets", {}).get(ds_key, {})
        sp = ds_obj.get("spread")
        if not sp or "scale_max" not in sp or "scale_mid" not in sp:
            errors.append(f"dataset {ds_key}: missing spread metadata in scoreboard data")
            continue
        smax = float(sp["scale_max"])
        smid = float(sp["scale_mid"])
        if not (math.isfinite(smax) and smax > 0 and math.isfinite(smid) and smid > 0):
            errors.append(f"dataset {ds_key}: invalid spread scale_max={smax}, scale_mid={smid}")
            continue
        t_pos_max = bs.diverging_t(smax, smax)
        t_neg_max = bs.diverging_t(-smax, smax)
        t_pos_mid = bs.diverging_t(smid, smax)
        t_neg_mid = bs.diverging_t(-smid, smax)
        assert t_pos_max is not None and t_neg_max is not None and t_pos_mid is not None and t_neg_mid is not None
        extra = ""
        if ds_key == "iaea":
            comp_ts = sorted(
                bs.diverging_t(e["relative"], smax)
                for e in ds_obj.get("entries", [])
                if e.get("class") in ("within error", "close", "missed")
                and isinstance(e.get("relative"), (int, float))
                and not e.get("is_limit")
            )
            if len(comp_ts) < 100:
                errors.append(f"iaea: expected >= 100 compared rows, got {len(comp_ts)}")
            else:
                med_abs_t = statistics.median(abs(v) for v in comp_ts)
                iqr_t = comp_ts[int(0.75 * len(comp_ts))] - comp_ts[int(0.25 * len(comp_ts))]
                if not (0.15 <= med_abs_t <= 0.55):
                    errors.append(f"iaea: median |t|={med_abs_t:.3f} outside [0.15, 0.55]")
                if iqr_t < 0.25:
                    errors.append(f"iaea: IQR(t)={iqr_t:.3f} < 0.25")
                extra = f", med|t|={med_abs_t:.2f}, IQR={iqr_t:.2f}"
        for theme_name, tv_map in (("light", light), ("dark", dark)):
            bg = _hex_to_rgb01(tv_map["--bg"])
            c_neg = _div_rgb(t_neg_max, tv_map)
            c_pos = _div_rgb(t_pos_max, tv_map)
            c_nmid = _div_rgb(t_neg_mid, tv_map)
            c_pmid = _div_rgb(t_pos_mid, tv_map)
            c_neu = _hex_to_rgb01(tv_map["--sb-neutral"])
            de_ds = delta_e(c_neg, c_pos)
            if de_ds < 35.0:
                errors.append(f"{theme_name}/{ds_key}: ΔE(−p95, +p95)={de_ds:.1f} < 35")
            if min(contrast_ratio(c_neg, bg), contrast_ratio(c_pos, bg)) < 3.0:
                errors.append(f"{theme_name}/{ds_key}: endpoint contrast < 3.0")
            if min(delta_e(c_nmid, c_neu), delta_e(c_pmid, c_neu)) < 10.0:
                errors.append(f"{theme_name}/{ds_key}: midpoint ΔE to neutral < 10.0")
            cvd_parts = []
            for cvd_kind in ("deuteranopia", "protanopia", "tritanopia"):
                de_cv = delta_e(simulate_cvd(c_neg, cvd_kind), simulate_cvd(c_pos, cvd_kind))
                if de_cv < 22.0:
                    errors.append(f"{theme_name}/{ds_key} {cvd_kind}: ΔE={de_cv:.1f} < 22")
                cvd_parts.append(f"{cvd_kind[:4]}={de_cv:.1f}")
            report.append(
                f"{theme_name}/{ds_key}: scale=±{bs._fmt_pct(smax)}, mid=±{bs._fmt_pct(smid)}, "
                f"ΔE={de_ds:.1f}, {', '.join(cvd_parts)}{extra}"
            )

    # 5. Non-colour encodings must exist in build_scoreboard.py & site-words.tex
    sb_src = open(os.path.join(ROOT, "tools", "build_scoreboard.py"), encoding="utf-8").read()
    for needle in ("drawCell", "--sb-neg-full", "--sb-ring", "--sb-hatch"):
        if needle not in sb_src:
            errors.append(f"tools/build_scoreboard.py missing non-colour / diverging marker {needle!r}")

    sw_src = open(os.path.join(ROOT, "paper", "site-words.tex"), encoding="utf-8").read()
    for needle in ("sb.leg_within", "sb.leg_input", "sb.leg_notyet", "sb.counts_main", "sb.counts_sub"):
        if needle not in sw_src:
            errors.append(f"paper/site-words.tex missing {needle!r}")

    if errors:
        for e in errors:
            print(f"FAIL validate_palette: {e}", file=sys.stderr)
        return errors

    for ln in report:
        print(f"PASS validate_palette ({ln})")
    return []


def main() -> int:
    errs = validate_themes()
    return 1 if errs else 0


if __name__ == "__main__":
    sys.exit(main())
