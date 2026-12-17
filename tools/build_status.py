#!/usr/bin/env python3
"""Build site/status/ (IAEA, NIST, PDG slot, open problems, per-release trends).

All numbers are computed directly from the `physics` package and `registry/`.
Never modifies sheets/nist.html, tools/measured_charts.py, or registry/data/fetch_pdg.py.
"""
from __future__ import annotations

import argparse
import ast
import collections
import csv
import datetime
import glob
import html
import inspect
import io
import json
import math
import os
import re
import statistics
import subprocess
import sys

sys.dont_write_bytecode = True
ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
sys.path.insert(0, os.path.join(ROOT, "src", "python"))
from book_pages import book_href  # noqa: E402  (the book is a page per chapter: links go to the page holding the anchor)

import build_scoreboard  # noqa: E402
from physics import config  # noqa: E402
from physics.observer.atoms import valence as AV  # noqa: E402
from physics.data import nist as AM  # noqa: E402
from physics.observer.atoms.field import hartree_fock as HF  # noqa: E402
from physics.modem.projection import lens  # noqa: E402
from physics.observer.nuclei import chart as NC  # noqa: E402
from physics.observer.nuclei import decays as ND  # noqa: E402
from physics.data import iaea as NM  # noqa: E402
from site_common import (  # noqa: E402
    REPO_URL,
    SITE_BASE_URL,
    SITE_TITLE,
    section_line,
    site_head_scripts,
    site_nav,
    site_version,
    theme_toggle_script,
)
from site_words import sw, sw_html  # noqa: E402

UNREACHED_STATES = ("hollow", "undecided", "not_evaded", "broken")
_BANNED_TEXT_CI_RE = re.compile(
    r"\b(?:tower|gates?|a\s+reading,\s*not\s+proven|not\s+shown|looks\s+like|not\s+derived)\b",
    re.I,
)
_BANNED_TEXT_CS_RE = re.compile(r"\bNOR\b")


_SPINE_RE = re.compile(r"\bspines?\b", re.I)
_ROPE_RE = re.compile(r"\bropes?\b", re.I)


def _public_text(text: str) -> str:
    def _spine(m: re.Match[str]) -> str:
        w = m.group(0)
        pl = "s" if w.lower().endswith("s") else ""
        if w.isupper():
            return "BOOK" + ("S" if pl else "")
        return ("Book" if w[0].isupper() else "book") + pl

    def _rope(m: re.Match[str]) -> str:
        w = m.group(0)
        pl = w.lower().endswith("s")
        if w.isupper():
            return "LINES OF WORK" if pl else "LINE OF WORK"
        if w[0].isupper():
            return "Lines of work" if pl else "Line of work"
        return "lines of work" if pl else "line of work"

    return _ROPE_RE.sub(_rope, _SPINE_RE.sub(_spine, text))


def _has_banned_text(text: str) -> bool:
    return bool(_BANNED_TEXT_CI_RE.search(text) or _BANNED_TEXT_CS_RE.search(text))


def _safe_debt_title(r: dict) -> str:
    title = r.get("title") or ""
    if not _has_banned_text(title):
        return _public_text(title)
    for key in ("short", "rung"):
        cand = str(r.get(key) or "").strip()
        if cand and not _has_banned_text(cand):
            return _public_text(cand)
    return ""


MATHJAX_HEAD = (
    "<script>window.MathJax = { tex: { inlineMath: [['$', '$'], ['\\\\(', '\\\\)']] } };</script>\n"
    "<script id='MathJax-script' async src='https://cdn.jsdelivr.net/npm/mathjax@3/es5/tex-mml-chtml.js'></script>\n"
)


def status_subnav(current_key: str) -> str:
    return section_line("status", current_key=current_key, prefix="../")


def render_page(title: str, body: str, mathjax: bool = False, subbar: str = "") -> str:
    mj = MATHJAX_HEAD if mathjax else ""
    sb = f"{subbar}\n" if subbar else ""
    return (
        "<!DOCTYPE html>\n"
        "<html lang='en'>\n"
        "<head>\n"
        "<meta charset='utf-8'>\n"
        "<meta name='viewport' content='width=device-width, initial-scale=1'>\n"
        f"<title>{html.escape(title)}</title>\n"
        f"{site_head_scripts()}\n"
        "<link rel='stylesheet' href='../site.css'>\n"
        f"{mj}"
        "</head>\n"
        "<body>\n"
        f"{site_nav(active='status', prefix='../')}\n"
        f"{sb}"
        "<div class='site-wrap'>\n"
        f"{body}\n"
        f"<footer class='site-foot'>{sw_html('st.footer_gen')} "
        f"· <a href='{REPO_URL}'>{sw_html('nav.footer_repo')}</a></footer>\n"
        "</div>\n"
        f"{theme_toggle_script()}\n"
        "</body>\n"
        "</html>\n"
    )


def build_iaea_data() -> dict:
    gs = NM.ground_states()
    points: list[list[float]] = []
    abs_diffs: list[float] = []
    rel_errs: list[float] = []
    bins_spec = (
        ("A < 16", lambda a: a < 16),
        ("16 <= A <= 39", lambda a: 16 <= a <= 39),
        ("40 <= A <= 99", lambda a: 40 <= a <= 99),
        ("100 <= A <= 208", lambda a: 100 <= a <= 208),
        ("A >= 209", lambda a: a >= 209),
    )
    bin_diffs: dict[str, list[float]] = {name: [] for name, _ in bins_spec}
    bin_rels: dict[str, list[float]] = {name: [] for name, _ in bins_spec}

    for (z, n), meas in sorted(gs.items()):
        comp = float(NC.binding(z, n))
        diff = comp - meas
        ad = abs(diff)
        re_val = ad / meas
        abs_diffs.append(ad)
        rel_errs.append(re_val)
        a = z + n
        for bname, pred in bins_spec:
            if pred(a):
                bin_diffs[bname].append(ad)
                bin_rels[bname].append(re_val)
                break
        points.append([z, n, round(meas, 4), round(comp, 4), round(diff, 4), round(re_val, 6)])

    bins_out = []
    for bname, _ in bins_spec:
        ds = bin_diffs[bname]
        rs = bin_rels[bname]
        bins_out.append({
            "label": bname,
            "count": len(ds),
            "mean_abs_err_MeV": statistics.mean(ds) if ds else 0.0,
            "median_rel_err": statistics.median(rs) if rs else 0.0,
        })

    notable_keys = (
        ("Helium-4", 2, 2),
        ("Oxygen-16", 8, 8),
        ("Calcium-40", 20, 20),
        ("Iron-56", 26, 30),
        ("Nickel-56", 28, 28),
        ("Lead-208", 82, 126),
        ("Uranium-238", 92, 146),
    )
    notable = []
    for label, z, n in notable_keys:
        if (z, n) in gs:
            meas = gs[(z, n)]
            comp = float(NC.binding(z, n))
            notable.append({
                "name": label,
                "Z": z,
                "N": n,
                "measured_MeV": meas,
                "computed_MeV": comp,
                "diff_MeV": comp - meas,
                "rel_err": abs(comp - meas) / meas,
            })

    chart_settings = []
    for name, s in config.SETTINGS.items():
        if any(u.startswith("observer.nuclei.chart.") for u in s.used_by):
            pr = config.PRICES.get(name)
            chart_settings.append({
                "name": name,
                "kind": s.kind,
                "number_class": pr.number if pr is not None else None,
                "value": s.value,
                "source": pr.form if (pr is not None and pr.form) else s.meaning,
                "record": pr.record if (pr is not None and pr.record) else "",
            })

    rms_mev = math.sqrt(sum(d * d for d in abs_diffs) / len(abs_diffs)) if abs_diffs else 0.0
    within_1pct = sum(1 for r in rel_errs if r <= 0.01)

    decay_block = build_iaea_decays(points)
    return {
        **decay_block,
        "chart": "iaea",
        "title": sw("st.iaea_title"),
        "measured_count": len(gs),
        "covered_count": len(points),
        "coverage": len(points) / len(gs) if gs else 0.0,
        "median_rel_err": statistics.median(rel_errs) if rel_errs else 0.0,
        "mean_abs_err_MeV": statistics.mean(abs_diffs) if abs_diffs else 0.0,
        "median_abs_err_MeV": statistics.median(abs_diffs) if abs_diffs else 0.0,
        "rms_MeV": rms_mev,
        "within_1pct_count": within_1pct,
        "within_1pct_frac": within_1pct / len(rel_errs) if rel_errs else 0.0,
        "settings": chart_settings,
        "bins": bins_out,
        "notable": notable,
        "points": points,
    }


DECAY_COLS = ("mode", "q_B-", "q_EC", "q_A", "t_B-", "t_EC", "t_A", "t_pred", "obs_mode", "qo_B-", "qo_EC", "qo_A",
              "t_obs")


def _num(x: float, digits: int = 3) -> float | None:
    return round(x, digits) if math.isfinite(x) else None


def _sig(x: float) -> float | None:
    return float(f"{x:.4g}") if math.isfinite(x) and x > 0 else None


def build_iaea_decays(points: list[list[float]]) -> dict:
    """The decays of every nucleus on the chart (18 Dec): the package's mode, Q-values and half-lives
    (physics.observer.nuclei.decays) beside the IAEA's mode, Q-values and half-life (physics.data.iaea); the axes of
    the chart turned by 45 degrees, its words, and the counts against the IAEA."""
    qo = {"B-": NM.beta_energies(), "EC": NM.capture_energies(), "A": NM.alpha_energies()}
    hl = NM.half_lives()
    rows = []
    for p in points:
        z, n = int(p[0]), int(p[1])
        q = ND.q_values(z, n)
        t = ND.partial_half_lives(z, n)
        obs = qo["B-"].get((z, n)), qo["EC"].get((z, n)), qo["A"].get((z, n))
        rows.append([ND.predicted_mode(z, n), _num(q["B-"]), _num(q["EC"]), _num(q["A"]),
                     _sig(t["B-"]), _sig(t["EC"]), _sig(t["A"]), _sig(ND.half_life(z, n)), ND.observed_mode(z, n),
                     *[None if v is None else _num(v[0]) for v in obs],
                     _sig(hl[(z, n)][0]) if (z, n) in hl else None])
    on_chart = {(int(p[0]), int(p[1])) for p in points}
    beyond = {f"{z}:{n}": mode for p in points for z, n, mode in ND.path(int(p[0]), int(p[1]))
              if (z, n) not in on_chart}
    c = ND.mode_counts()
    scores = {k: {kk: (round(vv, 3) if isinstance(vv, float) else vv) for kk, vv in v.items()}
              for k, v in ND.half_life_scores().items()}
    words = {k: sw("st.iaea_" + k) for k in (
        "view_turned", "view_standard", "colour_residual", "colour_package", "colour_iaea", "colour_miss", "zoom",
        "step_back", "step_on", "mode_stable", "mode_beta", "mode_capture", "mode_alpha", "mode_none", "package",
        "measured", "half_life", "mode_word", "path_package", "path_iaea", "find")}
    return {
        "axes": {
            "default": "turned",
            "turned": {"x": sw("st.iaea_axis_deuterons"), "y": sw("st.iaea_axis_lone"), "label": sw("st.iaea_view_turned")},
            "standard": {"x": sw("st.iaea_axis_n"), "y": sw("st.iaea_axis_z"), "label": sw("st.iaea_view_standard")},
            "steps": {m: list(d) for m, d in ND.STEPS.items()},
            "closures": [c_ for c_ in config.get("chart_closures") if 0 < c_ <= max(max(p[0], p[1]) for p in points)],
            "chosen": [92, 146],
            "beyond": beyond,      # the package's paths pass these nuclei, which have no measured binding: their modes
        },
        "symbols": {str(z): sym for z, sym in NM.symbols().items()},
        "words": words,
        "decay_cols": list(DECAY_COLS),
        "decays": rows,
        "mode_match": {k: c[k] for k in ("matched", "compared", "beta_matched", "beta_compared")},
        "mode_by_kind": c["by_mode"],
        "half_life_laws": [config.setting(name).meaning for name in ND.HALF_LIFE_SETTINGS],
        "half_life_borrowed_numbers": ND.borrowed_numbers(),
        "half_life_scores": scores,
    }


def _fmt_cfg(cfg: dict[str, int]) -> str:
    return " ".join(f"{k}{v}" for k, v in cfg.items() if v)


def build_nist_data(root: str, include_hf: bool = True) -> dict:
    ie_map = AM.ionization_energies(0)
    closures_meas = AM.closed_shells()
    elements = []
    conf_ok_count = 0
    mult_ok_count = 0
    mult_tot_count = 0
    hf_rels: list[float] = []
    hf_within_5pct = 0
    outliers = []

    for z in sorted(ie_map):
        sym, val = ie_map[z]
        built_cfg = AV.built_configuration(z)
        meas_cfg = AV.measured_configuration(z)
        conf_ok = ({k: v for k, v in built_cfg.items() if v} == {k: v for k, v in meas_cfg.items() if v})
        if conf_ok:
            conf_ok_count += 1
        else:
            outliers.append({
                "z": z,
                "sym": sym,
                "built": _fmt_cfg(built_cfg),
                "measured": _fmt_cfg(meas_cfg),
            })

        mult_ours = AV.multiplicity(z)
        mult_nist = None
        mult_ok = None
        try:
            mult_nist = AV.nist_multiplicity(z)
            mult_tot_count += 1
            mult_ok = (mult_ours == mult_nist)
            if mult_ok:
                mult_ok_count += 1
        except (ValueError, KeyError):
            pass

        hf_ev = None
        rel_err = None
        diff_pct = None
        if include_hf and z <= 18:
            hf_ev = float(HF.first_ionization(z))
            rel_err = abs(hf_ev - val.x) / val.x
            diff_pct = (hf_ev - val.x) / val.x * 100.0
            hf_rels.append(rel_err)
            if rel_err <= 0.05:
                hf_within_5pct += 1

        elements.append({
            "z": z,
            "sym": sym,
            "ie_eV": val.x,
            "ie_sigma_eV": val.s if val.s == val.s else None,
            "ie_measured": val.measured,
            "conf_ok": conf_ok,
            "conf_built": _fmt_cfg(built_cfg),
            "conf_nist": _fmt_cfg(meas_cfg),
            "mult_ours": mult_ours,
            "mult_nist": mult_nist,
            "mult_ok": mult_ok,
            "hf_eV": hf_ev,
            "rel_err": rel_err,
            "diff_pct": diff_pct,
        })

    hydrogen_shells = []
    alpha = float(config.get("alpha_em"))
    lim = AM.limit("H I").x
    dirac_jhalf_levels = (
        (1, "1s", "2S", "1/2"),
        (2, "2p", "2P*", "1/2"),
        (3, "3p", "2P*", "1/2"),
        (4, "4p", "2P*", "1/2"),
        (5, "5p", "2P*", "1/2"),
        (6, "6p", "2P*", "1/2"),
    )
    b1_meas = lim - AM.level("H I", "1s", "1/2").x
    b1_lens = lens.seen_binding(1.0, math.atanh(lens.level_speed(1, 0.5, alpha)))
    for n, cfg, term, j_str in dirac_jhalf_levels:
        bn = lim - AM.level("H I", cfg, j_str).x
        bn_lens = lens.seen_binding(1.0, math.atanh(lens.level_speed(n, 0.5, alpha)))
        package_ratio = bn_lens / b1_lens
        meas_ratio = bn / b1_meas
        hydrogen_shells.append({
            "n": n,
            "config": cfg,
            "term": term,
            "J": j_str,
            "measured_cm1": bn,
            "ratio_to_B1": meas_ratio,
            "package_ratio": package_ratio,
            "rel_err": abs(package_ratio - meas_ratio) / meas_ratio,
        })

    measured_count = len(ie_map)
    hf_covered = len(hf_rels)
    return {
        "chart": "nist",
        "title": sw("st.nist_title"),
        "measured_count": measured_count,
        "covered_count": hf_covered,
        "coverage": hf_covered / measured_count if measured_count else 0.0,
        "median_rel_err": statistics.median(hf_rels) if hf_rels else None,
        "hf_covered_count": hf_covered,
        "hf_within_5pct": hf_within_5pct,
        "config_covered_count": len(elements),
        "config_exact_count": conf_ok_count,
        "config_match_rate": conf_ok_count / len(elements) if elements else 0.0,
        "mult_exact_count": mult_ok_count,
        "mult_measured_count": mult_tot_count,
        "closures_measured": closures_meas,
        "has_nist_sheet": os.path.isfile(os.path.join(root, "sheets", "nist.html")),
        "has_measured_charts": os.path.isfile(os.path.join(root, "tools", "measured_charts.py")),
        "hydrogen_shells": hydrogen_shells,
        "outliers": outliers,
        "elements": elements,
    }


def build_pdg_data(root: str) -> dict:
    json_path = os.path.join(root, "sheets", "pdg.json")
    if os.path.isfile(json_path):
        with open(json_path, encoding="utf-8") as f:
            return json.load(f)
    from physics.observer.particles import pdg_views
    return pdg_views.to_json()


def build_open_problems_data(root: str) -> dict:
    latest: dict[str, dict] = {}
    source_file: dict[str, str] = {}
    for fp in sorted(glob.glob(os.path.join(root, "registry", "results", "*.jsonl"))):
        bn = os.path.basename(fp)
        with open(fp, encoding="utf-8") as f:
            for line in f:
                if not line.strip():
                    continue
                try:
                    r = json.loads(line)
                except ValueError:
                    continue
                latest[r["id"]] = r
                source_file[r["id"]] = bn

    headlines = json.load(open(os.path.join(root, "registry", "headlines.json"), encoding="utf-8"))
    est = json.load(open(os.path.join(root, "registry", "established.json"), encoding="utf-8"))

    hl_by_key = {h["key"]: h for h in headlines if h.get("key")}
    cited_in_spine: set[str] = set()
    est_to_sec: dict[str, str] = {}
    for h in headlines:
        for k in ("records", "putins", "names"):
            cited_in_spine.update(h.get(k) or [])
        for p in h.get("parts") or []:
            cited_in_spine.update(p.get("records") or [])
        key = h.get("key")
        if not key:
            continue
        for eid in h.get("established") or []:
            est_to_sec.setdefault(eid, key)

    sec_open_debts: dict[str, list[dict]] = collections.defaultdict(list)
    sec_est: dict[str, list[dict]] = collections.defaultdict(list)

    open_debts_all = sum(
        1 for r in latest.values() if r.get("status") == "open" and r.get("kind") == "debt"
    )
    open_debts_count = 0
    for rid, r in sorted(latest.items()):
        if r.get("status") != "open" or r.get("kind") != "debt":
            continue
        is_new_map = source_file.get(rid) == "crystal.jsonl"
        if not (is_new_map or rid in cited_in_spine):
            continue
        sec = r.get("section")
        if not sec or sec == "none" or sec not in hl_by_key:
            sec = "no-section"
        open_debts_count += 1
        sec_open_debts[sec].append({
            "id": rid,
            "kind": "debt",
            "title": _safe_debt_title(r),
            "new_map": is_new_map,
        })

    est_by_state = collections.Counter()
    est_unreached_count = 0
    for d in est:
        st = d.get("state") or "hollow"
        est_by_state[st] += 1
        if st in UNREACHED_STATES:
            est_unreached_count += 1
            sec = est_to_sec.get(d["id"])
            if not sec:
                for rid in d.get("records") or []:
                    rsec = (latest.get(rid) or {}).get("section")
                    if rsec and rsec in hl_by_key:
                        sec = rsec
                        break
            if not sec:
                sec = "no-section"
            sec_est[sec].append({
                "id": d["id"],
                "name": _public_text(d.get("name") or ""),
                "state": st,
                "tier": d.get("tier"),
            })

    sections = []
    ordered_keys = [h["key"] for h in headlines if h.get("key")] + ["no-section"]
    for key in ordered_keys:
        debts = sec_open_debts.get(key, [])
        ests = sec_est.get(key, [])
        if not (debts or ests):
            continue
        h = hl_by_key.get(key) or {}
        sections.append({
            "key": key,
            "short": h.get("short") or (sw("st.no_section") if key == "no-section" else key),
            "part": h.get("part") or "",
            "open_debts": debts,
            "established_unreached": ests,
        })

    return {
        "records_total": len(latest),
        "proven": sum(1 for r in latest.values() if r.get("status") == "proven"),
        "computed": sum(1 for r in latest.values() if r.get("status") == "computed"),
        "open_debts_count": open_debts_count,
        "open_debts_all": open_debts_all,
        "established_total": len(est),
        "established_filled": est_by_state["filled"],
        "established_part": est_by_state["part"],
        "established_unreached_count": est_unreached_count,
        "established_by_state": dict(sorted(est_by_state.items())),
        "sections": sections,
    }


def _git_v_tags(root: str) -> list[str]:
    try:
        out = subprocess.run(
            ["git", "-C", root, "tag", "-l", "v*", "--sort=version:refname"],
            capture_output=True, text=True, check=True,
        ).stdout
        return [line.strip() for line in out.splitlines() if line.strip()]
    except Exception:
        return []


def _git_show(root: str, ref: str, path: str) -> str | None:
    r = subprocess.run(
        ["git", "-C", root, "show", f"{ref}:{path}"],
        capture_output=True, text=True,
    )
    return r.stdout if r.returncode == 0 else None


def _git_ls_tree(root: str, ref: str, path: str) -> list[str]:
    r = subprocess.run(
        ["git", "-C", root, "ls-tree", "--name-only", ref, path],
        capture_output=True, text=True,
    )
    if r.returncode != 0:
        return []
    return [line.strip() for line in r.stdout.splitlines() if line.strip()]


def _git_commit_date(root: str, ref: str) -> str:
    r = subprocess.run(
        ["git", "-C", root, "log", "-1", "--format=%cs", ref],
        capture_output=True, text=True,
    )
    return r.stdout.strip() if r.returncode == 0 else ""


def _tag_snapshot(root: str, tag: str) -> dict:
    """Compute a release snapshot directly from a v* git tag's registry and data."""
    latest: dict[str, dict] = {}
    source_file: dict[str, str] = {}
    for fp in sorted(_git_ls_tree(root, tag, "registry/results/")):
        if not fp.endswith(".jsonl"):
            continue
        raw = _git_show(root, tag, fp) or ""
        bn = os.path.basename(fp)
        for line in raw.splitlines():
            if not line.strip():
                continue
            try:
                r = json.loads(line)
            except ValueError:
                continue
            latest[r["id"]] = r
            source_file[r["id"]] = bn

    headlines = json.loads(_git_show(root, tag, "registry/headlines.json") or "[]")
    est = json.loads(_git_show(root, tag, "registry/established.json") or "[]")

    cited_in_spine: set[str] = set()
    for h in headlines:
        for k in ("records", "putins", "names"):
            cited_in_spine.update(h.get(k) or [])
        for p in h.get("parts") or []:
            cited_in_spine.update(p.get("records") or [])

    open_debts_all = sum(
        1 for r in latest.values() if r.get("status") == "open" and r.get("kind") == "debt"
    )
    open_debts_count = sum(
        1 for rid, r in latest.items()
        if r.get("status") == "open" and r.get("kind") == "debt"
        and (source_file.get(rid) == "crystal.jsonl" or rid in cited_in_spine)
    )
    est_filled = sum(1 for d in est if d.get("state") == "filled")
    est_part = sum(1 for d in est if d.get("state") == "part")
    est_unreached = sum(1 for d in est if (d.get("state") or "hollow") in UNREACHED_STATES)
    est_total = len(est)

    iaea_csv = _git_show(root, tag, "registry/data/iaea_ground_states.csv")
    iaea_measured: int | None = None
    iaea_covered = 0
    iaea_cov = 0.0
    if iaea_csv is not None:
        gs_keys: set[tuple[int, int]] = set()
        for row in csv.DictReader(io.StringIO(iaea_csv)):
            try:
                z, n = int(row["z"]), int(row["n"])
            except (ValueError, KeyError):
                continue
            if z < 2 or n < 2 or not (row.get("binding") or "").strip() or (row.get("me_systematics") or "").strip() == "Y":
                continue
            gs_keys.add((z, n))
        iaea_measured = len(gs_keys)
        has_nuc = (
            _git_show(root, tag, "src/python/physics/nuclei/chart.py") is not None
            or _git_show(root, tag, "src/python/physics/nucleus.py") is not None
        )
        if has_nuc and iaea_measured > 0:
            iaea_covered = iaea_measured
            iaea_cov = 1.0

    nist_csv = _git_show(root, tag, "registry/data/nist_ionization_energies.csv")
    nist_measured: int | None = None
    nist_covered = 0
    nist_cov = 0.0
    if nist_csv is not None:
        zs: set[int] = set()
        for row in csv.DictReader(io.StringIO(nist_csv)):
            sp = row.get("Sp. Name") or ""
            at = row.get("At. num") or ""
            chg = (row.get("Ion Charge") or "").replace("+", "") or "0"
            if not sp or not at.isdigit() or int(chg) != 0:
                continue
            zs.add(int(at))
        nist_measured = len(zs)
        if _git_show(root, tag, "src/python/physics/atoms/field/hartree_fock.py") is not None and nist_measured > 0:
            nist_covered = min(18, nist_measured)
            nist_cov = nist_covered / nist_measured

    pdg_cov = 0.0
    pdg_covered = 0
    pdg_measured: int | None = None
    pdg_med: float | None = None
    pdg_raw = _git_show(root, tag, "sheets/pdg.json")
    if pdg_raw:
        try:
            pdg_obj = json.loads(pdg_raw)
            pdg_cov = float(pdg_obj.get("coverage") or 0.0)
            pdg_covered = int(pdg_obj.get("covered_count") or 0)
            pdg_measured = pdg_obj.get("measured_count")
            pdg_med = pdg_obj.get("median_rel_err_not_off")
        except ValueError:
            pass

    return {
        "version": tag,
        "date": _git_commit_date(root, tag),
        "registry": {
            "records_total": len(latest),
            "proven": sum(1 for r in latest.values() if r.get("status") == "proven"),
            "computed": sum(1 for r in latest.values() if r.get("status") == "computed"),
            "open_debts_count": open_debts_count,
            "open_debts_all": open_debts_all,
            "established_total": est_total,
            "established_filled": est_filled,
            "established_part": est_part,
            "established_unreached_count": est_unreached,
            "established_reached_frac": (est_filled + est_part) / est_total if est_total else 0.0,
        },
        "charts": {
            "iaea": {
                "coverage": iaea_cov,
                "covered_count": iaea_covered,
                "measured_count": iaea_measured,
                "median_rel_err": None,
            },
            "nist": {
                "coverage": nist_cov,
                "covered_count": nist_covered,
                "measured_count": nist_measured,
                "median_rel_err": None,
                "config_match_rate": None,
            },
            "pdg": {
                "coverage": pdg_cov,
                "covered_count": pdg_covered,
                "measured_count": pdg_measured,
                "median_rel_err": pdg_med,
            },
        },
    }


def make_snapshot(version: str, iaea: dict, nist: dict, pdg: dict, open_data: dict) -> dict:
    est_total = open_data["established_total"]
    est_filled = open_data["established_filled"]
    est_part = open_data["established_part"]
    return {
        "version": version,
        "date": datetime.date.today().isoformat(),
        "registry": {
            "records_total": open_data["records_total"],
            "proven": open_data["proven"],
            "computed": open_data["computed"],
            "open_debts_count": open_data["open_debts_count"],
            "open_debts_all": open_data["open_debts_all"],
            "established_total": est_total,
            "established_filled": est_filled,
            "established_part": est_part,
            "established_unreached_count": open_data["established_unreached_count"],
            "established_reached_frac": (est_filled + est_part) / est_total if est_total else 0.0,
        },
        "charts": {
            "iaea": {
                "coverage": iaea["coverage"],
                "covered_count": iaea["covered_count"],
                "measured_count": iaea["measured_count"],
                "median_rel_err": iaea["median_rel_err"],
            },
            "nist": {
                "coverage": nist["coverage"],
                "covered_count": nist["covered_count"],
                "measured_count": nist["measured_count"],
                "median_rel_err": nist["median_rel_err"],
                "config_match_rate": nist["config_match_rate"],
            },
            "pdg": {
                "coverage": pdg["coverage"],
                "covered_count": pdg["covered_count"],
                "covered_not_off_count": pdg.get("covered_not_off_count"),
                "measured_count": pdg["measured_count"],
                "median_rel_err": pdg.get("median_rel_err_not_off", pdg["median_rel_err"]),
            },
        },
    }


def build_history(root: str, current_snap: dict) -> list[dict]:
    history: list[dict] = []
    for tag in _git_v_tags(root):
        if tag == current_snap["version"]:
            history.append(current_snap)
        else:
            history.append(_tag_snapshot(root, tag))
    if not history or history[-1].get("version") != current_snap["version"]:
        history.append(current_snap)
    return history


def render_trend_svg(history: list[dict]) -> str:
    w, h = 760, 230
    pad_l, pad_r, pad_t, pad_b = 54, 180, 24, 38
    pw = w - pad_l - pad_r
    ph = h - pad_t - pad_b
    n = max(1, len(history))

    def xpos(i: int) -> float:
        return pad_l + (pw / 2 if n == 1 else i * pw / (n - 1))

    def ypos(cov: float) -> float:
        return pad_t + ph * (1.0 - max(0.0, min(1.0, cov)))

    lines = [
        f"<svg viewBox='0 0 {w} {h}' width='{w}' height='{h}' role='img' aria-label='{sw_html('st.trend_aria')}'>",
        f"<rect x='{pad_l}' y='{pad_t}' width='{pw}' height='{ph}' fill='none' stroke='var(--line)'/>",
    ]
    for frac in (0.0, 0.25, 0.5, 0.75, 1.0):
        y = ypos(frac)
        lines.append(f"<line x1='{pad_l}' y1='{y:.1f}' x2='{pad_l + pw}' y2='{y:.1f}' stroke='var(--line)' stroke-dasharray='3,3'/>")
        lines.append(f"<text x='{pad_l - 8}' y='{y + 4:.1f}' text-anchor='end' font-size='11' fill='var(--muted)'>{int(frac * 100)}%</text>")

    for i, snap in enumerate(history):
        x = xpos(i)
        lbl = html.escape(str(snap.get("version", ""))[:18])
        lines.append(f"<text x='{x:.1f}' y='{h - 12}' text-anchor='middle' font-size='11' fill='var(--muted)'>{lbl}</text>")

    series = (
        ("iaea", sw("st.trend_iaea"), "#1f7a4d"),
        ("nist", sw("st.trend_nist"), "#2a6fdb"),
        ("established", sw("st.trend_est"), "#7a4b1f"),
        ("pdg", sw("st.trend_pdg"), "#9a3412"),
    )
    for idx, (key, label, color) in enumerate(series):
        pts = []
        for i, snap in enumerate(history):
            if key == "established":
                cov = ((snap.get("registry") or {}).get("established_reached_frac")) or 0.0
            else:
                cov = ((snap.get("charts") or {}).get(key) or {}).get("coverage") or 0.0
            pts.append((xpos(i), ypos(float(cov)), float(cov)))
        if len(pts) > 1:
            d = " ".join(("M" if j == 0 else "L") + f"{px:.1f},{py:.1f}" for j, (px, py, _) in enumerate(pts))
            lines.append(f"<path d='{d}' fill='none' stroke='{color}' stroke-width='2.2'/>")
        for px, py, cov in pts:
            lines.append(f"<circle cx='{px:.1f}' cy='{py:.1f}' r='4.5' fill='{color}'><title>{label}: {cov * 100:.1f}%</title></circle>")
        ly = pad_t + 18 + idx * 24
        lines.append(f"<circle cx='{pad_l + pw + 18}' cy='{ly - 4}' r='4.5' fill='{color}'/>")
        lines.append(f"<text x='{pad_l + pw + 28}' y='{ly}' font-size='12' fill='var(--fg)'>{html.escape(label)}</text>")

    lines.append("</svg>")
    return "\n".join(lines)


def _iaea_prices_note(iaea: dict) -> tuple[str, str]:
    """Build IAEA settings notes directly from config.PRICES fields in iaea['settings']."""
    settings = iaea.get("settings") or []
    fitted = [
        st for st in settings
        if st.get("kind") == "put in" and "fitted" in str(st.get("source", "")).lower()
    ]
    meas = [
        st for st in settings
        if st.get("kind") in ("put in", "given") and "(IAEA)" in str(st.get("source", ""))   # measured: "given" since the sweep
    ]
    fitted_names = ", ".join(f"<code>{html.escape(str(st['name']))}</code>" for st in fitted)
    fitted_recs = "; ".join(dict.fromkeys(html.escape(str(st.get("record") or "")) for st in fitted if st.get("record")))

    def _fmt_val(v: object) -> str:
        return f"{v:g}" if isinstance(v, float) else str(v)

    meas_parts = ", ".join(
        f"<code>{html.escape(str(st['name']))}</code> = <code>{html.escape(_fmt_val(st.get('value')))}</code> MeV ({html.escape(str(st.get('source') or ''))})"
        for st in meas
    )
    n_shown = int(iaea.get("measured_count") or 0)
    full_note = (
        f"{fitted_names}: {fitted_recs}; {meas_parts}. "
        f"{sw_html('st.iaea_all_comp', count=n_shown)}"
    )
    short_note = sw("st.iaea_short_note", n_meas=len(meas), n_fit=len(fitted), recs=fitted_recs, count=n_shown)
    return full_note, short_note


IAEA_CHART_VIEW = {     # the chart's layout: pixels, shares of a scale, and the site's colour variables (no physics)
    "pad": {"L": 52, "R": 14, "T": 12, "B": 44}, "padSmall": {"L": 46, "R": 8, "T": 10, "B": 40}, "small": 600,
    "aspect": 0.56, "aspectSmall": 0.95, "minH": 300, "maxH": 560,
    "font": "12px", "fontAxis": "600 13px", "fontFamily": "--font-ui", "fontPx": 14,
    "titleInset": 4, "tick": 4, "tickPx": 64, "labelGap": 3, "niceSteps": [1, 2, 5, 10, 20, 25, 50, 100],
    "residualEnd": 6.0, "decadesEnd": 4.0, "alphaFloor": 0.18, "modeAlpha": 0.85, "closureAlpha": 0.2, "cellGap": 0.15,
    "zoomSpan": {"turned": [22, 26], "standard": [26, 22]}, "maxPath": 60, "pick": 2.5,
    "arrow": 7, "headAngle": 0.45, "line": 1.6, "lineBold": 3, "dash": [5, 4], "ring": 6,
    "fallback": "#888",
    "colours": {"B-": "--sb-neg-full", "EC": "--sb-pos-full", "A": "--warn", "stable": "--fg", "other": "--muted",
                "none": "--line", "pos": "--sb-pos-full", "neg": "--sb-neg-full", "path": "--acc", "obsPath": "--fg",
                "frame": "--line", "text": "--fg", "muted": "--muted"},
}
_IAEA_CHART_CSS = """<style>
.nuc-bar{display:flex;flex-wrap:wrap;gap:6px 14px;align-items:center;margin:0.4rem 0 0.6rem}
.nuc-seg{display:inline-flex;flex-wrap:wrap;gap:4px}
.nuc-bar button,.nuc-chip{font:13px var(--font-ui);padding:3px 9px;min-height:30px;border:1px solid var(--line);border-radius:6px;background:var(--panel);color:var(--fg);cursor:pointer}
.nuc-bar button[aria-pressed="true"],.nuc-chip.cur{border-color:var(--acc);color:var(--acc);font-weight:600}
.nuc-bar input{font:13px var(--font-ui);padding:3px 8px;min-height:30px;border:1px solid var(--line);border-radius:6px;background:var(--bg);color:var(--fg);width:11em}
#iaeaCanvas{width:100%;cursor:crosshair;touch-action:manipulation}
.nuc-inspector{margin-top:0.6rem;font:14px/1.5 var(--font-ui)}
.nuc-name{margin:0.2rem 0 0.4rem;font-size:1.15rem}
.nuc-sub{color:var(--muted);font-size:0.85rem;font-weight:400}
.nuc-table{max-width:28rem}
.nuc-path{display:flex;flex-wrap:wrap;gap:4px;align-items:center;margin:0.4rem 0}
.nuc-arrow,.nuc-end{color:var(--muted);font-size:13px}
</style>"""


def render_iaea_chart(iaea: dict) -> str:
    """The chart turned by 45 degrees with its decays (18 Dec): every number from the data handed to the script."""
    laws = [config.setting(n) for n in ND.HALF_LIFE_SETTINGS]
    alpha_law, beta_law = laws[0].meaning.split(":")[0], laws[1].meaning.split(":")[0]
    mm = iaea["mode_match"]
    hs = iaea["half_life_scores"]
    score_rows = "".join(
        f"<tr><td>{sw_html('st.iaea_mode_alpha' if k == 'alpha' else 'st.iaea_mode_beta')}"
        f"{'' if k == 'alpha' else ', ' + sw_html('st.iaea_mode_capture')}</td>"
        f"<td class='num'>{v['n']}</td><td class='num'>{v['within_1']} ({v['within_1'] / v['n']:.0%})</td>"
        f"<td class='num'>{v['within_2']} ({v['within_2'] / v['n']:.0%})</td>"
        f"<td class='num'>{v['median_decades']:.1f}</td><td class='num'>{v['spearman']:.2f}</td>"
        f"<td class='num'>{v['no_prediction']}</td></tr>"
        for k, v in hs.items())
    axes = {**iaea["axes"], "symbols": iaea["symbols"], "cols": iaea["decay_cols"]}
    js = open(os.path.join(os.path.dirname(os.path.abspath(__file__)), "status_iaea_chart.js"), encoding="utf-8").read()
    dump = lambda x: json.dumps(x, separators=(",", ":"), ensure_ascii=False).replace("</", "<\\/")
    for k, v in (("__PTS__", iaea["points"]), ("__DEC__", iaea["decays"]), ("__AXES__", axes),
                 ("__VIEW__", IAEA_CHART_VIEW), ("__WORDS__", iaea["words"]), ("__TIP__", sw("st.iaea_tip"))):
        js = js.replace(k, dump(v))
    return f"""{_IAEA_CHART_CSS}
<section class="chart-box" id="nuclear-chart">
  <h2><span class="num">3</span> {sw_html('st.iaea_chart')}</h2>
  <p>{sw_html('st.iaea_caption_axes')} {sw_html('st.iaea_caption_steps')} {sw_html('st.iaea_caption_mirror')}
     {sw_html('st.iaea_caption_click')}</p>
  <div class="nuc-bar">
    <div class="nuc-seg" id="nucView" role="group" aria-label="{sw_html('st.iaea_view_turned')} / {sw_html('st.iaea_view_standard')}"></div>
    <div class="nuc-seg" id="nucColour" role="group" aria-label="{sw_html('st.iaea_colour_residual')}"></div>
    <div class="nuc-seg"><button type="button" id="nucZoom" aria-pressed="false"></button>
      <button type="button" id="nucBack"></button><button type="button" id="nucOn"></button></div>
    <input id="nucFind" type="search">
  </div>
  <canvas id="iaeaCanvas" width="900" height="470" aria-label="{sw_html('st.iaea_chart_aria')}"></canvas>
  <div class="tooltip" id="iaeaTip">{sw_html('st.iaea_tip')}</div>
  <div class="nuc-inspector" id="nucInspector" aria-live="polite"></div>
  <p>{sw_html('st.iaea_modes_line', **mm)} {sw_html('st.iaea_beta_line', **mm)}</p>
  <p>{html.escape(sw('st.iaea_half_life_alpha', alpha_law=alpha_law), quote=False)}
     {html.escape(sw('st.iaea_half_life_beta', beta_law=beta_law, ft_law=laws[2].meaning.split(":")[0], log_ft=f"{config.get('beta_log_ft'):g}", n_borrowed=len(iaea['half_life_borrowed_numbers'])), quote=False)}
     {sw_html('st.iaea_half_life_miss')}</p>
  <h3>{sw_html('st.iaea_half_life_table')}</h3>
  <div class="table-scroll"><table class="data">
    <thead><tr><th>{sw_html('st.iaea_hl_col_mode')}</th>{''.join(f"<th class='num'>{sw_html('st.iaea_hl_col_' + k)}</th>" for k in ('n', 'one', 'two', 'median', 'rho', 'closed'))}</tr></thead>
    <tbody>{score_rows}</tbody>
  </table></div>
</section>
{js}"""


def render_iaea_html(iaea: dict, sb_data: dict | None = None) -> str:
    bins_rows = "".join(
        f"<tr><td>{html.escape(b['label'])}</td>"
        f"<td class='num'>{b['count']}</td>"
        f"<td class='num'>{b['mean_abs_err_MeV']:.3f} MeV</td>"
        f"<td class='num'>{b['median_rel_err'] * 100:.3f}%</td></tr>"
        for b in iaea["bins"]
    )
    notable_rows = "".join(
        f"<tr><td>{html.escape(r['name'])}</td><td class='num'>{r['Z']}</td><td class='num'>{r['N']}</td>"
        f"<td class='num'>{r['measured_MeV']:.3f}</td><td class='num'>{r['computed_MeV']:.3f}</td>"
        f"<td class='num'>{r['diff_MeV']:+.3f}</td><td class='num'>{r['rel_err'] * 100:.3f}%</td></tr>"
        for r in iaea["notable"]
    )
    settings_rows = []
    for st in iaea.get("settings") or []:
        val = st.get("value")
        val_str = f"{val:g}" if isinstance(val, float) else str(val)
        settings_rows.append(
            f"<tr><td><code>{html.escape(str(st['name']))}</code></td>"
            f"<td>{html.escape(str(st['kind']))}</td>"
            f"<td class='num'><code>{html.escape(val_str)}</code></td>"
            f"<td>{html.escape(str(st['source']))}</td>"
            f"<td>{html.escape(str(st.get('record') or ''))}</td></tr>"
        )
    iaea_note, _ = _iaea_prices_note(iaea)
    laws_obs = (sb_data or {}).get("laws_observations") or build_scoreboard.build_laws_and_observations_data(ROOT)
    ls = laws_obs["laws"]["summary"]
    os_ = laws_obs["observations"]["summary"]
    body = f"""
<header class="hero">
  <h1>{sw_html('st.iaea_title')}</h1>
  <p class="lead">{sw_html('st.iaea_lead')} (<code>physics.observer.nuclei.chart</code>, <code>physics.data.iaea</code>)</p>
  <p class="meta-line">Data: <a href="iaea.json">iaea.json</a></p>
</header>
{build_scoreboard.render_dataset_scoreboard_panel(sb_data, "iaea") if sb_data else ""}

<div class="table-scroll"><table class="data summary-table">
  <thead><tr><th>Summary</th><th class="num">Value</th><th>Detail</th></tr></thead>
  <tbody>
    <tr><td>Coverage</td><td class="num">{iaea['coverage'] * 100:.1f}%</td><td>{sw_html('st.iaea_cov_detail', cov=iaea['covered_count'], meas=iaea['measured_count'])}</td></tr>
    <tr><td>{sw_html('st.med_rel_err')}</td><td class="num">{iaea['median_rel_err'] * 100:.3f}%</td><td>{sw_html('st.iaea_across')}</td></tr>
    <tr><td>Mean |error|</td><td class="num">{iaea['mean_abs_err_MeV']:.3f} MeV</td><td>{sw_html('st.iaea_med_abs', val=f"{iaea['median_abs_err_MeV']:.3f}")}</td></tr>
  </tbody>
</table></div>

<section class="panel">
  <h2><span class="num">2</span> {sw_html('st.iaea_settings')} <code>physics.config</code></h2>
  <p>{iaea_note}</p>
  <div class="table-scroll"><table class="data">
    <thead><tr><th>Name</th><th>Kind</th><th class="num">Value</th><th>Source</th><th>Record</th></tr></thead>
    <tbody>{''.join(settings_rows)}</tbody>
  </table></div>
</section>

{render_iaea_chart(iaea)}

<h2><span class="num">4</span> {sw_html('st.iaea_bins')}</h2>
<div class="table-scroll"><table class="data">
  <thead><tr><th>Size bin</th><th class="num">Nuclides</th><th class="num">Mean |error|</th><th class="num">{sw_html('st.iaea_med_rel_col')}</th></tr></thead>
  <tbody>{bins_rows}</tbody>
</table></div>

<h2><span class="num">5</span> {sw_html('st.iaea_notable')}</h2>
<div class="table-scroll"><table class="data">
  <thead><tr><th>Nuclide</th><th class="num">Z</th><th class="num">N</th><th class="num">IAEA (MeV)</th><th class="num">Package (MeV)</th><th class="num">Diff (MeV)</th><th class="num">Rel. error</th></tr></thead>
  <tbody>{notable_rows}</tbody>
</table></div>

"""
    return render_page(f"IAEA status — {SITE_TITLE}", body, subbar=status_subnav("iaea"))


def render_nist_html(nist: dict, sb_data: dict | None = None) -> str:
    med_str = f"{nist['median_rel_err'] * 100:.1f}%" if nist["median_rel_err"] is not None else "n/a"

    h_rows = "".join(
        f"<tr><td class='num'>{r['n']}</td>"
        f"<td><code>{html.escape(r['config'])}</code> {html.escape(r['term'])}<sub>{html.escape(r['J'])}</sub></td>"
        f"<td class='num'>{r['measured_cm1']:.4f}</td>"
        f"<td class='num'>{r['ratio_to_B1']:.7f}</td><td class='num'>{r['package_ratio']:.7f}</td>"
        f"<td class='num'>{r['rel_err'] * 100:.4f}%</td></tr>"
        for r in nist["hydrogen_shells"]
    )
    out_rows = "".join(
        f"<tr><td class='num'>{o['z']}</td><td>{html.escape(o['sym'])}</td>"
        f"<td><code>{html.escape(o['built'])}</code></td><td><code>{html.escape(o['measured'])}</code></td></tr>"
        for o in nist["outliers"]
    )
    el_json = json.dumps(
        [[e["z"], e["sym"], round(e["ie_eV"], 4), e["conf_ok"],
          round(e["hf_eV"], 3) if e["hf_eV"] is not None else None,
          round(e["diff_pct"], 2) if e["diff_pct"] is not None else None,
          e["conf_built"], e["conf_nist"]] for e in nist["elements"]],
        separators=(",", ":"),
    )
    nist_words = json.dumps({
        "match": sw("st.nist_cfg_match"),
        "diff": sw("st.nist_cfg_diff"),
    }, separators=(",", ":"))
    nist_sheet_link = " · <a href='../sheets/nist.html'>" + sw_html("st.nist_periodic_link") + "</a>" if nist.get("has_nist_sheet") else ""
    nist_parts = ((sb_data or {}).get("datasets", {}).get("nist", {}) or {}).get("nist_parts")
    cov_pct = f"{nist['coverage'] * 100:.1f}%"
    if nist_parts:
        hp = nist_parts["hydrogen"]
        hfp = nist_parts["hf_ionization"]
        nist_summary_rows = (
            f"<tr><td>{sw_html('st.nist_h_row')}</td>"
            f"<td class='num'>{html.escape(build_scoreboard._fmt_rel(hp['median']))} rel.</td>"
            f"<td>{sw_html('st.nist_h_detail', within=hp['within_error'], count=hp['count'])}</td></tr>\n"
            f"    <tr><td>{sw_html('st.nist_hf_row')}</td>"
            f"<td class='num'>{html.escape(build_scoreboard._fmt_pct(hfp['median']))}</td>"
            f"<td>{sw_html('st.nist_hf_detail', hf_count=hfp['count'], zmax=18, cov=cov_pct, pct='5%', w5=nist['hf_within_5pct'])}</td></tr>"
        )
    else:
        nist_summary_rows = (
            f"<tr><td>Coverage (HF)</td><td class='num'>{cov_pct}</td>"
            f"<td>{sw_html('st.nist_cov_detail', hf=nist['hf_covered_count'], meas=nist['measured_count'], pct='5%', w5=nist['hf_within_5pct'])}</td></tr>\n"
            f"    <tr><td>{sw_html('st.med_rel_err')}</td><td class='num'>{med_str}</td><td>{sw_html('st.nist_hf_range', zmax=18)}</td></tr>"
        )
    laws_obs = (sb_data or {}).get("laws_observations") or build_scoreboard.build_laws_and_observations_data(ROOT)
    ls = laws_obs["laws"]["summary"]
    os_ = laws_obs["observations"]["summary"]
    body = f"""
<header class="hero">
  <h1>{sw_html('st.nist_title')}</h1>
  <p class="lead">{sw_html('st.nist_lead')} (<code>physics.observer.atoms.valence</code>)</p>
  <p class="meta-line">Data: <a href="nist.json">nist.json</a>{nist_sheet_link}</p>
</header>
{build_scoreboard.render_dataset_scoreboard_panel(sb_data, "nist") if sb_data else ""}

<div class="table-scroll"><table class="data summary-table">
  <thead><tr><th>Summary</th><th class="num">Value</th><th>Detail</th></tr></thead>
  <tbody>
    {nist_summary_rows}
    <tr><td>Ground configurations</td><td class="num">{nist['config_match_rate'] * 100:.1f}%</td><td>{sw_html('st.nist_cfg_detail', exact=nist['config_exact_count'], tot=nist['config_covered_count'])}</td></tr>
    <tr><td>Shell closures</td><td class="num">{len(nist['closures_measured'])}</td><td>{', '.join(str(x) for x in nist['closures_measured'])}</td></tr>
  </tbody>
</table></div>

<section class="chart-box">
  <h2><span class="num">2</span> {sw_html('st.nist_chart', count=nist['measured_count'])}</h2>
  <canvas id="nistCanvas" width="900" height="320" aria-label="{sw_html('st.nist_chart_aria')}"></canvas>
  <div class="tooltip" id="nistTip">{sw_html('st.nist_tip')}</div>
</section>

<h2><span class="num">3</span> {sw_html('st.nist_h_table', j_half='1/2')}</h2>
<div class="table-scroll"><table class="data">
  <thead><tr><th class="num">n</th><th>Level (NIST)</th><th class="num">B<sub>n</sub> (cm<sup>−1</sup>)</th><th class="num">B<sub>n</sub>/B<sub>1</sub> (NIST, j = 1/2)</th><th class="num">{sw_html('st.nist_h_pkg', j_half='1/2')}</th><th class="num">Rel. error</th></tr></thead>
  <tbody>{h_rows}</tbody>
</table></div>

<h2><span class="num">4</span> {sw_html('st.nist_outliers', out=len(nist['outliers']), tot=nist['config_covered_count'])}</h2>
<div class="table-scroll"><table class="data">
  <thead><tr><th class="num">Z</th><th>Symbol</th><th>Built (<code>atoms.valence</code>)</th><th>{sw_html('st.nist_cfg_col')}</th></tr></thead>
  <tbody>{out_rows}</tbody>
</table></div>

<script>
(function () {{
  var NW = {nist_words};
  var els = {el_json};
  var cv = document.getElementById('nistCanvas'), tip = document.getElementById('nistTip');
  var ctx = cv.getContext('2d');
  var padL = 42, padR = 16, padT = 16, padB = 30;
  var pw = cv.width - padL - padR, ph = cv.height - padT - padB;
  var maxZ = els.length, maxIE = 26.0;
  var barW = pw / maxZ;
  function draw() {{
    ctx.clearRect(0, 0, cv.width, cv.height);
    ctx.strokeStyle = '#8884';
    ctx.strokeRect(padL, padT, pw, ph);
    els.forEach(function (e, i) {{
      var x = padL + i * barW;
      var bh = Math.min(ph, (e[2] / maxIE) * ph);
      var y = padT + ph - bh;
      ctx.fillStyle = e[4] !== null ? '#2a6fdb' : (e[3] ? '#1f7a4d' : '#c2410c');
      ctx.fillRect(x, y, Math.max(2, barW - 1), bh);
    }});
    ctx.fillStyle = '#777'; ctx.font = '11px system-ui, sans-serif';
    [2, 10, 18, 36, 54, 86].forEach(function (z) {{
      var x = padL + (z - 1) * barW;
      ctx.fillText('Z=' + z, x, cv.height - 10);
    }});
    [5, 10, 15, 20, 25].forEach(function (v) {{
      var y = padT + ph - (v / maxIE) * ph;
      ctx.fillText(v + ' eV', 4, y + 4);
    }});
  }}
  draw();
  cv.addEventListener('mousemove', function (ev) {{
    var rect = cv.getBoundingClientRect();
    var sx = (ev.clientX - rect.left) * (cv.width / rect.width);
    var idx = Math.floor((sx - padL) / barW);
    if (idx < 0 || idx >= els.length) {{ return; }}
    var e = els[idx];
    var hf = e[4] !== null ? (' · HF ' + e[4].toFixed(2) + ' eV (' + (e[5] >= 0 ? '+' : '') + e[5].toFixed(1) + '%)') : '';
    var cfg = e[3] ? (NW.match + ' ' + e[6]) : (NW.diff + ' ' + e[6] + ' vs NIST ' + e[7]);
    tip.textContent = e[1] + ' (Z=' + e[0] + '): NIST ' + e[2].toFixed(3) + ' eV' + hf + ' · ' + cfg;
  }});
}})();
</script>
"""
    return render_page(f"NIST status — {SITE_TITLE}", body, subbar=status_subnav("nist"))


def _fmt_pdg_num(val: float, sig: int = 6) -> str:
    if val == 0:
        return "0"
    return f"{val:.{sig}g}"


GENERIC_PDG_TEST = "observer/particles/test_pdg_views.py::test_every_row_holds_its_tolerance_or_is_off_on_purpose"
_PDG_LAW_CACHE: dict[str, dict] = {}


def _clean_first_sentence(text: str | None) -> str:
    if not text:
        return ""
    s = " ".join(str(text).split())
    s = re.sub(r"\btower\b", "series", s, flags=re.I)
    s = re.sub(r"\bspines?\b", "book", s, flags=re.I)
    s = re.sub(r"\bropes?\b", "line of work", s, flags=re.I)
    if _BANNED_TEXT_CI_RE.search(s) or _BANNED_TEXT_CS_RE.search(s):
        return ""
    sent = re.split(r"(?<=[.!?])\s+", s, maxsplit=1)[0].strip()
    return sent[:216].rsplit(" ", 1)[0] + " ..." if len(sent) > 220 else sent


def _module_doc_sentence(rel_path: str, root: str) -> str:
    full = os.path.join(root, rel_path)
    if not os.path.isfile(full):
        return ""
    try:
        doc = ast.get_docstring(ast.parse(open(full, encoding="utf-8").read())) or ""
    except (OSError, SyntaxError):
        return ""
    return _clean_first_sentence(doc)


def _pdg_law_map(root: str) -> dict[str, dict]:
    if _PDG_LAW_CACHE:
        return _PDG_LAW_CACHE
    from physics.observer.particles import pdg_views as PV

    pv_path = os.path.join(root, "src", "python", "physics", "observer", "particles", "pdg_views.py")
    pv_tree = ast.parse(open(pv_path, encoding="utf-8").read())
    lambda_calls: dict[str, ast.AST] = {}
    comp_lines: dict[str, int] = {}
    for node in ast.walk(pv_tree):
        if isinstance(node, ast.Call) and isinstance(node.func, ast.Name) and node.func.id == "Comparison":
            if node.args and isinstance(node.args[0], ast.Constant) and isinstance(node.args[0].value, str):
                k = node.args[0].value
                comp_lines[k] = node.lineno
                if len(node.args) >= 4:
                    lambda_calls[k] = node.args[3]

    for c in PV.COMPARISONS:
        fn = c.predict
        target_obj = None
        target_label = ""
        if getattr(fn, "__name__", "") != "<lambda>":
            target_obj = fn
            target_label = fn.__name__
        else:
            expr = lambda_calls.get(c.key)
            if isinstance(expr, ast.Lambda):
                for sub in ast.walk(expr.body):
                    if isinstance(sub, ast.Call):
                        if isinstance(sub.func, ast.Attribute) and isinstance(sub.func.value, ast.Name):
                            mod_obj = getattr(PV, sub.func.value.id, None)
                            if mod_obj is not None and getattr(mod_obj, "__name__", "").startswith("physics."):
                                cand = getattr(mod_obj, sub.func.attr, None)
                                if cand is not None:
                                    target_obj = cand
                                    target_label = f"{sub.func.value.id}.{sub.func.attr}"
                                    break
                        elif isinstance(sub.func, ast.Name) and sub.func.id not in ("sorted", "max", "min"):
                            cand = getattr(PV, sub.func.id, None)
                            if cand is not None and callable(cand):
                                target_obj = cand
                                target_label = sub.func.id
                                break
        if target_obj is not None:
            try:
                src_file = inspect.getsourcefile(target_obj) or pv_path
                rel_file = os.path.relpath(src_file, root).replace(os.sep, "/")
                lineno = inspect.getsourcelines(target_obj)[1]
                doc = _clean_first_sentence(inspect.getdoc(target_obj)) or _module_doc_sentence(rel_file, root)
            except (OSError, TypeError):
                rel_file = "src/python/physics/observer/particles/pdg_views.py"
                lineno = comp_lines.get(c.key, 1)
                doc = _module_doc_sentence(rel_file, root)
        else:
            rel_file = "src/python/physics/observer/particles/pdg_views.py"
            lineno = comp_lines.get(c.key, 1)
            target_label = c.key
            doc = _module_doc_sentence(rel_file, root)

        _PDG_LAW_CACHE[c.key] = {
            "law_file": rel_file,
            "law_line": lineno,
            "law_label": target_label,
            "law_url": f"{REPO_URL}/blob/main/{rel_file}#L{lineno}",
            "law_doc": doc,
        }
    return _PDG_LAW_CACHE


def resolve_pdg_row_proof(root: str, row: dict, line_cache: dict[str, dict[str, int]] | None = None) -> dict:
    """Resolve a PDG row's specific tests (excluding the generic tolerance check) and its law function."""
    if line_cache is None:
        line_cache = {}
    law_info = _pdg_law_map(root).get(row["key"], {
        "law_file": "src/python/physics/observer/particles/pdg_views.py",
        "law_line": 1,
        "law_label": row["key"],
        "law_url": f"{REPO_URL}/blob/main/src/python/physics/observer/particles/pdg_views.py#L1",
        "law_doc": "",
    })
    specific = [t for t in (row.get("tests") or []) if t != GENERIC_PDG_TEST]
    test_links = []
    for spec in specific:
        if "::" in spec:
            rel_t, fn_t = spec.split("::", 1)
            ln = _find_test_line(root, rel_t, fn_t, line_cache)
            anchor = f"#L{ln}" if ln is not None else ""
            url = f"{REPO_URL}/blob/main/src/python/physics/tests/{rel_t}{anchor}"
            test_links.append({"spec": spec, "name": fn_t, "url": url})
    primary_url = test_links[0]["url"] if test_links else law_info["law_url"]
    primary_label = test_links[0]["name"] if test_links else law_info["law_label"]
    return {
        **law_info,
        "specific_tests": specific,
        "test_links": test_links,
        "primary_url": primary_url,
        "primary_label": primary_label,
    }


def _find_test_line(root: str, rel_path: str, fn_name: str, cache: dict[str, dict[str, int]]) -> int | None:
    if rel_path not in cache:
        lines_map: dict[str, int] = {}
        full = os.path.join(root, "src", "python", "physics", "tests", rel_path)
        if os.path.isfile(full):
            with open(full, encoding="utf-8") as f:
                for idx, line in enumerate(f, 1):
                    m = re.match(r"def\s+([A-Za-z0-9_]+)\s*\(", line)
                    if m:
                        lines_map[m.group(1)] = idx
        cache[rel_path] = lines_map
    return cache[rel_path].get(fn_name)


def _test_link_html(root: str, spec: str, cache: dict[str, dict[str, int]]) -> str:
    if "::" not in spec:
        return f"<code>{html.escape(spec)}</code>"
    rel_path, fn_name = spec.split("::", 1)
    line = _find_test_line(root, rel_path, fn_name, cache)
    anchor = f"#L{line}" if line is not None else ""
    url = f"{REPO_URL}/blob/main/src/python/physics/tests/{rel_path}{anchor}"
    return f"<a href='{html.escape(url)}' title='{html.escape(spec)}'><code>{html.escape(fn_name)}</code></a>"


def _pdg_status_badge(status: str) -> str:
    cls = "badge-warn" if status == "off" else "badge-ok"
    return f"<span class='badge {cls}'>{html.escape(status)}</span>"


def render_pdg_html(pdg: dict, root: str = ROOT, sb_data: dict | None = None) -> str:
    rows = pdg.get("rows") or []
    missing = pdg.get("missing") or []
    no_val = pdg.get("no_pdg_value") or []
    med = pdg.get("median_rel_err_not_off")
    med_str = f"{med * 100:.3f}%" if med is not None else "—"
    line_cache: dict[str, dict[str, int]] = {}

    import math

    def _dev(r) -> float | None:
        """the deviation that orders and draws a row: |relative error|, or the dex past a limit"""
        if r.get("is_limit"):
            return None
        v = r.get("rel_err")
        return abs(float(v)) if v is not None else None

    def _dot_axis(dev: float | None, is_off: bool = False) -> str:
        if dev is None:
            return "<span class='devaxis devaxis-none'></span>"
        lo, hi = -6.0, 0.0                                   # 1 ppm .. 100 per cent, log scale
        x = (min(max(math.log10(max(dev, 1e-9)), lo), hi) - lo) / (hi - lo)
        cls = "devdot devdot-off" if is_off else "devdot"
        return (
            "<span class='devaxis' aria-hidden='true'>"
            "<span class='devtick' style='left:0%'></span>"
            "<span class='devtick' style='left:33.3%'></span>"
            "<span class='devtick' style='left:66.7%'></span>"
            "<span class='devtick' style='left:100%'></span>"
            f"<span class='{cls}' style='left:{x * 100:.1f}%'></span>"
            "</span>"
        )

    def _pred(r) -> str:
        unit = f" {html.escape(r['unit'])}" if r.get("unit") else ""
        pred_num = _fmt_pdg_num(float(r["predicted"]))
        if r.get("exact") and r["exact"] != pred_num:
            return f"<code>{html.escape(str(r['exact']))}</code> = {html.escape(pred_num)}{unit}"
        return f"{html.escape(pred_num)}{unit}"

    def _meas(r) -> str:
        unit = f" {html.escape(r['unit'])}" if r.get("unit") else ""
        meas_str = _fmt_pdg_num(float(r["measured"]))
        if r.get("is_limit"):
            return f"&gt; {html.escape(meas_str)}{unit}"
        if r.get("error") is not None:
            return f"{html.escape(meas_str)} ± {html.escape(_fmt_pdg_num(float(r['error']), sig=3))}{unit}"
        return f"{html.escape(meas_str)}{unit}"

    def _dev_text(r) -> str:
        if r.get("is_limit"):
            miss = float(r.get("miss") or 0.0)
            return sw("st.pdg_dex_below", dex=f"{miss:.2f}") if miss > 0 else sw("st.pdg_dex_past", dex=f"{-miss:.2f}")
        parts = []
        if r.get("rel_err") is not None:
            pct = float(r["rel_err"]) * 100.0
            parts.append(f"{pct:+.4f} %" if abs(pct) < 0.1 else f"{pct:+.2f} %")
        if r.get("pull") is not None:
            pv = float(r["pull"])
            parts.append(f"{pv:+.2f} σ" if abs(pv) < 1000 else f"{pv:+.1e} σ")
        return " · ".join(parts) or "—"

    groups = (("within error", sw("st.pdg_grp_within")), ("within 1%", sw("st.pdg_within_pct", pct="one per cent")),
              ("within limit", sw("st.pdg_grp_limit")), ("off", sw("st.pdg_grp_off")))
    row_blocks = []
    for status, heading in groups:
        members = [r for r in rows if r.get("status") == status]
        if not members:
            continue
        members.sort(key=lambda r: (_dev(r) is None, _dev(r) or 0.0))
        items = []
        for r in members:
            pdg_ids = ", ".join(html.escape(pid) for pid in (r.get("pdgid") or []))
            proof = resolve_pdg_row_proof(root, r, line_cache)
            law_link = f"<a href='{html.escape(proof['law_url'])}'><code>{html.escape(proof['law_label'])}</code></a>"
            test_parts = [
                f"<a href='{html.escape(tl['url'])}' title='{html.escape(tl['spec'])}'><code>{html.escape(tl['name'])}</code></a>"
                for tl in proof["test_links"]
            ]
            if test_parts:
                proof_html = f"{law_link} · {' · '.join(test_parts)}"
            else:
                doc_note = f" — {html.escape(proof['law_doc'])}" if proof["law_doc"] else ""
                proof_html = f"{law_link}{doc_note}"
            off = ""
            if r.get("off"):
                off = f"<div class='pdg-off'><strong>{sw_html('st.pdg_why_off')}</strong> {html.escape(r.get('off_reason') or 'off')}</div>"
            items.append(
                f"<article class='pdg-row{' pdg-row-off' if r.get('off') else ''}' id='pdg-{html.escape(r['key'])}'>"
                f"<div class='pdg-head'><span class='pdg-name'>{html.escape(r['name'])}</span>"
                f"{_pdg_status_badge(r['status'])}</div>"
                f"<div class='pdg-nums'>"
                f"<div><span class='lbl'>predicted</span>{_pred(r)}</div>"
                f"<div><span class='lbl'>measured</span>{_meas(r)} <span class='meta-line'>{pdg_ids}</span></div>"
                f"<div><span class='lbl'>deviation</span>{_dot_axis(_dev(r), bool(r.get('off')))} {html.escape(_dev_text(r))}</div>"
                f"</div>"
                f"<div class='pdg-law'>\\({html.escape(r['law'])}\\)</div>"
                f"{off}"
                f"<div class='pdg-test'><span class='lbl'>proof</span>{proof_html}</div>"
                f"</article>")
        sub_idx = len(row_blocks) + 1
        row_blocks.append(f"<h3><span class='num'>3.{sub_idx}</span> {html.escape(heading)} ({len(members)})</h3><div class='pdg-rows'>{''.join(items)}</div>")

    overview = []
    for r in sorted((r for r in rows if _dev(r) is not None), key=lambda r: _dev(r)):
        overview.append(
            f"<a class='ov-row ov-{html.escape(r['status'].replace(' ', '-').replace('%', 'pc'))}' href='#pdg-{html.escape(r['key'])}'>"
            f"<span class='ov-name'>{html.escape(r['name'])}</span>{_dot_axis(_dev(r), bool(r.get('off')))}"
            f"<span class='ov-val'>{html.escape(_dev_text(r).split(' · ')[0])}</span></a>")

    missing_trs = "".join(
        f"<tr><td><code>{html.escape(m['pdgid'])}</code></td>"
        f"<td>{html.escape(m['name'])}</td>"
        f"<td>{html.escape(m.get('missing_reason') or '')}</td></tr>"
        for m in missing
    )

    no_val_trs = []
    for nv in no_val:
        pred_num = _fmt_pdg_num(float(nv["predicted"]))
        if nv.get("exact") and nv["exact"] != pred_num:
            pred_html = f"<code>{html.escape(str(nv['exact']))}</code> ({html.escape(pred_num)})"
        else:
            pred_html = html.escape(pred_num)
        no_val_trs.append(
            f"<tr><td>{html.escape(nv['name'])}</td>"
            f"<td>\\({html.escape(nv['law'])}\\)</td>"
            f"<td class='num'>{pred_html}</td>"
            f"<td>{html.escape(nv.get('why') or '')}</td></tr>"
        )

    laws_obs = (sb_data or {}).get("laws_observations") or build_scoreboard.build_laws_and_observations_data(ROOT)
    ls = laws_obs["laws"]["summary"]
    os_ = laws_obs["observations"]["summary"]
    body = f"""
<header class="hero">
  <h1>{html.escape(pdg.get('title') or sw('st.pdg_title'))}</h1>
  <p class="lead">{sw_html('st.pdg_lead')} (<code>physics.observer.particles.pdg_views</code>, <code>physics.data.pdg</code>)</p>
  <p class="meta-line">Data: <a href="pdg.json">pdg.json</a> · <a href="../sheets/pdg.json">sheets/pdg.json</a></p>
</header>
{build_scoreboard.render_dataset_scoreboard_panel(sb_data, "pdg") if sb_data else ""}

<div class="table-scroll"><table class="data summary-table">
  <thead><tr><th>Summary</th><th class="num">Value</th><th>Detail</th></tr></thead>
  <tbody>
    <tr><td>Rows</td><td class="num">{pdg['row_count']}</td><td>{sw_html('st.pdg_comp_detail')}</td></tr>
    <tr><td>Within error</td><td class="num">{pdg['within_error_count']}</td><td>|pull| ≤ 1</td></tr>
    <tr><td>{sw_html('st.pdg_within_pct', pct='1%')}</td><td class="num">{pdg['within_1pct_count']}</td><td>|rel. error| ≤ 1%</td></tr>
    <tr><td>Within limit</td><td class="num">{pdg['within_limit_count']}</td><td>{sw_html('st.pdg_above_lim')}</td></tr>
    <tr><td>Off</td><td class="num">{pdg['off_count']}</td><td>{sw_html('st.pdg_kept_marked')}</td></tr>
    <tr><td>Headline coverage</td><td class="num">{pdg['covered_count']} / {pdg['measured_count']}</td><td>{sw_html('st.pdg_cov_detail', pct=f"{pdg['coverage'] * 100:.1f}%", not_off=pdg['covered_not_off_count'], meas=pdg['measured_count'])}</td></tr>
    <tr><td>{sw_html('st.med_rel_err')}</td><td class="num">{med_str}</td><td>{sw_html('st.pdg_not_off_detail')}</td></tr>
  </tbody>
</table></div>

<h2><span class="num">2</span> {sw_html('st.pdg_glance')}</h2>
<figure class="pdg-figure" id="pdg-glance">
  <div class="ov-axis-head">
    <span>Comparison</span>
    <span class="ov-axis-ticks"><span>1 ppm</span><span>10<sup>−4</sup></span><span>1%</span><span>100%</span></span>
    <span class="ov-val">Deviation</span>
  </div>
  <div class="ov">{''.join(overview)}</div>
  <figcaption>{sw_html('st.pdg_figcap', fig_n=1)}</figcaption>
</figure>

<h2><span class="num">3</span> {sw_html('st.pdg_comparisons')}</h2>
<div id="pdg-rows">{''.join(row_blocks)}</div>

<h2><span class="num">4</span> {sw_html('st.pdg_missing', count=len(missing))}</h2>
<div class="table-scroll"><table class="data" id="pdg-missing">
  <thead><tr><th>PDG id</th><th>Quantity</th><th>Reason</th></tr></thead>
  <tbody>{missing_trs}</tbody>
</table></div>

<h2><span class="num">5</span> {sw_html('st.pdg_no_val', count=len(no_val))}</h2>
<div class="table-scroll"><table class="data" id="pdg-no-value">
  <thead><tr><th>Quantity</th><th>Law</th><th class="num">Predicted</th><th>Note</th></tr></thead>
  <tbody>{''.join(no_val_trs)}</tbody>
</table></div>
"""
    return render_page(f"PDG status — {SITE_TITLE}", body, mathjax=True, subbar=status_subnav("pdg"))


def render_codata_html(sb_data: dict) -> str:
    ds = sb_data["datasets"]["codata"]
    s = ds["summary"]
    laws_obs = (sb_data or {}).get("laws_observations") or build_scoreboard.build_laws_and_observations_data(ROOT)
    ls = laws_obs["laws"]["summary"]
    os_ = laws_obs["observations"]["summary"]
    body = f"""
<header class="hero">
  <h1>{sw_html('st.codata_title')}</h1>
  <p class="lead">{sw_html('st.codata_lead', edition=ds['edition'])} (<code>physics.data.codata</code>)</p>
  <p class="meta-line">Data: <a href="scoreboard.json">scoreboard.json</a> · Entries: {s['total']}</p>
</header>
{build_scoreboard.render_dataset_scoreboard_panel(sb_data, "codata")}
"""
    return render_page(f"CODATA status — {SITE_TITLE}", body, mathjax=False, subbar=status_subnav("codata"))


def render_planck_html(sb_data: dict) -> str:
    ds = sb_data["datasets"]["planck"]
    s = ds["summary"]
    laws_obs = (sb_data or {}).get("laws_observations") or build_scoreboard.build_laws_and_observations_data(ROOT)
    ls = laws_obs["laws"]["summary"]
    os_ = laws_obs["observations"]["summary"]
    body = f"""
<header class="hero">
  <h1>{sw_html('st.planck_title')}</h1>
  <p class="lead">{sw_html('st.planck_lead', edition=ds['edition'])} (<code>physics.data.planck</code>)</p>
  <p class="meta-line">Data: <a href="scoreboard.json">scoreboard.json</a> · Entries: {s['total']}</p>
</header>
{build_scoreboard.render_dataset_scoreboard_panel(sb_data, "planck")}
"""
    return render_page(f"Planck status — {SITE_TITLE}", body, mathjax=False, subbar=status_subnav("planck"))


_STATE_FILTER_JS = """\
<script>
(function () {
  var body = document.getElementById("filter-list");
  var bar = document.getElementById("filter-bar");
  var msg = document.getElementById("filter-msg");
  var resetBtn = document.getElementById("filter-reset");
  if (!body || !bar || !msg) return;
  var rows = Array.prototype.slice.call(body.querySelectorAll("article.pdg-row[data-state]"));
  var chaps = Array.prototype.slice.call(body.querySelectorAll("section.chapter-group"));
  var btns = Array.prototype.slice.call(document.querySelectorAll("[data-filter-state]"));
  var aliases = {};
  try { aliases = JSON.parse(body.getAttribute("data-aliases") || "{}"); } catch (e) {}
  var labels = {};
  btns.forEach(function (b) {
    var st = b.getAttribute("data-filter-state");
    var lbl = b.getAttribute("data-filter-label");
    if (st && lbl) labels[st] = lbl;
  });
  var active = "all";
  function matches(rowState, slug) {
    if (!slug || slug === "all") return true;
    var list = aliases[slug];
    if (list && list.indexOf(rowState) !== -1) return true;
    return rowState === slug;
  }
  function clearOpen() {
    rows.forEach(function (r) {
      r.classList.remove("is-open");
      r.removeAttribute("data-open");
    });
  }
  function expandChapter(row) {
    var sec = row.closest ? row.closest("section.chapter-group") : null;
    if (!sec) return;
    sec.hidden = false;
    var btn = sec.querySelector(".sec-toggle");
    if (btn && btn.getAttribute("aria-expanded") === "false") {
      btn.click();
    }
  }
  function openRow(row) {
    clearOpen();
    if (!row) return;
    row.hidden = false;
    expandChapter(row);
    row.classList.add("is-open");
    row.setAttribute("data-open", "true");
    Array.prototype.slice.call(row.querySelectorAll("details")).forEach(function (d) {
      d.open = true;
    });
    var scrollNow = function () {
      expandChapter(row);
      try {
        row.scrollIntoView({ block: "start", behavior: "instant" });   // lands below the bars (html scroll-padding-top)
      } catch (e) {
        try { row.scrollIntoView(); } catch (e2) {}
      }
    };
    scrollNow();
    if (typeof requestAnimationFrame === "function") {
      requestAnimationFrame(scrollNow);
    }
  }
  function apply(slug, syncHash) {
    var target = (slug || "all").toLowerCase();
    if (target !== "all" && !labels[target] && !aliases[target] && !rows.some(function (r) { return r.getAttribute("data-state") === target; })) {
      target = "all";
    }
    active = target;
    var shown = 0;
    rows.forEach(function (r) {
      var ok = matches(r.getAttribute("data-state"), target);
      r.hidden = !ok;
      if (ok) shown += 1;
    });
    chaps.forEach(function (sec) {
      var cnt = sec.querySelectorAll("article.pdg-row[data-state]:not([hidden])").length;
      sec.hidden = (cnt === 0);
      var nEl = sec.querySelector(".chap-count");
      if (nEl) nEl.textContent = "(" + cnt + ")";
    });
    btns.forEach(function (b) {
      var on = (b.getAttribute("data-filter-state") === target && target !== "all") || (target === "all" && b.getAttribute("data-filter-state") === "all");
      b.classList.toggle("is-active", on);
      b.setAttribute("aria-pressed", on ? "true" : "false");
      var tr = b.closest("tr");
      if (tr) tr.classList.toggle("is-active", on);
    });
    if (target === "all") {
      bar.hidden = true;
      msg.textContent = "";
    } else {
      bar.hidden = false;
      var lbl = labels[target] || target.replace(/-/g, " ");
      msg.textContent = (bar.getAttribute("data-fmt") || "{shown}/{total}: {label}")
        .replace("{shown}", String(shown))
        .replace("{total}", String(rows.length))
        .replace("{label}", lbl);
    }
    if (syncHash) {
      clearOpen();
      var nextHash = target === "all" ? "" : "#state=" + encodeURIComponent(target);
      if (nextHash) {
        if (location.hash !== nextHash) history.replaceState(null, "", nextHash);
      } else if (location.hash) {
        history.replaceState(null, "", location.pathname + location.search);
      }
    }
  }
  function readStateHash() {
    var m = /^#state=([A-Za-z0-9_-]+)/i.exec(location.hash || "");
    return m ? decodeURIComponent(m[1]).toLowerCase() : null;
  }
  function findAnchorRow(rawHash) {
    if (!rawHash || /^#state=/i.test(rawHash)) return null;
    var id = rawHash.charAt(0) === "#" ? rawHash.slice(1) : rawHash;
    if (!id) return null;
    var el = document.getElementById(id);
    if (!el) {
      try { el = document.getElementById(decodeURIComponent(id)); } catch (e) {}
    }
    if (el && el.classList && el.classList.contains("pdg-row") && body.contains(el)) {
      return el;
    }
    return null;
  }
  function syncFromHash() {
    var st = readStateHash();
    if (st !== null) {
      clearOpen();
      apply(st, false);
      return;
    }
    var row = findAnchorRow(location.hash || "");
    apply("all", false);
    if (row) {
      openRow(row);
    } else {
      clearOpen();
    }
  }
  document.addEventListener("click", function (ev) {
    var el = ev.target && ev.target.closest ? ev.target.closest("[data-filter-state]") : null;
    if (!el) return;
    ev.preventDefault();
    var target = el.getAttribute("data-filter-state") || "all";
    var next = (target !== "all" && target === active) ? "all" : target;
    apply(next, true);
  });
  if (resetBtn) {
    resetBtn.addEventListener("click", function (ev) {
      ev.preventDefault();
      apply("all", true);
    });
  }
  window.addEventListener("hashchange", syncFromHash);
  syncFromHash();
})();
</script>"""


def render_laws_html(laws_data: dict) -> str:
    s = laws_data["summary"]
    chapters_html = []
    for idx, ch in enumerate(laws_data["chapters"], 1):
        chap_slug = re.sub(r"[^a-z0-9]+", "-", ch["chapter"].lower()).strip("-") or f"chapter-{idx}"
        items = []
        for e in ch["entries"]:
            fl = e["fill"]
            if fl == 3:
                row_cls, badge_cls = "pdg-row", "badge-ok"
            elif fl == 2:
                row_cls, badge_cls = "pdg-row pdg-row-part", "badge-lean"
            elif fl == 1:
                row_cls, badge_cls = "pdg-row pdg-row-part", "badge-comp"
            else:
                row_cls, badge_cls = "pdg-row pdg-row-open", "badge"
            rid = html.escape(e["id"])
            state_slug = html.escape(e.get("fill_slug") or {3: "whole", 2: "part-proven", 1: "computed", 0: "open"}[fl])
            rec_html = (
                f"<code>{rid}</code>"
                if e["id"].startswith("CRY-NEW-")
                else f"<a href='../claims/{rid}.html'><code>{rid}</code></a>"
            )
            parts_str = (
                f"{e['parts_count']} ({e['parts_proven']} proven)"
                if e["parts_count"]
                else "—"
            )
            sec_html = (
                f"<a href='{html.escape(book_href(e['section'], '../'))}'>{html.escape(e['section_short'])}</a>"
                if e["section"]
                else "—"
            )
            proof_parts = []
            if e["lean_url"]:
                proof_parts.append(f"<a href='{html.escape(e['lean_url'])}'><code>{html.escape(e['lean_label'])}</code></a>")
            for tl in e.get("tests") or []:
                proof_parts.append(f"<a href='{html.escape(tl['url'])}'><code>{html.escape(tl['label'])}</code></a>")
            proof_html = " · ".join(proof_parts) if proof_parts else "—"
            papers_html = html.escape(e["papers"]) if e.get("papers") else "—"
            note_html = (
                f"<div class='pdg-test'><span class='lbl'>{sw_html('st.lbl_summary')}</span>{html.escape(e['summary_text'])}</div>"
                if e.get("summary_text")
                else ""
            )
            items.append(
                f"<article class='{row_cls}' id='law-{rid}' data-state='{state_slug}' data-chapter='{html.escape(chap_slug)}'>"
                f"<div class='pdg-head'><span class='pdg-name'>{html.escape(e['name'])}</span>"
                f"<span class='badge {badge_cls}'>{html.escape(e['fill_label'])}</span></div>"
                f"<div class='pdg-nums'>"
                f"<div><span class='lbl'>{sw_html('st.lbl_record')}</span>{rec_html}</div>"
                f"<div><span class='lbl'>{sw_html('st.lbl_parts')}</span>{html.escape(parts_str)}</div>"
                f"<div><span class='lbl'>{sw_html('st.lbl_section')}</span>{sec_html}</div>"
                f"<div><span class='lbl'>{sw_html('st.lbl_lean')}</span>{proof_html}</div>"
                f"</div>"
                f"{note_html}"
                f"<div class='pdg-test'><span class='lbl'>{sw_html('st.lbl_papers')}</span>{papers_html}</div>"
                f"</article>"
            )
        chapters_html.append(
            f"<section class='chapter-group' data-chapter='{html.escape(chap_slug)}'>"
            f"<h2><span class='num'>{idx}</span> {html.escape(ch['chapter'])} <span class='chap-count'>({len(ch['entries'])})</span></h2>"
            f"<div class='pdg-rows'>{''.join(items)}</div>"
            f"</section>"
        )
    bar_html = build_scoreboard._reg_bar_html(s["whole"], s["in_part"], s["open"], s["total"])
    summary_specs = (
        ("whole", sw("st.law_whole"), s["whole"]),
        ("part-proven", sw("st.law_part_proven"), s["part_proven"]),
        ("computed", sw("st.law_computed"), s["computed"]),
        ("open", sw("st.law_open"), s["open"]),
    )
    summary_rows = "".join(
        f'<tr><td><a class="state-filter" href="#state={slug}" data-filter-state="{slug}" '
        f'data-filter-label="{html.escape(lbl)}" aria-pressed="false">{html.escape(lbl)}</a></td>'
        f'<td class="num"><a class="state-filter" href="#state={slug}" data-filter-state="{slug}" '
        f'data-filter-label="{html.escape(lbl)}" aria-pressed="false">{cnt}</a></td></tr>'
        for slug, lbl, cnt in summary_specs
    )
    all_lbl = sw("st.filter_all")
    aliases_json = html.escape(json.dumps({"in-part": ["part-proven", "computed"]}, separators=(",", ":")))
    body = f"""
<header class="hero">
  <h1>{sw_html('st.laws_title')}</h1>
  <p class="lead">{sw_html('st.laws_lead')}</p>
  <p class="meta-line">Data: <a href="laws.json">laws.json</a></p>
</header>
{bar_html}
<div class="table-scroll"><table class="data summary-table">
  <thead><tr><th>{sw_html('st.lbl_fill')}</th><th class="num">Count</th></tr></thead>
  <tbody>
    {summary_rows}
    <tr><td><a class="state-filter is-active" href="#state=all" data-filter-state="all" data-filter-label="{html.escape(all_lbl)}" aria-pressed="true">{html.escape(all_lbl)}</a></td><td class="num"><a class="state-filter" href="#state=all" data-filter-state="all" data-filter-label="{html.escape(all_lbl)}">{s['total']}</a></td></tr>
  </tbody>
</table></div>
<div id="filter-bar" class="filter-bar" data-fmt="{sw_html('st.filter_showing', shown='{shown}', total='{total}', label='{label}')}" hidden>
  <span id="filter-msg"></span>
  <a id="filter-reset" class="sb-btn" href="#state=all">{sw_html('st.filter_reset')}</a>
</div>
<div id="filter-list" data-aliases="{aliases_json}">
{''.join(chapters_html)}
</div>
{_STATE_FILTER_JS}
"""
    return render_page(f"Laws — {SITE_TITLE}", body, mathjax=False, subbar=status_subnav("laws"))


def render_observations_html(obs_data: dict) -> str:
    s = obs_data["summary"]
    bst = s["by_state"]
    chapters_html = []
    for idx, ch in enumerate(obs_data["chapters"], 1):
        chap_slug = re.sub(r"[^a-z0-9]+", "-", ch["chapter"].lower()).strip("-") or f"chapter-{idx}"
        items = []
        for e in ch["entries"]:
            st = e["state"]
            if st in ("filled", "escaped"):
                row_cls, badge_cls = "pdg-row", "badge-ok"
            elif st == "part":
                row_cls, badge_cls = "pdg-row pdg-row-part", "badge-comp"
            elif st in ("different", "not_evaded", "broken"):
                row_cls, badge_cls = "pdg-row pdg-row-off", "badge-warn"
            else:
                row_cls, badge_cls = "pdg-row pdg-row-open", "badge"
            eid = html.escape(e["id"])
            state_slug = html.escape(e.get("state_slug") or st.replace("_", "-"))
            rec_links = []
            for r in e.get("records") or []:
                re_id = html.escape(r)
                if r.startswith("CRY-NEW-"):
                    rec_links.append(f"<code>{re_id}</code>")
                else:
                    rec_links.append(f"<a href='../claims/{re_id}.html'><code>{re_id}</code></a>")
            rec_html = " · ".join(rec_links) if rec_links else "—"
            test_links = [
                f"<a href='{html.escape(tl['url'])}'><code>{html.escape(tl['label'])}</code></a>"
                for tl in (e.get("tests") or [])
            ]
            test_html = " · ".join(test_links) if test_links else "—"
            sec_html = (
                f"<a href='{html.escape(book_href(e['section'], '../'))}'>{html.escape(e['section_short'])}</a>"
                if e["section"]
                else "—"
            )
            papers_html = html.escape(e["papers"]) if e.get("papers") else "—"
            note_html = (
                f"<div class='pdg-test'><span class='lbl'>{sw_html('st.lbl_summary')}</span>{html.escape(e['summary_text'])}</div>"
                if e.get("summary_text")
                else ""
            )
            badge_sfx = f" ({sw('st.obs_state_from_test')})" if e.get("test_derived") else ""
            items.append(
                f"<article class='{row_cls}' id='{eid}' data-state='{state_slug}' data-chapter='{html.escape(chap_slug)}'>"
                f"<div class='pdg-head'><span class='pdg-name'>{html.escape(e['name'])}</span>"
                f"<span class='badge {badge_cls}'>{html.escape(e['state_label'])}{html.escape(badge_sfx)}</span></div>"
                f"<div class='pdg-nums'>"
                f"<div><span class='lbl'>{sw_html('st.lbl_record')}</span><a href='../claims/{eid}.html'><code>{eid}</code></a>"
                f"{(' · ' + rec_html) if rec_links else ''}</div>"
                f"<div><span class='lbl'>{sw_html('st.lbl_test')}</span>{test_html}</div>"
                f"<div><span class='lbl'>{sw_html('st.lbl_section')}</span>{sec_html}</div>"
                f"<div><span class='lbl'>{sw_html('st.lbl_tier')}</span>{html.escape(str(e.get('tier') or '—'))}</div>"
                f"</div>"
                f"{note_html}"
                f"<div class='pdg-test'><span class='lbl'>{sw_html('st.lbl_papers')}</span>{papers_html}</div>"
                f"</article>"
            )
        chapters_html.append(
            f"<section class='chapter-group' data-chapter='{html.escape(chap_slug)}'>"
            f"<h2><span class='num'>{idx}</span> {html.escape(ch['chapter'])} <span class='chap-count'>({len(ch['entries'])})</span></h2>"
            f"<div class='pdg-rows'>{''.join(items)}</div>"
            f"</section>"
        )
    bar_html = build_scoreboard._reg_bar_html(s["reached"], s["in_part"], s["open"], s["total"])
    state_rows_parts = []
    for k in build_scoreboard._EST_STATE_ORDER:
        cnt = int(bst.get(k, 0))
        if cnt <= 0:
            continue
        slug = k.replace("_", "-")
        lbl = sw(f"st.obs_{k}")
        state_rows_parts.append(
            f'<tr><td><a class="state-filter" href="#state={slug}" data-filter-state="{slug}" '
            f'data-filter-label="{html.escape(lbl)}" aria-pressed="false">{html.escape(lbl)}</a></td>'
            f'<td class="num"><a class="state-filter" href="#state={slug}" data-filter-state="{slug}" '
            f'data-filter-label="{html.escape(lbl)}" aria-pressed="false">{cnt}</a></td></tr>'
        )
    all_lbl = sw("st.filter_all")
    aliases_obj = {
        "reached": ["filled", "escaped"],
        "not-reached": ["different", "not-evaded", "evaded", "broken", "undecided", "hollow"],
        "no-go-holds": ["not-evaded"],
    }
    aliases_json = html.escape(json.dumps(aliases_obj, separators=(",", ":")))
    body = f"""
<header class="hero">
  <h1>{sw_html('st.obs_title')}</h1>
  <p class="lead">{sw_html('st.obs_lead')}</p>
  <p class="meta-line">Data: <a href="observations.json">observations.json</a></p>
</header>
{bar_html}
<div class="table-scroll"><table class="data summary-table">
  <thead><tr><th>{sw_html('st.lbl_state')}</th><th class="num">Count</th></tr></thead>
  <tbody>
    {''.join(state_rows_parts)}
    <tr><td><a class="state-filter is-active" href="#state=all" data-filter-state="all" data-filter-label="{html.escape(all_lbl)}" aria-pressed="true">{html.escape(all_lbl)}</a></td><td class="num"><a class="state-filter" href="#state=all" data-filter-state="all" data-filter-label="{html.escape(all_lbl)}">{s['total']}</a></td></tr>
  </tbody>
</table></div>
<div id="filter-bar" class="filter-bar" data-fmt="{sw_html('st.filter_showing', shown='{shown}', total='{total}', label='{label}')}" hidden>
  <span id="filter-msg"></span>
  <a id="filter-reset" class="sb-btn" href="#state=all">{sw_html('st.filter_reset')}</a>
</div>
<div id="filter-list" data-aliases="{aliases_json}">
{''.join(chapters_html)}
</div>
{_STATE_FILTER_JS}
"""
    return render_page(f"Observations — {SITE_TITLE}", body, mathjax=False, subbar=status_subnav("observations"))


def render_status_index(iaea: dict, nist: dict, pdg: dict, open_data: dict, history: list[dict], ver: str, sb_data: dict | None = None) -> str:
    nist_med = f"{nist['median_rel_err'] * 100:.1f}%" if nist["median_rel_err"] is not None else "n/a"
    pdg_med = f"{pdg['median_rel_err_not_off'] * 100:.3f}%" if pdg.get("median_rel_err_not_off") is not None else "n/a"
    _, iaea_short_note = _iaea_prices_note(iaea)
    trend_svg = render_trend_svg(history)

    sec_blocks = []
    for s in open_data["sections"]:
        key = s["key"]
        sec_link = (
            f"<a href='../s/{html.escape(key)}.html'>{html.escape(s['short'])}</a>"
            if key != "no-section"
            else html.escape(s["short"])
        )
        def _claim_ref(rid: str, new_map: bool = False) -> str:
            if rid.startswith("CRY-NEW-"):
                return f"<code>{html.escape(rid)}</code>"
            if new_map:
                return f"<a href='../claims/{html.escape(rid)}.html'>{html.escape(rid)}</a>"
            return f"<a href='../progress.html#{html.escape(rid)}'>{html.escape(rid)}</a>"

        rows = []
        for d in s["open_debts"]:
            rows.append(
                f"<li><span class='badge badge-warn'>debt</span> {_claim_ref(d['id'], bool(d.get('new_map')))} "
                f"{html.escape(d['title'])}</li>"
            )
        for e in s["established_unreached"]:
            state_label = sw(f"st.obs_{e['state']}") if f"st.obs_{e['state']}" in ("st.obs_filled", "st.obs_escaped", "st.obs_part", "st.obs_different", "st.obs_evaded", "st.obs_not_evaded", "st.obs_undecided", "st.obs_broken", "st.obs_hollow") else e["state"].replace("_", " ")
            eid = html.escape(e["id"])
            rows.append(
                f"<li><span class='badge badge-warn'>{sw_html('st.open_obs_badge', state=state_label)}</span> "
                f"<a href='../claims/{eid}.html'>{eid}</a> {html.escape(e['name'])}</li>"
            )
        sec_idx = len(sec_blocks) + 1
        sec_blocks.append(f"<h3><span class='num'>2.{sec_idx}</span> {sec_link}</h3><ul>{''.join(rows)}</ul>")

    glances_html = build_scoreboard.render_glances_section(sb_data, href_prefix="") if sb_data else ""
    nist_parts_idx = ((sb_data or {}).get("datasets", {}).get("nist", {}) or {}).get("nist_parts")
    nist_cfg_rate = f"{nist['config_match_rate'] * 100:.1f}%"
    if nist_parts_idx:
        hp_idx = nist_parts_idx["hydrogen"]
        hfp_idx = nist_parts_idx["hf_ionization"]
        nist_door_ps = (
            f"<p>{sw_html('st.nist_h_card', count=hp_idx['count'], med=build_scoreboard._fmt_rel(hp_idx['median']), within=hp_idx['within_error'])}</p>\n"
            f"    <p>{sw_html('st.nist_hf_card', hf_count=hfp_idx['count'], hf_med=build_scoreboard._fmt_pct(hfp_idx['median']), exact=nist['config_exact_count'], total=nist['config_covered_count'], rate=nist_cfg_rate)}</p>"
        )
    else:
        nist_cov_pct = f"{nist['coverage'] * 100:.1f}%"
        nist_door_ps = (
            f"<p>{sw_html('st.nist_card', exact=nist['config_exact_count'], total=nist['config_covered_count'], rate=nist_cfg_rate, cov=nist_cov_pct, med=nist_med)}</p>"
        )
    laws_obs = (sb_data or {}).get("laws_observations") or build_scoreboard.build_laws_and_observations_data(ROOT)
    ls = laws_obs["laws"]["summary"]
    os_ = laws_obs["observations"]["summary"]
    body = f"""
<header class="hero">
  <h1>{sw_html('st.index_title')}</h1>
  <p class="lead">{sw_html('st.index_lead')}</p>
  <p class="meta-line">Version <code>{html.escape(ver)}</code> · <a href="{SITE_BASE_URL}/status/"><code>{SITE_BASE_URL}/status/</code></a></p>
</header>
{glances_html}
<section class="doors">
  <article class="door">
    <h2>{sw_html('sb.ds_pdg_title')}</h2>
    <p>{sw_html('st.pdg_card', cov_n=pdg['covered_count'], meas_n=pdg['measured_count'], cov_pct=f"{pdg['coverage'] * 100:.1f}%", not_off=pdg['covered_not_off_count'], within=pdg['within_error_count'], w1=pdg['within_1pct_count'], wlim=pdg['within_limit_count'], off=pdg['off_count'])} · {sw_html('st.med_rel_err')}: {pdg_med}.</p>
    <div class="links"><a href="pdg.html">{sw_html('st.pdg_open')}</a> · <a href="pdg.json">pdg.json</a></div>
  </article>

  <article class="door">
    <h2>{sw_html('sb.ds_iaea_title')}</h2>
    <p>{sw_html('st.iaea_card', count=iaea['measured_count'], cov=f"{iaea['coverage'] * 100:.1f}%", med=f"{iaea['median_rel_err'] * 100:.3f}%", mae=f"{iaea['mean_abs_err_MeV']:.3f}", note=iaea_short_note)}</p>
    <div class="links"><a href="iaea.html">{sw_html('st.iaea_open')}</a> · <a href="iaea.json">iaea.json</a></div>
  </article>

  <article class="door">
    <h2>{sw_html('sb.ds_nist_title')}</h2>
    {nist_door_ps}
    <div class="links"><a href="nist.html">{sw_html('st.nist_open')}</a> · <a href="nist.json">nist.json</a></div>
  </article>

  <article class="door">
    <h2>{sw_html('sb.ds_codata_title')}</h2>
    <p>{sw_html('st.codata_card', edition=(sb_data or {}).get('editions', {}).get('codata', 'CODATA 2022'), total=((sb_data or {}).get('datasets', {}).get('codata', {}).get('summary', {}).get('total', 0)))}</p>
    <div class="links"><a href="codata.html">{sw_html('st.codata_open')}</a> · <a href="scoreboard.json">scoreboard.json</a></div>
  </article>

  <article class="door">
    <h2>{sw_html('sb.ds_planck_title')}</h2>
    <p>{sw_html('st.planck_card', edition=(sb_data or {}).get('editions', {}).get('planck', 'Planck 2018'), total=((sb_data or {}).get('datasets', {}).get('planck', {}).get('summary', {}).get('total', 0)))}</p>
    <div class="links"><a href="planck.html">{sw_html('st.planck_open')}</a> · <a href="scoreboard.json">scoreboard.json</a></div>
  </article>

  <article class="door">
    <h2>{sw_html('sb.laws_title')}</h2>
    <p>{sw_html('st.laws_card', total=ls['total'], whole=ls['whole'], part_proven=ls['part_proven'], computed=ls['computed'], open=ls['open'])}</p>
    <div class="links"><a href="laws.html">{sw_html('st.laws_open')}</a> · <a href="laws.json">laws.json</a></div>
  </article>

  <article class="door">
    <h2>{sw_html('sb.obs_title')}</h2>
    <p>{sw_html('st.obs_card', total=os_['total'], reached=os_['reached'], in_part=os_['in_part'], open=os_['open'])}</p>
    <div class="links"><a href="observations.html">{sw_html('st.obs_open')}</a> · <a href="observations.json">observations.json</a></div>
  </article>
</section>

<section class="chart-box">
  <h2><span class="num">1</span> {sw_html('st.trend_title')}</h2>
  {trend_svg}
  <p class="meta-line">{sw_html('st.trend_note', count=len(history))} <a href="history.json">history.json</a></p>
</section>

<h2><span class="num">2</span> {sw_html('st.open_title')}</h2>
<div class="table-scroll"><table class="data summary-table">
  <thead><tr><th>Summary</th><th class="num">Value</th><th>Detail</th></tr></thead>
  <tbody>
    <tr><td>{sw_html('st.open_debts')}</td><td class="num">{open_data['open_debts_count']}</td><td>{sw_html('st.open_debts_detail', all=open_data['open_debts_all'])}</td></tr>
    <tr><td>{sw_html('st.open_est')}</td><td class="num">{open_data['established_unreached_count']}</td><td>{sw_html('st.open_est_detail', total=open_data['established_total'])}</td></tr>
    <tr><td>{sw_html('st.open_secs')}</td><td class="num">{len(open_data['sections'])}</td><td>{sw_html('st.open_secs_detail')}</td></tr>
  </tbody>
</table></div>
<p class="meta-line"><a href="open.json">open.json</a></p>
{''.join(sec_blocks)}
"""
    return render_page(f"Status — {SITE_TITLE}", body, subbar=status_subnav("status-index"))


def main(argv: list[str] | None = None) -> int:
    ap = argparse.ArgumentParser(description=__doc__.splitlines()[0])
    ap.add_argument("--root", default=ROOT)
    ap.add_argument("--out", default=None)
    ap.add_argument("--version", default=None, help="Version label for the status page and current snapshot")
    ap.add_argument("--no-hf", action="store_true", help="Skip Hartree-Fock Z=1..18 solve")
    a = ap.parse_args(argv)

    root = os.path.abspath(a.root)
    out_dir = os.path.abspath(a.out or os.path.join(root, "site", "status"))
    os.makedirs(out_dir, exist_ok=True)
    ver = a.version or site_version(root)

    iaea = build_iaea_data()
    nist = build_nist_data(root, include_hf=not a.no_hf)
    pdg = build_pdg_data(root)
    sb_data = build_scoreboard.build_scoreboard_data(root)
    open_data = build_open_problems_data(root)
    snap = make_snapshot(ver, iaea, nist, pdg, open_data)
    history = build_history(root, snap)

    laws_obs = sb_data.get("laws_observations") or build_scoreboard.build_laws_and_observations_data(root)
    for name, data in (
        ("iaea.json", iaea),
        ("nist.json", nist),
        ("pdg.json", pdg),
        ("scoreboard.json", sb_data),
        ("laws.json", laws_obs["laws"]),
        ("observations.json", laws_obs["observations"]),
        ("open.json", open_data),
        ("history.json", history),
    ):
        with open(os.path.join(out_dir, name), "w", encoding="utf-8") as f:
            json.dump(data, f, indent=2)
            f.write("\n")

    with open(os.path.join(out_dir, "iaea.html"), "w", encoding="utf-8") as f:
        f.write(render_iaea_html(iaea, sb_data=sb_data))
    with open(os.path.join(out_dir, "nist.html"), "w", encoding="utf-8") as f:
        f.write(render_nist_html(nist, sb_data=sb_data))
    with open(os.path.join(out_dir, "pdg.html"), "w", encoding="utf-8") as f:
        f.write(render_pdg_html(pdg, root=root, sb_data=sb_data))
    with open(os.path.join(out_dir, "codata.html"), "w", encoding="utf-8") as f:
        f.write(render_codata_html(sb_data))
    with open(os.path.join(out_dir, "planck.html"), "w", encoding="utf-8") as f:
        f.write(render_planck_html(sb_data))
    with open(os.path.join(out_dir, "laws.html"), "w", encoding="utf-8") as f:
        f.write(render_laws_html(laws_obs["laws"]))
    with open(os.path.join(out_dir, "observations.html"), "w", encoding="utf-8") as f:
        f.write(render_observations_html(laws_obs["observations"]))
    with open(os.path.join(out_dir, "index.html"), "w", encoding="utf-8") as f:
        f.write(render_status_index(iaea, nist, pdg, open_data, history, ver, sb_data=sb_data))

    print(
        f"build_status: wrote {out_dir} "
        f"(IAEA {iaea['covered_count']}/{iaea['measured_count']} med={iaea['median_rel_err']*100:.3f}%, "
        f"NIST cfg {nist['config_exact_count']}/{nist['config_covered_count']}, "
        f"PDG {pdg['covered_count']}/{pdg['measured_count']} [{pdg['covered_not_off_count']} not off], "
        f"open debts {open_data['open_debts_count']}, established results not yet reached {open_data['established_unreached_count']})"
    )
    return 0


if __name__ == "__main__":
    sys.exit(main())
