#!/usr/bin/env python3
"""procedure: the method's one source (procedure/rules.toml) as data, its renderings, and the readings the tools share.

    rules()               the rules, in order: number, private, short, title, why, statement, text, held_by, discipline, tool
    method_lines()        the method's three steps, described (targets as tests first; seen failing, then green; a
                          target not reached an expected failure)
    failed_prediction()   the line on a prediction that failed
    render_short()        the method's steps and each rule's short line
    render_method()       METHOD.md: the opening and the steps, then each rule with why it exists, what it means and
                          what holds it
    lab_notes_missing(t)  the sections a run's lab notes lack: searched first, predictions (before results), results, slips
    private_firm_count()  how many firm rules the private list holds, or None when it is not on this machine
    private_rule_numbers() the private list's rule numbers, in order, or None
    private_four_lines()  the private list's four lines (its first three say the method's steps as instructions; its
                          fourth belongs to the private setup), or None
    private_heading()     the private list's bold line above its four lines, or None

The private list and the private registry are found by a local file outside the repository,
<home>/.config/physics/procedure.toml (keys `procedure` and `registry_tree`), or by the environment variables
PROCEDURE_MD and REGISTRY_TREE; without them the checks that need them are skipped and the brief searches this
repository's scripts/.

    python tools/procedure.py             print the rules and what holds each
    python tools/procedure.py --short     print the method's lines and the short lines (at most 25 lines)
    python tools/procedure.py --method    write METHOD.md from procedure/rules.toml (--check: exit 1 if it differs)
    python tools/procedure.py --lab-notes check the lab notes of every run from 2700 (exit 1 on a gap)
"""
from __future__ import annotations

import os
import re
import sys
import tomllib
from pathlib import Path
from typing import Any

ROOT = Path(__file__).resolve().parents[1]
RULES = ROOT / "procedure" / "rules.toml"
METHOD = ROOT / "METHOD.md"
REPO_URL = "https://github.com/modemuser/physics/blob/main"
METHOD_HEADER = "<!-- generated from procedure/rules.toml by tools/procedure.py --method; do not edit -->"
FIRST_CHECKED_RUN = 2700

# a lab-notes section is a heading (any level) whose words carry these
SECTIONS = (("searched first", r"\bsearch"), ("predictions", r"\bpredict"), ("results", r"\bresult"),
            ("slips", r"\bslip"))


def data() -> dict[str, Any]:
    with RULES.open("rb") as f:
        return tomllib.load(f)


def rules() -> list[dict[str, Any]]:
    return list(data()["rule"])


def method_lines() -> str:
    return str(data()["steps"]).strip()


def failed_prediction() -> str:
    return str(data()["failed_prediction"]).strip()


def held_by(rule: dict[str, Any]) -> list[str]:
    h = rule.get("held_by")
    return [h] if isinstance(h, str) else [str(x) for x in h or []]


def render_short() -> str:
    """The method's steps and one short line a rule, with the pointer to the detail."""
    lines = [method_lines(), ""]
    lines += [f"{r['number']}. {r['short']}" for r in rules()]
    lines += ["", f"{failed_prediction()} Detail: METHOD.md#rule-<n>."]
    return "\n".join(lines) + "\n"


def _check_link(check: str) -> str:
    path, fn = check.split("::")
    return f"[`{Path(path).name}`: `{fn}`]({REPO_URL}/{path})"


def _held_paragraph(checks: list[str], discipline: str = "", tool: str = "") -> str:
    out = []
    if checks:
        out.append("Held by " + ", ".join(_check_link(c) for c in checks) + ".")
    if tool:
        out.append(f"Tool: [`{tool}`]({REPO_URL}/{tool}).")
    if discipline:
        out.append(f"Not yet held by code: {discipline}.")
    return "*" + " ".join(out) + "*" if out else ""


def render_method() -> str:
    """METHOD.md, whole, from procedure/rules.toml; regenerated from it, never edited by hand.

    How the page is written. The method page is the working method seen from outside: the same list, the same items,
    in the same order and with the same numbers, explaining why each rule exists. It is written in "we" and presents
    rather than instructs: a heading says what holds, a paragraph explains it; no heading or paragraph opens with an
    imperative verb. No capitals for emphasis and no line bold as a whole; the method's name, test-driven physics, is
    said once in the opening, under its heading. The page opens with the preface and the intro (rules.toml's
    `preface` and `intro`), then the three steps and the line on failed predictions, with what holds them. Each rule
    then has a short title as its heading ("n. title", at most four words: what the contents list shows), its stating
    sentence (its `short`, word for word in bold) opening its why (`why`: what goes wrong without it, what it
    protects), what it means in practice (`statement` and `text`), and what holds it (`held_by`, `tool`,
    `discipline`). The parts (the code) close the page, each under its short title with its sentence in bold. procedure/README.md says the same; test_procedure.py holds it."""
    d = data()
    para = lambda s: " ".join(str(s).split())                       # noqa: E731
    out = ["# Method", "", METHOD_HEADER, "", para(d["preface"]), "", "## Test-driven physics", "",
           para(d["intro"]), "", method_lines(), "", failed_prediction(), "",
           _held_paragraph([str(c) for c in d.get("lines_held_by", [])], tool=str(d.get("lines_tool", ""))), ""]
    for r in rules():
        n = r["number"]
        out += [f'<a id="rule-{n}"></a>', "", f"## {n}. {r['title']}", "", f"**{para(r['short'])}** {para(r['why'])}", "",
                para(r["statement"]), "", para(r["text"]), "",
                _held_paragraph(held_by(r), str(r.get("discipline", "")), str(r.get("tool", ""))), ""]
    for part in d.get("part", []):
        out += [f"## {part['title']}", "", f"**{para(part['sentence'])}** {str(part['body']).strip()}", ""]
    return "\n".join(out).rstrip() + "\n"


def lab_notes_missing(text: str) -> list[str]:
    """The sections a lab notes text lacks (by heading, case-insensitive, any level), and 'predictions before results'
    when the predictions' heading comes after the results'."""
    heads = [(i, h) for i, h in enumerate(re.findall(r"(?m)^#+\s+(.*)$", text))]
    first: dict[str, int] = {}
    for name, pat in SECTIONS:
        hit = [i for i, h in heads if re.search(pat, h, re.I)]
        if hit:
            first[name] = hit[0]
    out = [name for name, _ in SECTIONS if name not in first]
    if not out and first["predictions"] > first["results"]:
        out.append("predictions before results")
    return out


def run_number(path: str) -> int | None:
    m = re.match(r"sims/run(\d+)(?:/|$)", path)
    return int(m.group(1)) if m else None


def local_config() -> dict[str, str]:
    """The private locations: <home>/.config/physics/procedure.toml, overridden by PROCEDURE_MD and REGISTRY_TREE."""
    cfg: dict[str, str] = {}
    path = Path.home() / ".config" / "physics" / "procedure.toml"
    if path.is_file():
        with path.open("rb") as f:
            cfg = {k: str(v) for k, v in tomllib.load(f).items()}
    for key, env in (("procedure", "PROCEDURE_MD"), ("registry_tree", "REGISTRY_TREE")):
        if os.environ.get(env) is not None:
            cfg[key] = os.environ[env]
    return {k: v for k, v in cfg.items() if v}


def _private_text() -> str | None:
    p = local_config().get("procedure")
    return Path(p).expanduser().read_text() if p and Path(p).expanduser().is_file() else None


def _firm_section(text: str) -> str:
    m = re.search(r"(?ms)^## Firm rules.*?(?=^## Updating this procedure|\Z)", text)
    return m.group(0) if m else ""


def private_firm_count() -> int | None:
    """The numbered lines of the private list's firm rules (the session reminder counts them the same way)."""
    text = _private_text()
    return None if text is None else len(re.findall(r"(?m)^\d+\. ", _firm_section(text)))


def private_rule_numbers() -> list[int] | None:
    """The numbers of the private list's firm rules, in order (the numbered lines of its firm section)."""
    text = _private_text()
    if text is None:
        return None
    m = re.search(r"(?ms)^## Firm rules.*?(?=^## |\Z)", text[text.find("## Firm rules"):] if "## Firm rules" in text else "")
    return [int(x) for x in re.findall(r"(?m)^(\d+)\. ", m.group(0) if m else "")]


def private_heading() -> str | None:
    """The bold line of the private list's firm rules that stands above its four numbered lines, or None."""
    text = _private_text()
    if text is None:
        return None
    return next((x.strip() for x in _firm_section(text).splitlines()
                 if x.startswith("**") and not re.match(r"\*\*\d+\. ", x)), None)


def private_four_lines() -> list[str] | None:
    """The four numbered bold lines of the private list's firm rules, each joined across its wrapped lines."""
    text = _private_text()
    if text is None:
        return None
    lines = _firm_section(text).splitlines()
    out: list[str] = []
    for k in range(1, 5):
        i = next((j for j, x in enumerate(lines) if x.startswith(f"**{k}. ")), None)
        if i is None:
            return []
        block = [lines[i]]
        for x in lines[i + 1:]:
            if x.startswith("**") or not x.strip() or re.match(r"\d+\. ", x):
                break
            block.append(x)
        out.append(" ".join(" ".join(block).split()))
    return out


def main(argv: list[str]) -> int:
    if "--lab-notes" in argv:
        bad = 0
        for run in sorted((ROOT / "sims").glob("run*"), key=lambda p: int(re.sub(r"\D", "", p.name) or 0)):
            n = run_number(f"sims/{run.name}")
            if n is None or n < FIRST_CHECKED_RUN:
                continue
            notes = run / "lab_notes.md"
            lack = ["lab_notes.md"] if not notes.is_file() else lab_notes_missing(notes.read_text())
            if lack:
                bad += 1
                print(f"{run.name}: lacks {', '.join(lack)}")
        print(f"lab notes: {bad} run(s) with a gap")
        return 1 if bad else 0
    if "--short" in argv:
        print(render_short(), end="")
        return 0
    if "--method" in argv:
        text = render_method()
        if "--check" in argv:
            same = METHOD.is_file() and METHOD.read_text() == text
            print("METHOD.md is " + ("current" if same else "stale: run python tools/procedure.py --method"))
            return 0 if same else 1
        METHOD.write_text(text)
        print(f"wrote METHOD.md ({len(text.splitlines())} lines) from procedure/rules.toml")
        return 0
    for r in rules():
        print(f"{r['number']:>4}  (private {r['private']})  {r['short']}")
        for c in held_by(r):
            print(f"      held by: {c}")
        if r.get("discipline"):
            print(f"      not yet by code: {r['discipline']}")
    return 0


if __name__ == "__main__":
    sys.exit(main(sys.argv[1:]))
