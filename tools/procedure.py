#!/usr/bin/env python3
"""procedure: the method's one source (procedure/rules.toml) as data, its renderings, and the readings the tools share.

    sections()            the essay's sections, in order: number, private, title, short, body, held_by, discipline
    method_lines()        the method's three steps, described (targets as tests first; seen failing, then green; a
                          target not reached an expected failure)
    failed_prediction()   the line on a prediction that failed
    render_short()        the method's steps and each section's short line
    render_method()       METHOD.md: the essay (preface, sections), the closing table, what holds each principle, and
                          the references; render_method(site=True) is the same page as pandoc reads it for the site
    cite_keys()           the keys of paper/refs.bib the method cites ([@key]), in order of first citation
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

    python tools/procedure.py             print the sections and what holds each
    python tools/procedure.py --short     print the method's steps and the short lines (at most 25 lines)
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

sys.path.insert(0, str(Path(__file__).resolve().parent))
import citations  # noqa: E402  (the one citation pass of the pages: pandoc --citeproc on paper/refs.bib)

ROOT = Path(__file__).resolve().parents[1]
RULES = ROOT / "procedure" / "rules.toml"
METHOD = ROOT / "METHOD.md"
REPO_URL = "https://github.com/modemuser/physics/blob/main"
METHOD_HEADER = "<!-- generated from procedure/rules.toml by tools/procedure.py --method; do not edit -->"
CLOSING = "What holds each principle"
FIRST_CHECKED_RUN = 2700

# a lab-notes section is a heading (any level) whose words carry these
SECTIONS = (("searched first", r"\bsearch"), ("predictions", r"\bpredict"), ("results", r"\bresult"),
            ("slips", r"\bslip"))


def data() -> dict[str, Any]:
    with RULES.open("rb") as f:
        return tomllib.load(f)


def sections() -> list[dict[str, Any]]:
    return list(data()["section"])


def method_lines() -> str:
    return str(data()["steps"]).strip()


def failed_prediction() -> str:
    return str(data()["failed_prediction"]).strip()


def held_by(section: dict[str, Any]) -> list[str]:
    h = section.get("held_by")
    return [h] if isinstance(h, str) else [str(x) for x in h or []]


def render_short() -> str:
    """The method's steps and one short line a section, with the pointer to the detail."""
    lines = [method_lines(), ""]
    lines += [f"{s['number']}. {s['short']}" for s in sections()]
    lines += ["", f"{failed_prediction()} Detail: METHOD.md#rule-<n>."]
    return "\n".join(lines) + "\n"


def _check_link(check: str) -> str:
    path, fn = check.split("::")
    return f"[`{Path(path).name}`: `{fn}`]({REPO_URL}/{path})"


def _paragraphs(text: str) -> list[str]:
    """Prose paragraphs, each joined onto one line; the steps' block keeps its lines."""
    out = []
    for block in re.split(r"\n\s*\n", str(text).strip()):
        out.append(block.strip() if re.match(r"\d+\. ", block.strip()) else " ".join(block.split()))
    return out


def _page_prose() -> list[str]:
    """The page's prose in the order it is shown: the preface, each section's body, the closing sentence."""
    d = data()
    return [str(d["preface"])] + [str(s["body"]) for s in sections()] + [str(d["closing"])]


def cite_keys() -> list[str]:
    """The works the method cites, by their keys in paper/refs.bib, in order of first citation."""
    return citations.cited_keys("\n".join(_page_prose()))


def _references(keys: list[str]) -> str:
    """The list of references as pandoc's citeproc writes it (tools/citations.py: the papers' style, the papers'
    bibliography). On a machine without pandoc the list METHOD.md already carries is kept, so the page can still be
    compared with its source; test_procedure.py holds that list against paper/refs.bib either way."""
    made = citations.references_markdown(keys)
    if made is None:
        old = METHOD.read_text() if METHOD.is_file() else ""
        if f"\n## {citations.REFERENCES}\n" not in old:
            raise RuntimeError("METHOD.md's references are written by pandoc --citeproc: pandoc is not on this machine")
        made = old.split(f"\n## {citations.REFERENCES}\n", 1)[1].lstrip("\n")
    return made


def _numbered(text: str, keys: list[str]) -> str:
    """A citation [@key] as its numbered mark, linked to its entry in the references: \\[[n](#ref-key)\\]."""
    def mark(m: re.Match[str]) -> str:
        ks = re.findall("@(" + citations.KEY + ")", m.group(1))
        return "\\[" + ", ".join(f"[{keys.index(k) + 1}](#ref-{k})" for k in ks) + "\\]"
    return citations.CITATION.sub(mark, text)


def render_method(site: bool = False) -> str:
    """METHOD.md, whole, from procedure/rules.toml; regenerated from it, never edited by hand.

    A published work is cited by the key of its entry in paper/refs.bib, the papers' one bibliography: [@key] in
    rules.toml, after the authors and year the sentence gives. On METHOD.md the key shows as its number, in order of
    first citation, linked to the work's entry under References at the foot of the page; the entries are written by
    pandoc's citeproc with the papers' style (tools/citations.py). With site=True the page is given as pandoc reads
    it for the site (scripts/webbook.py): the keys left as they are, no list, so that the same pass that numbers the
    papers' citations numbers and lists these.

    How the page is written (17 Dec). The method page is an essay of a few pages (about 1500 to 3200 words) on what is
    new in the method, for a reader of scientific method and knowledge engineering: how a claim is made, checked and
    given its standing, and why. Science basics (reading what is known first, predictions before results, a failed
    prediction kept failed, citing what is used) get a sentence of background, never a section. The organisation of
    the work (how changes land, the folders, the site's conventions, the tools' commands) is in CONTRIBUTING.md, and
    personal preferences appear nowhere public. It is written in "we" and presents rather than instructs: no heading
    or paragraph opens with an imperative verb, no capitals for emphasis, no line bold as a whole; the method's name,
    test-driven physics, is said once, where it is introduced. Nothing is said twice on the page. The page opens with
    the preface; each section is a principle, under its short title ("n. title", at most four words), its short line
    in bold opening running prose, the three steps shown in the first; the page closes with a table, what holds each
    principle: the checks (`held_by`) or what no code holds yet and why (`discipline`). procedure/README.md says the
    same; test_procedure.py holds it."""
    d = data()
    keys = cite_keys()
    out = ["# Method: physics in Git", "", METHOD_HEADER, ""]
    for p in _paragraphs(d["preface"]):
        out += [p, ""]
    for s in sections():
        n = s["number"]
        body = str(s["body"]).strip().replace("{steps}", method_lines()).replace("{failed_prediction}", failed_prediction())
        paras = _paragraphs(body)
        out += [f'<a id="rule-{n}"></a>', "", f"## {n}. {s['title']}", "", f"**{' '.join(str(s['short']).split())}** {paras[0]}", ""]
        for p in paras[1:]:
            out += [p, ""]
    out += [f"## {CLOSING}", "", " ".join(str(d["closing"]).split()), "", "| Principle | Held by |", "|---|---|"]
    for s in sections():
        cell = ", ".join(_check_link(c) for c in held_by(s))
        if s.get("discipline"):
            cell += ("; " if cell else "") + f"*Not yet held by code: {s['discipline']}.*"
        out.append(f"| [{s['number']}. {s['title']}](#rule-{s['number']}) | {cell} |")
    text = "\n".join(out).rstrip() + "\n"
    if site or not keys:
        return text
    return _numbered(text, keys) + f"\n## {citations.REFERENCES}\n\n" + _references(keys)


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
    for s in sections():
        print(f"{s['number']:>4}  (private {s['private']})  {s['title']}: {s['short']}")
        for c in held_by(s):
            print(f"      held by: {c}")
        if s.get("discipline"):
            print(f"      not yet by code: {s['discipline']}")
    return 0


if __name__ == "__main__":
    sys.exit(main(sys.argv[1:]))
