#!/usr/bin/env python3
"""brief: a helping tool that writes the opening of a task: the method's lines, the search done, the rules (read from
procedure/rules.toml, the method's one source). No rule of the method requires it.

    python tools/brief.py --topic "the dark sphere" --words "dark sphere" --words "horizon echo" --task task.md
    python tools/brief.py ... --task -          # the task from standard input

The brief, in this order:
  1. the opening: the private list's heading and four lines, word for word, when the private list is on this machine
     (tools/procedure.py private_heading, private_four_lines); else the method's three steps from procedure/rules.toml
     and a generic fourth, GENERIC_FOURTH;
  2. "Search done": the records searched twice or more with different words, by registry.py find and seen.py, run
     here and shown (the best hits of each); it says which registry it searched: the private tree named by
     REGISTRY_TREE or <home>/.config/physics/procedure.toml (tools/procedure.py), else this repository's scripts/;
  3. the principles' short lines from procedure/rules.toml, with the pointer to each one's detail (METHOD.md#rule-n);
  4. the line on a failed prediction;
  5. the task.
"""
from __future__ import annotations

import argparse
import subprocess
import sys
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent))
import procedure  # noqa: E402

ROOT = Path(__file__).resolve().parents[1]
HITS = 8          # the best hits shown of each search
GENERIC_FOURTH = "**4. Whoever does this work keeps these lines.**"
WIDTH = 160       # characters of each hit


def _registry() -> tuple[str, Path, str]:
    """(python, scripts folder, what to call it in the brief)."""
    tree = procedure.local_config().get("registry_tree")
    if tree:
        t = Path(tree).expanduser()
        if (t / "scripts" / "registry.py").is_file():
            py = t / ".venv" / "bin" / "python"
            return (str(py) if py.exists() else sys.executable), t / "scripts", "the private registry tree"
    return sys.executable, ROOT / "scripts", "this repository's scripts/"


def _search(python: str, scripts: Path, script: str, words: list[str]) -> list[str]:
    args = [python, str(ROOT / "scripts" / script), "--root", str(scripts.parent)] + (["find"] if script == "registry.py" else []) + words
    try:
        out = subprocess.run(args, cwd=scripts.parent, capture_output=True, text=True, timeout=120)
        lines = [x for x in out.stdout.splitlines() if x.strip()]
    except (OSError, subprocess.TimeoutExpired) as e:
        return [f"(the search did not run: {e})"]
    if not lines:
        return ["(no output)"]
    head, hits = lines[0], [x.strip() for x in lines[1:] if x.lstrip().startswith("[")]
    return [head] + [("  " + h)[:WIDTH] for h in hits[:HITS]]


def search_section(word_sets: list[list[str]]) -> str:
    """Both registries: this repository's (the records since the move, first) and the private tree's (the older map)."""
    trees = [(sys.executable, ROOT / "scripts", "this repository's registry")]
    python, scripts, which = _registry()
    if scripts != ROOT / "scripts":
        trees.append((python, scripts, which))
    out = ["## Search done", "", f"Searched with: {' and '.join(t[2] for t in trees)}, two scripts, {len(word_sets)} sets of words.", ""]
    for py, sc, name in trees:
        if len(trees) > 1:
            out += [f"### {name}", ""]
        for words in word_sets:
            for script in ("registry.py", "seen.py"):
                call = f"{script} find {' '.join(words)}" if script == "registry.py" else f"{script} {' '.join(words)}"
                out += [f"{call}:", *_search(py, sc, script, words), ""]
    return "\n".join(out)


def fourth_line(private: list[str] | None) -> str:
    """The fourth line: the private list's own fourth when it has four lines, else GENERIC_FOURTH."""
    return private[3] if private and len(private) >= 4 else GENERIC_FOURTH


def opening() -> str:
    """The lines a brief opens with: the private list's heading and four lines, word for word, when the private list is
    on this machine; else the method's three steps, then the generic fourth."""
    private = procedure.private_four_lines()
    heading = procedure.private_heading()
    if private and len(private) >= 4 and heading:
        return "\n".join([heading, *private[:4]])
    return procedure.method_lines() + "\n" + fourth_line(private)


def build(topic: str, word_sets: list[list[str]], task: str) -> str:
    distinct = {tuple(w) for w in word_sets if w}
    if len(distinct) < 2:
        raise SystemExit("brief: search twice, with different words (two --words)")
    rules = "\n".join(f"{s['number']}. {s['short']}" for s in procedure.sections())
    rules += "\n\nDetail of principle n: METHOD.md#rule-n (generated from procedure/rules.toml)."
    parts = [opening(), "", f"Topic: {topic}", "", search_section(word_sets),
             "## The method's principles", "", rules, "", procedure.failed_prediction(), "", "## Task", "", task.strip()]
    return "\n".join(parts) + "\n"


def main(argv: list[str]) -> int:
    ap = argparse.ArgumentParser(description=__doc__.splitlines()[0])
    ap.add_argument("--topic", required=True)
    ap.add_argument("--words", action="append", required=True, help="one set of search words; give two or more")
    ap.add_argument("--task", required=True, help="a file with the task, or - for standard input")
    a = ap.parse_args(argv)
    task = sys.stdin.read() if a.task == "-" else Path(a.task).read_text()
    print(build(a.topic, [w.split() for w in a.words], task), end="")
    return 0


if __name__ == "__main__":
    sys.exit(main(sys.argv[1:]))
