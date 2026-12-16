#!/usr/bin/env python3
"""Run 2751: move the package's modules by a mapping table, and rewrite every name and path that points at them.

    python move_four_ways.py --table four_ways.table [--dry-run]       (from the checkout's root)

The table: one line a module, `old.dotted.name -> new.dotted.name` (a `#` starts a comment; `old -> old` stays). A
new name with modules under it is a package: its module becomes that folder's `__init__.py`; a new folder with no
module of its own gets an `__init__.py` holding a docstring. Any mapping can be applied, nested ones included.

What it does, in order (no shim modules are left behind):
 1. checks the table against the checkout (every old name a module, no two olds onto one new, nothing overwritten);
 2. `git mv` every file; a folder left empty is removed, and every __pycache__ of the package with it;
 3. rewrites, in every tracked text file outside sims/ and notes/ (history stays as it was written):
    - `from X import a, b`: each name that is a module goes to its new parent (renamed leaves keep their local name
      with `as`), the rest go with X; a line that splits is written as several lines (relative imports resolved);
    - dotted names `physics.a.b...` (the longest module prefix is mapped, the rest kept);
    - paths `physics/a/b.py`, `physics/a/` (files and folders) and the tests' own relative paths `x/test_y.py`;
    - in the package and its tests: quoted package-relative names ('modem.screen.G5', 'atoms/hydrogen.py');
    - in moved files: `__file__` climbs (`.parents[n]`, nested `os.path.dirname`, `".."`) so they reach what they
      reached before;
    - the papers (paper/**/*.tex): dotted names only; the numbers baselines: their keys;
 4. the package's own map: physics/sides.py reads a module's side off its top folder (inside the observer's folder,
    space-time, the universe and the dictionary keep their sides, the rest is application); its DEBTS are renamed,
    a debt a move paid is struck, a wrong-way read a move made is listed as a new debt, named as the table's;
 5. config's MACHINE_MODULES and used_by follow the names; tests/test_sides.py's four-way target loses its mark when
    the root holds only the four folders and what they share; METHOD.md is regenerated if procedure/rules.toml changed.
"""
from __future__ import annotations

import argparse
import json
import os
import re
import shutil
import subprocess
import sys
import textwrap
from pathlib import Path

ROOT = Path.cwd()
SRC = ROOT / "src/python"
PKG = SRC / "physics"
EXT_NOT_PY = {"pdf", "html", "json", "tex", "log", "md", "csv", "txt", "svg", "png", "toml", "yml", "yaml", "tsv",
              "npz", "out", "jsonl", "js", "css", "aux", "bib"}
NEW_PACKAGE_DOCS = {
    "physics.math": "The math: E8, its lattice and series, the bracket, the counts and the durations, a root's kind. "
                    "Reads nothing of physics but math.",
    "physics.machine": "The machine: what ticks, and nothing else.",
    "physics.modem": "The modem (E9): what stands between the counted and the measured.",
    "physics.observer": "The observer: everything named and measured.",
    "physics.modem.demodulation": "Demodulation: waves to bits; what the machine's day reads back as counts.",
    "physics.observer.sheets": "The cheat sheets: the concepts by layers, in the axes' frame, the machine's order.",
    "physics.observer.matter": "Matter: heat and information, dense matter and compact stars.",
}


# ---------------------------------------------------------------------------------------------- the table and the tree
def scan_modules() -> dict[str, Path]:
    """dotted name -> file, for every module of the package (tests included)."""
    out = {}
    for p in sorted(PKG.rglob("*.py")):
        if "__pycache__" in p.parts:
            continue
        rel = p.relative_to(SRC).with_suffix("")
        parts = rel.parts[:-1] if rel.name == "__init__" else rel.parts
        out[".".join(parts)] = p
    return out


def read_table(path: str) -> dict[str, str]:
    out: dict[str, str] = {}
    for n, line in enumerate(Path(path).read_text().splitlines(), 1):
        line = line.split("#", 1)[0].strip()
        if not line:
            continue
        m = re.fullmatch(r"(physics(?:\.\w+)*)\s*->\s*(physics(?:\.\w+)*)", line)
        if not m:
            sys.exit(f"table line {n}: not 'old -> new': {line!r}")
        if m.group(1) in out:
            sys.exit(f"table line {n}: {m.group(1)} twice")
        out[m.group(1)] = m.group(2)
    return out


class Plan:
    def __init__(self, table: dict[str, str]):
        self.old = scan_modules()
        missing = sorted(set(table) - set(self.old))
        if missing:
            sys.exit("not modules of this checkout (moved already, or a typo): " + ", ".join(missing[:20]))
        self.M = {m: table.get(m, m) for m in self.old}                     # old dotted -> new dotted, every module
        new_names = list(self.M.values())
        dup = sorted({n for n in new_names if new_names.count(n) > 1})
        if dup:
            sys.exit("two modules onto one name: " + ", ".join(dup))
        new_set = set(new_names)
        self.is_pkg = {n: any(o.startswith(n + ".") for o in new_set) for n in new_set}
        bad = [n for n in new_set if n.split(".")[0] != "physics"]
        if bad:
            sys.exit("outside the package: " + ", ".join(bad))
        clash = sorted(n for o, n in self.M.items() if n != o and n in self.old and self.M[n] != n)
        if clash:
            sys.exit("a new name is an old one that moves elsewhere (the rewrite would not be one step): " + ", ".join(clash))
        for o, n in self.M.items():
            if n == o:
                continue
            ps = n.split(".")
            for k in range(2, len(ps)):
                pre = ".".join(ps[:k])
                if pre in self.old and self.M[pre] != pre:
                    sys.exit(f"{n}: its prefix {pre} is an old module that moves to {self.M[pre]}")
        # files: old path -> new path (relative to src/python)
        self.files: dict[str, str] = {}
        for o, p in self.old.items():
            n = self.M[o]
            parts = n.split(".")
            newp = "/".join(parts) + ("/__init__.py" if self.is_pkg[n] else ".py")
            oldp = p.relative_to(SRC).as_posix()
            if newp != oldp:
                self.files[oldp] = newp
        # a module that becomes a package, or a package that becomes a module, when its name stays: say so
        for oldp, newp in self.files.items():
            if (SRC / newp).exists() and newp not in self.files:
                sys.exit(f"{newp} exists and does not move: {oldp} cannot go there")
        # folders: an old package's folder -> the folder of its __init__'s new place
        self.dirs: dict[str, str] = {}
        for o, p in self.old.items():
            if p.name == "__init__.py":
                n = self.M[o]
                d_old = p.parent.relative_to(SRC).as_posix()
                d_new = "/".join(n.split(".")) if self.is_pkg[n] else "/".join(n.split(".")[:-1])
                if d_new != d_old:
                    self.dirs[d_old] = d_new
        self.rel_old = {o[len("physics."):]: o for o in self.old if o != "physics"}

    # ---- names
    def dotted(self, name: str) -> str:
        """physics.a.b.c -> its new name (longest module prefix mapped)."""
        parts = name.split(".")
        for k in range(len(parts), 1, -1):
            pre = ".".join(parts[:k])
            if pre in self.M:
                return self.M[pre] + ("." + ".".join(parts[k:]) if k < len(parts) else "")
        return name

    def path(self, rel: str) -> str | None:
        """a path under src/python (a file, a module without .py, or a folder) -> its new path, or None."""
        tail = rel.endswith("/")
        r = rel.rstrip("/")
        if r in self.files:
            return self.files[r] + ("/" if tail else "")
        if r + ".py" in self.files and not tail:
            return self.files[r + ".py"][:-3]
        if r in self.dirs:
            return self.dirs[r] + ("/" if tail else "")
        segs = r.split("/")
        for k in range(len(segs) - 1, 0, -1):
            pre = "/".join(segs[:k])
            if pre in self.dirs:
                return self.dirs[pre] + "/" + "/".join(segs[k:]) + ("/" if tail else "")
        return None


# ---------------------------------------------------------------------------------------------- the rewrites
IMPORT_RE = re.compile(r"(?:^|(?<=\\n)|(?<=[\"']))(?P<ind>[ \t]*)from[ \t]+(?P<mod>\.*[\w.]*)[ \t]+import[ \t]+"
                       r"(?P<names>\((?:[^)]|\n)*?\)|[^\n#;()\\\"']*[^\n#;()\\\"' \t])(?P<tail>[ \t]*(?:#[^\n]*)?)"
                       r"(?=$|\\n|[\"'])", re.M)
DOTTED_RE = re.compile(r"(?<![\w.])physics(?:\.[A-Za-z_]\w*)+")
PHYS_PATH_RE = re.compile(r"(?<![\w.-])physics/")
SEGS_RE = re.compile(r"(?:\w+/)*\w+(?:\.py)?/?")
TEST_PATH_RE = re.compile(r"(?<![\w/.-])((?:\w+/)*test_\w+\.py)")
QUOTED_RE = re.compile(r"""(["'])([A-Za-z_]\w*(?:[./]\w+)+(?:\.py)?/?)\1""")


BOUND: list[tuple[str, str]] = []          # (local name, old module) of the file being rewritten


def rewrite_import(plan: Plan, m: re.Match, file_pkg_old: str | None, file_pkg_new: str | None) -> str:
    mod, names_txt = m.group("mod"), m.group("names")
    level = len(mod) - len(mod.lstrip("."))
    if level:
        if not file_pkg_old:
            return m.group(0)
        base = file_pkg_old.split(".")
        base = base[: len(base) - (level - 1)] if level > 1 else base
        full = ".".join(base + ([mod.lstrip(".")] if mod.lstrip(".") else []))
    else:
        full = mod
    if full not in plan.old:
        return m.group(0)
    paren = names_txt.startswith("(")
    body = names_txt[1:-1] if paren else names_txt
    comments = re.findall(r"#[^\n]*", body)
    body = re.sub(r"#[^\n]*", "", body)
    items = []
    for x in body.replace("\n", " ").split(","):
        nm, _, alias = x.strip().partition(" as ")
        if nm.strip():
            items.append((nm.strip(), alias.strip()))
    groups: dict[str, list[str]] = {}
    for nm, alias in items:
        sub = f"{full}.{nm}"
        if nm != "*" and sub in plan.old:
            BOUND.append((alias or nm, sub))
            parent, leaf = plan.M[sub].rsplit(".", 1)
            local = alias or nm
            groups.setdefault(parent, []).append(leaf if leaf == local else f"{leaf} as {local}")
        else:
            groups.setdefault(plan.M[full], []).append(f"{nm} as {alias}" if alias else nm)
    if list(groups) == [full] and groups[full] == [f"{n} as {a}" if a else n for n, a in items]:
        return m.group(0)
    ind, tail = m.group("ind"), m.group("tail")
    in_string = m.start() > 0 and m.string[m.start() - 1] != "\n"
    out = []
    for parent, names in groups.items():
        target = parent
        if level and file_pkg_new and parent == file_pkg_new:
            target = "."
        elif level and file_pkg_new and parent.startswith(file_pkg_new + "."):
            target = "." + parent[len(file_pkg_new) + 1:]
        head = f"{ind}from {target} import "
        line = head + ", ".join(names)
        if len(line) > 118:
            rows, cur = [], ""
            for nm in names:
                if cur and len(head) + 1 + len(cur) + len(nm) + 2 > 118:
                    rows.append(cur.rstrip())
                    cur = ""
                cur += nm + ", "
            rows.append(cur.rstrip().rstrip(","))
            line = head + "(" + ("\n" + " " * (len(head) + 1)).join(rows) + ")"
        out.append(line)
    out[-1] += tail
    if comments:
        out[-1] += ("  " if not tail else " ") + " ".join(comments)
    return ("\\n" if in_string else "\n").join(out)


PARENT_LEAF_RE = re.compile(r"""(\.module\s*==\s*)(["'])physics\2((?:(?!\.module\s*==).){0,160}?\.name\s*==\s*)(["'])(\w+)\4""",
                            re.S)


def sub_parent_leaf(plan: Plan, text: str) -> str:
    """`n.module == "physics" ... a.name == "alphabet"`: an AST check for `from physics import alphabet` follows the
    leaf to its new parent."""
    def f(m: re.Match) -> str:
        old = f"physics.{m.group(5)}"
        if old not in plan.old:
            return m.group(0)
        parent, leaf = plan.M[old].rsplit(".", 1)
        return m.group(1) + m.group(2) + parent + m.group(2) + m.group(3) + m.group(4) + leaf + m.group(4)
    return PARENT_LEAF_RE.sub(f, text)


def sub_dotted(plan: Plan, text: str) -> str:
    return DOTTED_RE.sub(lambda m: plan.dotted(m.group(0)), text)


def sub_phys_paths(plan: Plan, text: str) -> str:
    out, last, pos = [], 0, 0
    while True:
        m = PHYS_PATH_RE.search(text, pos)
        if not m:
            break
        s = SEGS_RE.match(text, m.end())
        if not s:
            pos = m.end()
            continue
        segs = s.group(0)
        done = False
        # the longest prefix of the segments that names something
        pieces = segs.rstrip("/").split("/")
        for k in range(len(pieces), 0, -1):
            cand = "/".join(pieces[:k])
            if k == len(pieces) and segs.endswith("/"):
                cand += "/"
            new = plan.path("physics/" + cand)
            if new is not None:
                out.append(text[last:m.start()])
                out.append(new)
                last = pos = m.end() + len(cand)
                done = True
                break
        if not done:
            pos = m.end()
    out.append(text[last:])
    return "".join(out)


def sub_test_paths(plan: Plan, text: str) -> str:
    def f(m: re.Match) -> str:
        if m.group(1).startswith("tests/"):
            new = plan.path("physics/" + m.group(1))
            return new[len("physics/"):] if new and new.startswith("physics/tests/") else m.group(1)
        new = plan.path("physics/tests/" + m.group(1))
        return new[len("physics/tests/"):] if new and new.startswith("physics/tests/") else m.group(1)
    return TEST_PATH_RE.sub(f, text)


def rel_dotted(plan: Plan, s: str, tests_first: bool, single: bool = False, min_k: int = 1) -> str | None:
    """a package-relative dotted name -> its new one (None if it stays or names nothing). In the tests, a name whose
    module part ends in a test_ module is read against the tests first."""
    parts = s.split(".")
    for b in (["tests."] if tests_first else []) + [""]:
        for k in range(len(parts), 0, -1):
            if k == 1 and len(parts) == 1 and not single:
                break
            if b and not parts[k - 1].startswith("test_"):
                continue
            if k < min_k:
                break
            pre = b + ".".join(parts[:k])
            if pre in plan.rel_old:
                new = plan.M[plan.rel_old[pre]][len("physics."):]
                if b:
                    if not new.startswith("tests."):
                        return None
                    new = new[len("tests."):]
                res = new + ("." + ".".join(parts[k:]) if k < len(parts) else "")
                return res if res != s else None
    return None


def sub_quoted(plan: Plan, text: str, in_tests: bool) -> str:
    def f(m: re.Match) -> str:
        q, s = m.group(1), m.group(2)
        last = s.rstrip("/").rsplit(".", 1)
        if len(last) == 2 and last[1] in EXT_NOT_PY:
            return m.group(0)
        if "/" in s or s.endswith(".py"):
            for base in (["physics/tests/", "physics/"] if in_tests else ["physics/"]):
                new = plan.path(base + s)
                if new is not None and new.startswith(base):
                    return q + new[len(base):] + q
            return m.group(0)
        if s.startswith("physics."):
            return m.group(0)
        new = rel_dotted(plan, s, tests_first=in_tests)
        return q + new + q if new else m.group(0)
    return QUOTED_RE.sub(f, text)


# __file__ climbs
PATH_CLIMB = r"(?P<p>(?:pathlib\.)?Path\(__file__\)(?:\.resolve\(\))?)(?:\.parents\[(?P<n>\d+)\]|(?P<ps>(?:\.parent(?!s))+))"
DIR_CLIMB = (r"(?P<d>(?:os\.path\.dirname\()+)(?P<f>os\.path\.abspath\(__file__\)|__file__)(?P<c>\)+)"
             r"(?P<dots>(?:\s*,\s*[\"']\.\.[\"'])*)")
DOTDOT = r"[\"']\.\.[\"']"


def fix_climbs(text: str, old_rel: str, new_rel: str, plan: Plan) -> tuple[str, list[str]]:
    """old_rel/new_rel: the file's path under src/python. Every climb from the file's folder is re-aimed at the folder
    it reached before, or that folder's new place. A name bound to the file's own folder (HERE = ...) stays the file's
    folder when that folder moved away with others; the '..' climbs from it are re-aimed."""
    notes: list[str] = []
    old_dir = Path(old_rel).parent.as_posix().split("/")
    new_dir = Path(new_rel).parent.as_posix().split("/")

    def aim(k: int) -> int | None:
        if k + 1 > len(old_dir):               # above src/python: the same folder
            return k + (len(new_dir) - len(old_dir))
        tgt = "/".join(old_dir[: len(old_dir) - k])
        img = plan.dirs.get(tgt, tgt)
        segs = img.split("/")
        if new_dir[: len(segs)] != segs:
            return None
        return len(new_dir) - len(segs)

    def write_path(m: re.Match, k2: int) -> str:
        return m.group("p") + (f".parents[{k2}]" if k2 > 0 else ".parent")

    def write_dir(m: re.Match, k2: int) -> str:
        n = m.group("d").count("os.path.dirname(")
        extra = m.group("c")[n:]
        j = len(re.findall(DOTDOT, m.group("dots") or ""))
        if j and not extra and k2 >= n - 1:
            return m.group("d") + m.group("f") + ")" * n + ', ".."' * (k2 - (n - 1))
        return "os.path.dirname(" * (k2 + 1) + m.group("f") + ")" * (k2 + 1) + extra + (m.group("dots") if extra else "")

    def k_of(m: re.Match) -> int:
        if "p" in m.groupdict() and m.group("p"):
            return int(m.group("n")) if m.group("n") is not None else m.group("ps").count(".parent") - 1
        n = m.group("d").count("os.path.dirname(")
        if len(m.group("c")) < n:
            return -1
        j = len(re.findall(DOTDOT, m.group("dots") or "")) if len(m.group("c")) == n else 0
        return n - 1 + j

    here_new: dict[str, int] = {}                 # a name bound to a climb of 0: its new climb
    for m in re.finditer(rf"^\s*(\w+)\s*=\s*(?:{PATH_CLIMB}|{DIR_CLIMB})\s*$", text, re.M):
        if k_of(m) == 0:
            k2 = aim(0)
            here_new[m.group(1)] = 0 if k2 is None else k2

    def with_names(m: re.Match) -> str | None:
        """a climb in a join followed by names: the names are a path from where it lands; aim at their new place"""
        names = re.findall(r"""["']([\w.-]+)["']""", m.group("names") or "")
        if not names or m.groupdict().get("p") or len(m.group("c")) != m.group("d").count("os.path.dirname("):
            return None
        k = k_of(m)
        if k < 0 or k + 1 > len(old_dir):
            return None
        land = "/".join(old_dir[: len(old_dir) - k])
        for j in range(len(names), 0, -1):
            old_t = land + "/" + "/".join(names[:j])
            new_t = plan.path(old_t) if old_t.endswith(".py") else plan.dirs.get(old_t)
            if new_t is None or new_t == old_t:
                continue
            segs = new_t.split("/") + names[j:]
            common = 0
            while common < min(len(segs), len(new_dir)) and segs[common] == new_dir[common]:
                common += 1
            k2 = len(new_dir) - common
            return ("os.path.dirname(" + m.group("f") + ")" + ', ".."' * k2
                    + "".join(f', "{x}"' for x in segs[common:]))
        return None

    def one(m: re.Match) -> str:
        named = with_names(m)
        if named is not None:
            return named
        return one_climb(m) + (m.group("names") or "")

    def one_climb(m: re.Match) -> str:
        base = m.group(0)[: len(m.group(0)) - len(m.group("names") or "")]
        k = k_of(m)
        if k < 0:
            return base
        whole_line = text[text.rfind("\n", 0, m.start()) + 1: m.start()].strip()
        k2 = aim(k)
        if k2 is None:
            if k == 0 and re.fullmatch(r"\w+\s*=", whole_line):
                return base               # the file's own folder, bound to a name: kept
            notes.append(f"climb {base[:70]!r} reaches a folder the file left")
            return base
        if k2 == k:
            return base
        return write_path(m, k2) if m.groupdict().get("p") else write_dir(m, k2)
    text = re.sub(f"(?:{PATH_CLIMB}|{DIR_CLIMB})(?P<names>(?:\\s*,\\s*[\"'][\\w.-]+[\"'])*)", one, text)

    for name, k_here in here_new.items():
        def dots(m: re.Match) -> str:
            j = len(re.findall(DOTDOT, m.group(2)))
            k2 = aim(j)
            if k2 is None:
                notes.append(f"{name} with {j} '..' reaches a folder the file left")
                return m.group(0)
            sep = ", " if m.group(0).lstrip().startswith(",") or "join" in m.group(1) else " / "
            new_j = k2 - k_here
            if new_j < 0:
                notes.append(f"{name} with {j} '..' would need a climb below its own folder")
                return m.group(0)
            if sep == ", ":
                return m.group(1) + ', ".."' * new_j
            return m.group(1) + ' / ".."' * new_j
        text = re.sub(rf"(os\.path\.join\(\s*{name})((?:\s*,\s*{DOTDOT})+)", dots, text)
        text = re.sub(rf"((?<![\w.]){name})((?:\s*/\s*{DOTDOT})+)", dots, text)
    return text, notes


ANCHOR_PATH = (r"(?P<p>(?:pathlib\.)?Path\((?P<a>[A-Za-z_]\w*)\.__file__\)(?:\.resolve\(\))?)"
               r"(?:\.parents\[(?P<n>\d+)\]|(?P<ps>(?:\.parent(?!s))+))")
ANCHOR_DIR = r"(?P<d>(?:os\.path\.dirname\()+)(?P<f>(?:os\.path\.abspath\()?(?P<b>[A-Za-z_]\w*)\.__file__\)?)(?P<c>\)+)"


def fix_module_anchors(plan: Plan, text: str) -> tuple[str, list[str]]:
    """Path(e8.__file__).parents[2], os.path.dirname(os.path.abspath(A.__file__)): a climb anchored on a module that
    moved lands where it landed before (or on that folder's new place), by more or fewer steps and, where that place is
    no longer above the module, by a climb to the common folder and the names down from it."""
    notes: list[str] = []
    alias: dict[str, str] = {}
    for m in re.finditer(r"^\s*from\s+(physics[\w.]*)\s+import\s+(.+)$", text, re.M):
        for part in m.group(2).strip("() ").split(","):
            bits = part.split()
            if bits and re.fullmatch(r"\w+", bits[0]):
                alias[bits[-1] if len(bits) == 3 and bits[1] == "as" else bits[0]] = m.group(1) + "." + bits[0]
    for m in re.finditer(r"^\s*import\s+(physics[\w.]*)(?:\s+as\s+(\w+))?\s*$", text, re.M):
        if m.group(2):
            alias[m.group(2)] = m.group(1)
    inv = {n: o for o, n in plan.M.items()}

    def folders(a: str) -> tuple[list[str], list[str]] | None:
        new = alias.get(a)
        if new is None or new not in inv or inv[new] == new:
            return None
        old = inv[new]
        old_file = plan.old[old].relative_to(SRC).as_posix()
        new_file = plan.files.get(old_file, old_file)
        return old_file.split("/")[:-1], new_file.split("/")[:-1]

    def target(a: str, k: int) -> tuple[int, list[str]] | None:
        fo = folders(a)
        if fo is None:
            return None
        od, nd = fo
        if k >= len(od):
            return k + len(nd) - len(od), []
        land = "/".join(od[: len(od) - k])
        img = plan.dirs.get(land, land).split("/")
        common = 0
        while common < min(len(img), len(nd)) and img[common] == nd[common]:
            common += 1
        return len(nd) - common, img[common:]

    def path_form(m: re.Match) -> str:
        k = int(m.group("n")) if m.group("n") is not None else m.group("ps").count(".parent") - 1
        t = target(m.group("a"), k)
        if t is None or (t[0] == k and not t[1]):
            return m.group(0)
        k2, down = t
        out = m.group("p") + (f".parents[{k2}]" if k2 > 0 else ".parent")
        notes.append(f"anchor on {m.group('a')}.__file__ re-aimed: {m.group(0)} -> {out}" + "".join(f' / "{x}"' for x in down))
        return f"({out}" + "".join(f' / "{x}"' for x in down) + ")" if down else out

    def dir_form(m: re.Match) -> str:
        n = m.group("d").count("os.path.dirname(")
        if len(m.group("c")) < n:
            return m.group(0)
        t = target(m.group("b"), n - 1)
        if t is None or (t[0] == n - 1 and not t[1]):
            return m.group(0)
        k2, down = t
        core = "os.path.dirname(" * (k2 + 1) + m.group("f") + ")" * (k2 + 1)
        out = (f"os.path.join({core}, " + ", ".join(f'"{x}"' for x in down) + ")") if down else core
        notes.append(f"anchor on {m.group('b')}.__file__ re-aimed: {out}")
        return out + m.group("c")[n:]
    text = re.sub(ANCHOR_PATH, path_form, text)
    text = re.sub(ANCHOR_DIR, dir_form, text)
    return text, notes


REL_TOKEN_RE = re.compile(r"(?<![\w./\\-])([A-Za-z_]\w*(?:\.[A-Za-z_]\w*)+)(?!\w)")


def sub_rel_tokens(plan: Plan, text: str, in_tests: bool, whole: str | None = None, offset: int = 0) -> str:
    """package-relative dotted names inside prose or a pointer (\\fn{counts.DAY}, 'fn:modem.lens.x')."""
    def f(m: re.Match) -> str:
        s = m.group(1)
        if s.rsplit(".", 1)[1] in EXT_NOT_PY | {"py"}:
            return s
        full, at = (whole, offset + m.start()) if whole is not None else (text, m.start())
        before = full[max(0, at - 6): at]
        pointer = re.search(r"(fn\{\{?|fn:|\()$", before) is not None and "fn" in full[max(0, at - 200): at]
        new = rel_dotted(plan, s, tests_first=in_tests, min_k=1 if pointer else 2)
        return new or s
    return REL_TOKEN_RE.sub(f, text)


def sub_rel_in_strings(plan: Plan, text: str, in_tests: bool) -> str:
    """sub_rel_tokens applied to the strings and comments of a Python source only (never to its code)."""
    import io
    import tokenize
    kinds = {tokenize.STRING, tokenize.COMMENT}
    kinds |= {getattr(tokenize, "FSTRING_MIDDLE", -1), getattr(tokenize, "TSTRING_MIDDLE", -1)}
    try:
        toks = list(tokenize.generate_tokens(io.StringIO(text).readline))
    except (tokenize.TokenError, SyntaxError, IndentationError):
        return text
    starts = [0]
    for line in text.splitlines(keepends=True):
        starts.append(starts[-1] + len(line))
    spans = [(starts[t.start[0] - 1] + t.start[1], starts[t.end[0] - 1] + t.end[1]) for t in toks if t.type in kinds]
    out, last = [], 0
    for a, b in spans:
        out.append(text[last:a])
        out.append(sub_rel_tokens(plan, text[a:b], in_tests, whole=text, offset=a))
        last = b
    out.append(text[last:])
    return "".join(out)


def rewrite_python(plan: Plan, text: str, rel_new: str, rel_old: str, moved: bool, in_pkg: bool,
                   in_tests: bool) -> tuple[str, list[str]]:
    pkg_old = pkg_new = None
    if in_pkg:
        po = Path(rel_old).with_suffix("").parts
        pn = Path(rel_new).with_suffix("").parts
        pkg_old = ".".join(po[:-1])
        pkg_new = ".".join(pn[:-1])
    BOUND.clear()
    out, last = [], 0
    for m in IMPORT_RE.finditer(text):
        out.append(other_passes(plan, text[last:m.start()], in_pkg, in_tests))
        out.append(rewrite_import(plan, m, pkg_old, pkg_new))
        last = m.end()
    out.append(other_passes(plan, text[last:], in_pkg, in_tests))
    text = "".join(out)
    notes: list[str] = []
    if moved:
        text, more = fix_climbs(text, rel_old, rel_new, plan)
        notes += more
    if in_pkg:
        text = sub_name_sequences(plan, text)
        text = sub_rel_in_strings(plan, text, in_tests)
        text = sub_parent_leaf(plan, text)
    text, more = fix_module_anchors(plan, text)
    notes += more
    for local, oldmod in set(BOUND):
        for w in set(re.findall(rf"(?<![\w.]){re.escape(local)}\.(\w+)", text)):
            sub = f"{oldmod}.{w}"
            if sub in plan.old and plan.M[sub] != plan.M[oldmod] + "." + w:
                notes.append(f"{local}.{w}: the submodule {sub} is no longer under {plan.M[oldmod]} (now {plan.M[sub]})")
    return text, notes


PIECES_RE = re.compile(r"""(["'])physics\1((?:\s*,\s*(["'])[\w.-]+\3)+)""")


def sub_path_pieces(plan: Plan, text: str) -> str:
    """os.path.join(root, "physics", "particles", "pdg_views.py"): the pieces after "physics" are a path."""
    def f(m: re.Match) -> str:
        pieces = re.findall(r"""["']([\w.-]+)["']""", m.group(2))
        for k in range(len(pieces), 0, -1):
            old = "physics/" + "/".join(pieces[:k])
            new = plan.path(old) if old.endswith(".py") else plan.dirs.get(old)
            if new is not None and new != old:
                q = m.group(1)
                rest = pieces[k:]
                return q + "physics" + q + "".join(f", {q}{x}{q}" for x in new.split("/")[1:] + rest)
        return m.group(0)
    return PIECES_RE.sub(f, text)


NAMES_SEQ_RE = re.compile(r"""([(\[])(\s*(?:(["'])[A-Za-z_][\w.]*\3\s*,\s*)+(["'])[A-Za-z_][\w.]*\4\s*,?\s*)([)\]])""")


def sub_name_sequences(plan: Plan, text: str) -> str:
    """('machine.chronon', 'universe'): a tuple or list of package-relative names, at least one of them dotted and a
    module of the package (old or new), maps its bare names too."""
    new_rel = {n[len("physics."):] for n in plan.M.values() if n != "physics"}

    def is_mod(x: str) -> bool:
        if "." not in x:
            return False
        parts = x.split(".")
        return any(".".join(parts[:k]) in plan.rel_old or ".".join(parts[:k]) in new_rel for k in range(len(parts), 1, -1))

    def f(m: re.Match) -> str:
        items = re.findall(r"""["']([A-Za-z_][\w.]*)["']""", m.group(2))
        if not any(is_mod(x) for x in items):
            return m.group(0)
        def g(mm: re.Match) -> str:
            x = mm.group(2)
            if "." in x or x not in plan.rel_old or x in new_rel:
                return mm.group(0)
            n = rel_dotted(plan, x, tests_first=False, single=True)
            return mm.group(1) + n + mm.group(1) if n else mm.group(0)
        return m.group(1) + re.sub(r"""(["'])([A-Za-z_][\w.]*)\1""", g, m.group(2)) + m.group(5)
    return NAMES_SEQ_RE.sub(f, text)


PREFIX_RE = re.compile(r"""(["'])([A-Za-z_]\w*(?:\.\w+)*)\.\1""")


def sub_dotted_prefixes(plan: Plan, text: str) -> str:
    """u.startswith("nuclei.chart."): a quoted package-relative module name with a trailing dot, a prefix."""
    def f(m: re.Match) -> str:
        x = m.group(2)
        if x not in plan.rel_old or x.startswith("tests"):
            return m.group(0)
        old = plan.rel_old[x]
        n = plan.M[old][len("physics."):]
        if any(not plan.M[o].startswith("physics." + n + ".") for o in plan.old if o.startswith(old + ".")):
            return m.group(0)                  # a package whose modules went different ways: no one prefix
        return m.group(1) + n + "." + m.group(1) if n != x else m.group(0)
    return PREFIX_RE.sub(f, text)


def other_passes(plan: Plan, text: str, in_pkg: bool, in_tests: bool, quoted: bool = True,
                 skip_line: str | None = "_git_show(") -> str:
    if skip_line and skip_line in text:
        lines = text.split("\n")
        return "\n".join(ln if skip_line in ln else other_passes(plan, ln, in_pkg, in_tests, quoted, None) for ln in lines)
    text = sub_dotted(plan, text)
    text = sub_phys_paths(plan, text)
    text = sub_test_paths(plan, text)
    text = sub_path_pieces(plan, text)
    text = sub_dotted_prefixes(plan, text)
    if in_pkg and quoted:
        text = sub_quoted(plan, text, in_tests)
    return text


# ---------------------------------------------------------------------------------------------- special files
SIDES_BLOCK_RE = re.compile(r"^SIDES: dict\[str, str\] = \{\n.*?^\}\n", re.M | re.S)
DEBTS_BLOCK_RE = re.compile(r"^DEBTS: dict\[tuple\[str, str\], str\] = \{\n.*?^\}\n", re.M | re.S)


def side_in(table: dict[str, str], module: str, observer_rule: bool) -> str:
    best = max((p for p in table if module == p or module.startswith(p + ".")), key=len, default="")
    if observer_rule and best == "physics.observer" and module != best:
        return "application"
    return table[best] if best else "application"


def new_sides_block(plan: Plan, old_sides: dict[str, str]) -> str:
    table = {"physics.math": "math", "physics.machine": "machine", "physics.modem": "modem",
             "physics.observer": "observer"}
    lines = ["SIDES: dict[str, str] = {",
             "    # a module's side is its top folder (run 2751); in the observer's folder space-time, the universe and the",
             "    # dictionary keep their own, the observer is the folder's own module, everything else is application",
             *[f'    "{k}": "{v}",' for k, v in table.items()]]
    for k, v in old_sides.items():
        n = plan.dotted(k)
        if (v in ("space-time", "universe", "dictionary") and n.startswith("physics.observer.")) \
                or v in ("settings", "bus") or k.startswith("physics.data"):
            table[n] = v
            lines.append(f'    "{n}": "{v}",')
    # a module of space-time, the universe or the dictionary moved out of its side's folder keeps its side
    for o in sorted(plan.old):
        if o.startswith("physics.tests"):
            continue
        v = side_in(old_sides, o, False)
        n = plan.M[o]
        if v in ("space-time", "universe", "dictionary") and side_in(table, n, True) != v:
            table[n] = v
            lines.append(f'    "{n}": "{v}",                 # moved out of its side\'s folder, its side kept')
    lines.append("}")
    return "\n".join(lines) + "\n"


SIDE_FN_OLD = '''    return SIDES[best] if best else "application"
'''
SIDE_FN_NEW = '''    if best == "physics.observer" and module != best:
        return "application"           # the observer's folder: everything named and measured, built on every side
    return SIDES[best] if best else "application"
'''
SIDES_DOC = '''"""Which side of the modem each module stands on, and which sides it may read (run 2426; by folder since run 2751).

The package's root is split four ways, and a module's side is its top folder:
    math         physics.math       E8, its lattice and series, the bracket, the counts, the durations, a root's kind;
                                    reads nothing of physics but math
    machine      physics.machine    what ticks (no names: run 2736)
    modem        physics.modem      what stands at E9 between the counted and the measured: modulation, demodulation,
                                    projection, the screen, the stack, the translation
    observer     physics.observer   the observer itself (the folder's own module) sees the modem's screen only; inside
                                    its folder space-time, the universe and the dictionary keep their own sides:
    space-time   physics.observer.spacetime   the complement at E12; takes the tick through the modem
    universe     physics.observer.universe    holds the machine, the modem and the observers
    dictionary   physics.observer.dictionary  the observer's names on the machine's roots, in layers (run 2736):
                                    reads every side; the observer and the universe may read it, the machine and the
                                    modem never
    application  the rest of physics.observer  physics computed on top of the sides (atoms, nuclei, light, quantum,
                                    matter, molecules, particles, the sheets): may read any side; no side reads it

config is everyone's (the settings and their prices), and so is the bus (physics.bus: the frames that cross between
the sides; it reads nothing). A side may read the sides in ALLOWED; an application may read
anything. What still reads the wrong way is listed in DEBTS, each with what it reads and why it is still there: the
test (tests/test_sides.py) fails on a new wrong-way read and on a debt already paid but still listed.
"""'''


def debts_block(debts: dict[tuple[str, str], str]) -> str:
    lines = ["DEBTS: dict[tuple[str, str], str] = {"]
    for (a, b), why in debts.items():
        head = f'    ("{a}", "{b}"): '
        chunks = textwrap.wrap(why, max(40, 116 - len(head)), drop_whitespace=False) or [""]
        lines.append(head + json.dumps(chunks[0], ensure_ascii=False))
        lines += [" " * len(head) + json.dumps(c, ensure_ascii=False) for c in chunks[1:]]
        lines[-1] += ","
    lines.append("}")
    return "\n".join(lines) + "\n"


def parse_dict_literal(block: str):
    import ast
    return ast.literal_eval(block.split("=", 1)[1].strip())


# ---------------------------------------------------------------------------------------------- main
def tracked_files() -> list[str]:
    out = subprocess.run(["git", "ls-files"], cwd=ROOT, capture_output=True, text=True, check=True).stdout.split("\n")
    return [f for f in out if f and not f.startswith(("sims/", "notes/", "site/", "registry/results/"))]


def main() -> int:
    ap = argparse.ArgumentParser()
    ap.add_argument("--table", default=str(Path(__file__).with_name("four_ways.table")))
    ap.add_argument("--dry-run", action="store_true")
    ap.add_argument("--allow-dirty", action="store_true",
                    help="run with uncommitted changes under src/python, tools, scripts, sheets, docs, procedure, paper")
    a = ap.parse_args()
    if not (PKG / "sides.py").exists():
        sys.exit("run from the checkout's root")
    dirty = subprocess.run(["git", "status", "--porcelain", "--", "src/python", "tools", "scripts", "sheets", "docs",
                            "procedure", "paper", "METHOD.md"], cwd=ROOT, capture_output=True, text=True).stdout
    dirty = [ln for ln in dirty.splitlines() if not ln.endswith(".DS_Store") and "__pycache__" not in ln]
    if dirty and not a.dry_run and not a.allow_dirty:
        sys.exit("uncommitted changes (an untracked module would not move, a changed file would be rewritten under "
                 "another run's hands); commit or stash them first, or pass --allow-dirty:\n  " + "\n  ".join(dirty[:30]))
    plan = Plan(read_table(a.table))
    old_sides_src = (PKG / "sides.py").read_text()
    old_sides = parse_dict_literal(SIDES_BLOCK_RE.search(old_sides_src).group(0))
    old_debts = parse_dict_literal(DEBTS_BLOCK_RE.search(old_sides_src).group(0))
    print(f"{len(plan.files)} files move, {len(plan.dirs)} folders")
    # 1. the moves
    new_of = {}
    for o, n in sorted(plan.files.items()):
        new_of["src/python/" + o] = "src/python/" + n
        if a.dry_run:
            print("git mv", o, n)
            continue
        (SRC / n).parent.mkdir(parents=True, exist_ok=True)
        subprocess.run(["git", "mv", "src/python/" + o, "src/python/" + n], cwd=ROOT, check=True)
    old_of = {v: k for k, v in new_of.items()}
    # new folders with no module of their own
    made = []
    if not a.dry_run:
        for n in sorted({str(Path("src/python", p).parent) for p in plan.files.values()}):
            d = ROOT / n
            while d != SRC and d.is_relative_to(PKG):
                init = d / "__init__.py"
                if not init.exists():
                    name = ".".join(d.relative_to(SRC).parts)
                    doc = NEW_PACKAGE_DOCS.get(name, f"{name.split('.')[-1]}: a folder of the four-way split (run 2751).")
                    init.write_text(f'"""{doc}"""\n')
                    subprocess.run(["git", "add", str(init.relative_to(ROOT))], cwd=ROOT, check=True)
                    made.append(init.relative_to(ROOT).as_posix())
                d = d.parent
        for p in sorted(PKG.rglob("__pycache__"), reverse=True):
            shutil.rmtree(p, ignore_errors=True)
        for dp, dns, fs in list(os.walk(PKG, topdown=False)):
            d = Path(dp)
            junk = all(f in (".DS_Store",) for f in os.listdir(d))
            if junk and d != PKG:
                shutil.rmtree(d)
    print(f"{len(made)} new __init__.py:", ", ".join(made))
    # 2. the rewrites
    changed, notes = [], []
    files = tracked_files()
    if a.dry_run:
        files = [f for f in files]
    for f in files:
        p = ROOT / f
        if not p.is_file():
            continue
        suffix = p.suffix
        if suffix not in (".py", ".md", ".toml", ".yml", ".yaml", ".tex", ".tsv", ".json", ".cfg", ".txt", ".sh"):
            continue
        try:
            s0 = p.read_text()
        except UnicodeDecodeError:
            continue
        rel_old_full = old_of.get(f, f)
        in_pkg = f.startswith("src/python/physics/")
        in_tests = f.startswith("src/python/physics/tests/")
        if suffix == ".py":
            s, nt = rewrite_python(plan, s0, f[len("src/python/"):] if in_pkg else f,
                                   rel_old_full[len("src/python/"):] if in_pkg else rel_old_full,
                                   moved=f in old_of, in_pkg=in_pkg, in_tests=in_tests)
            notes += [f"{f}: {x}" for x in nt]
        elif suffix == ".tex" and f.startswith("paper/"):
            s = sub_dotted(plan, s0)
        elif suffix == ".json":
            if not in_pkg and not f.startswith("sheets/"):
                continue                       # registry and the rest: history, kept as they are
            d = json.loads(s0)
            keyed = [k for k, v in d.items() if isinstance(v, dict) and any(x.endswith(".py") for x in v)] \
                if isinstance(d, dict) else []
            if keyed:
                for key in keyed:
                    mods = {}
                    for k, v in d[key].items():
                        new = plan.path("physics/" + k) if k.endswith(".py") else None
                        mods[new[len("physics/"):] if new else k] = v
                    d[key] = dict(sorted(mods.items())) if list(d[key]) == sorted(d[key]) else mods
                s = json.dumps(d, indent=1, ensure_ascii=False) + ("\n" if s0.endswith("\n") else "")
                if json.loads(s) == json.loads(s0):
                    s = s0
                s = other_passes(plan, s, in_pkg, in_tests, quoted=False)
            else:
                s = other_passes(plan, s0, in_pkg, in_tests, quoted=False)
        else:
            s = other_passes(plan, s0, False, False, quoted=False)
            if f.startswith("sheets/"):
                s = sub_rel_tokens(plan, s, False)
        if f == "src/python/physics/config.py":
            s = fix_config(plan, s)
        if s != s0:
            changed.append(f)
            if not a.dry_run:
                p.write_text(s)
    # 3. the special files
    if not a.dry_run:
        sp = PKG / "sides.py"
        s = sp.read_text()
        s = SIDES_BLOCK_RE.sub(lambda m: new_sides_block(plan, old_sides), s, count=1)
        s = s.replace(SIDE_FN_OLD, SIDE_FN_NEW, 1)
        s = re.sub(r'\A""".*?"""', lambda m: SIDES_DOC, s, count=1, flags=re.S)
        sp.write_text(s)
        tc = PKG / "tests/test_config.py"
        t = tc.read_text()
        t = t.replace('assert not any(u.split(".")[0] in config.MACHINE_MODULES for u in s.used_by)',
                      'assert not any(u == m or u.startswith(m + ".") for u in s.used_by for m in config.MACHINE_MODULES)')
        tc.write_text(t)
        guards_of_the_layout(plan)
        fix_debts(plan, old_debts)
        four_way_mark()
        reached_marks(plan)
        core_sides(plan)
        leaf_debts(plan)
        if "procedure/rules.toml" in changed:
            subprocess.run([sys.executable, "tools/procedure.py", "--method"], cwd=ROOT, check=True)
            changed.append("METHOD.md")
    print(f"{len(changed)} files rewritten")
    for base in ("physics", "physics.tests"):
        clash = sorted({n.split(".")[base.count(".") + 1] for n in plan.M.values()
                        if n.startswith(base + ".") and n.count(".") > base.count(".") + 1}
                       & set(sys.stdlib_module_names))
        if clash:
            print(f"WARNING: {base.replace('.', '/')}/ now holds {', '.join(f + '/' for f in clash)}, the name of a standard "
                  f"library module: a file of {base.replace('.', '/')}/ run by path (python {base.replace('.', '/')}/x.py) "
                  "imports it in place of the library's; run modules with python -m")
    for f in changed:
        print("  ", f)
    for n in notes:
        print("NOTE", n)
    return 0


def fix_config(plan: Plan, s: str) -> str:
    def used(m: re.Match) -> str:
        def one(q: re.Match) -> str:
            new = rel_dotted(plan, q.group(2), tests_first=False, single=True)
            return q.group(1) + new + q.group(1) if new else q.group(0)
        return re.sub(r"""(["'])([\w.]+)\1""", one, m.group(0))
    s = re.sub(r"used_by=\((?:[^()]|\([^()]*\))*\)", used, s)
    s = re.sub(r"^MACHINE_MODULES = \([^)]*\)", used, s, flags=re.M)
    return s


def fix_debts(plan: Plan, old_debts: dict) -> None:
    sp = PKG / "sides.py"
    renamed = {(plan.dotted(a), plan.dotted(b)): why for (a, b), why in old_debts.items()}
    probe = ("import sys; sys.path.insert(0, 'src/python'); from physics import sides; "
             "print(repr(sorted((m, r, sides.side(m), sides.side(r)) for m, r in sides.wrong_way())))")
    out = subprocess.run([sys.executable, "-c", probe], cwd=ROOT, capture_output=True, text=True)
    if out.returncode:
        print("sides could not be probed:", out.stderr[-2000:])
        return
    import ast
    found = {(m, r): (sm, sr) for m, r, sm, sr in ast.literal_eval(out.stdout.strip().splitlines()[-1])}
    debts = {}
    for k, why in renamed.items():
        if k in found:
            debts[k] = why
        else:
            print("PAID by the move (struck from DEBTS):", k)
    inv = {v: k for k, v in plan.M.items()}
    for k, (sm, sr) in sorted(found.items()):
        if k not in debts:
            om, orr = inv.get(k[0], k[0]), inv.get(k[1], k[1])
            debts[k] = (f"run 2751's table puts {om} on the {sm} side, and it still reads {orr} ({sr}): a read to "
                        "move, or a module to split")
            print("NEW DEBT made by the table:", k, f"({sm} reads {sr})")
    s = sp.read_text()
    s = DEBTS_BLOCK_RE.sub(lambda m: debts_block(debts), s, count=1)
    sp.write_text(s)


def guards_of_the_layout(plan: Plan) -> None:
    """Guards that read the package's layout by its folder names: they follow the folders (mapping-independent)."""
    edits = [
        # run_all's relative imports may now name nested packages (observer.sheets): their path has slashes
        ("tests/test_procedure.py", 'pkg = (node.module + "/") if node.module else ""',
         'pkg = (node.module.replace(".", "/") + "/") if node.module else ""'),
        # the kinds left the machine for the math: the turn guard scans both, as it scanned e8 and the machine's kinds
        (plan.files.get("physics/tests/test_turn.py", "physics/tests/test_turn.py")[len("physics/"):],
         'and sides.side(m) == "machine")', 'and sides.side(m) in ("math", "machine"))'),
    ]
    for rel, a, b in edits:
        p = PKG / rel
        if p.exists():
            t = p.read_text()
            if a in t:
                p.write_text(t.replace(a, b))
                print("guard follows the folders:", rel)
    # folder names listed for a scan of the package's root: each to its new folder
    for p in (PKG / "tests").rglob("*.py"):
        t = p.read_text()
        def f(m: re.Match) -> str:
            names = re.findall(r"""["'](\w+)["']""", m.group(2))
            new = [plan.dirs.get(f"physics/{n}", f"physics/{n}")[len("physics/"):] for n in names]
            return m.group(1) + ", ".join(f'"{n}"' for n in new) + ")"
        t2 = re.sub(r"""(for folder in \()((?:["']\w+["'],?\s*)+)\)""", f, t)
        if t2 != t:
            p.write_text(t2)
            print("folders of a scan follow the move:", p.relative_to(PKG))


def _call_marked(module: str, names: list[str]) -> dict[str, str]:
    probe = ("import sys, json; sys.path.insert(0, 'src/python')\n"
             f"import importlib; m = importlib.import_module({module!r}); out = {{}}\n"
             f"for n in {names!r}:\n"
             "    try:\n        r = getattr(m, n)(); out[n] = 'still' if isinstance(r, str) else 'passes'\n"
             "    except Exception as e: out[n] = type(e).__name__\n"
             "print(json.dumps(out))")
    r = subprocess.run([sys.executable, "-c", probe], cwd=ROOT, capture_output=True, text=True)
    try:
        return json.loads(r.stdout.strip().splitlines()[-1])
    except (IndexError, ValueError):
        print("could not probe", module, r.stderr[-800:])
        return {}


LAYOUT_TARGETS = ("physics.tests.test_sides", "physics.tests.test_dictionary")


def reached_marks(plan: Plan) -> None:
    """A target about the layout that the move reaches loses its mark (the four-way split, the machine's module names);
    appendix B of the article still names it: said, not edited."""
    for old in LAYOUT_TARGETS:
        mod = plan.M.get(old, old)
        path = SRC / (mod.replace(".", "/") + ".py")
        if not path.exists():
            continue
        t = path.read_text()
        marked = re.findall(r"^@expected_failure\((?:.|\n)*?\ndef (\w+)\(", t, re.M)
        for name, state in _call_marked(mod, marked).items():
            if state == "TargetReached":
                t = re.sub(rf"^@expected_failure\((?:(?!\ndef )(?:.|\n))*?\n(def {name}\()", r"\1", t, count=1,
                           flags=re.M)
                print(f"REACHED by the move, its mark removed: {mod}::{name}")
                b = ROOT / "paper/article/B-not-reached.tex"
                bt = b.read_text() if b.exists() else ""
                if name in bt or name.replace("_", r"\_") in bt:
                    print(f"   paper/article/B-not-reached.tex still names {name}: strike it there and in the letter's count")
        path.write_text(t)


# guards that list, by module leaf, the modules of a side still owing something: (test module, its finder, the dict)
LEAF_DEBT_GUARDS = (("physics.tests.machine.test_found_meetings", "_machine_name_readers", "NAMING_DEBTS"),)


def leaf_debts(plan: Plan) -> None:
    """A module the table moves off the side a guard scans pays its debt there: struck from the guard's list and
    printed (as sides.DEBTS). A debt the guard still finds stays."""
    for old, finder, name in LEAF_DEBT_GUARDS:
        mod = plan.M.get(old, old)
        path = SRC / (mod.replace(".", "/") + ".py")
        if not path.exists():
            continue
        probe = ("import sys, json; sys.path.insert(0, 'src/python')\n"
                 f"import importlib; m = importlib.import_module({mod!r})\n"
                 f"print(json.dumps(sorted(m.{finder}())))")
        r = subprocess.run([sys.executable, "-c", probe], cwd=ROOT, capture_output=True, text=True)
        try:
            found = set(json.loads(r.stdout.strip().splitlines()[-1]))
        except (IndexError, ValueError):
            print("could not probe", mod, r.stderr[-800:])
            continue
        t = path.read_text()
        m = re.search(rf"^{name}: dict\[str, str\] = \{{\n(.*?)^\}}\n", t, re.M | re.S)
        if not m:
            continue
        keep = []
        for line in m.group(1).splitlines(keepends=True):
            k = re.match(r"""\s*(["'])(\w+)\1\s*:""", line)
            if k and k.group(2) not in found:
                print(f"PAID by the move (struck from {name} in {mod}): {k.group(2)}")
                continue
            keep.append(line)
        path.write_text(t[:m.start(1)] + "".join(keep) + t[m.end(1):])


def core_sides(plan: Plan) -> None:
    """tests/test_sides.py pins the side of the core packages; a module the table moves to another side changes its
    pin, and the change is printed (a decision of the table, not a result)."""
    p = PKG / "tests/test_sides.py"
    t = p.read_text()
    m = re.search(r"assert \[sides\.side\(m\) for m in \((.*?)\)\] == \[(.*?)\]", t, re.S)
    if not m:
        return
    names = re.findall(r'"([\w.]+)"', m.group(1))
    want = re.findall(r'"([\w-]+)"', m.group(2))
    probe = ("import sys, json; sys.path.insert(0, 'src/python'); from physics import sides; "
             f"print(json.dumps([sides.side(n) for n in {names!r}]))")
    r = subprocess.run([sys.executable, "-c", probe], cwd=ROOT, capture_output=True, text=True)
    got = json.loads(r.stdout.strip().splitlines()[-1])
    if got == want:
        return
    for n, a, b in zip(names, want, got):
        if a != b:
            print(f"SIDE CHANGED by the table: {n} was {a}, is {b} (tests/test_sides.py pin follows)")
    body = m.group(2)
    for a, b in zip(want, got):
        body = body.replace(f'"{a}"', f'"\0{b}"', 1)
    body = body.replace("\0", "")
    p.write_text(t[:m.start(2)] + body + t[m.end(2):])


FOUR = ("math", "machine", "modem", "observer")
SHARED = {"__init__.py", "config.py", "bus.py", "cache.py", "sides.py", "data", "tests", "__pycache__"}


def four_way_mark() -> None:
    left = sorted(f for f in os.listdir(PKG) if f not in SHARED and f not in FOUR
                  and (f.endswith(".py") or (PKG / f).is_dir()))
    if left:
        print("the root still holds", left, ": the four-way target keeps its mark")
        return
    tp = PKG / "tests/test_sides.py"
    t = tp.read_text()
    t2 = re.sub(r'@expected_failure\(lambda: f"\{len\(_outside_the_four\(\)\)\} entries.*?\n(def test_the_package_root_is_split_four_ways)',
                r"\1", t, count=1, flags=re.S)
    if t2 != t:
        tp.write_text(t2)
        print("the four-way target is reached: its mark is removed")


if __name__ == "__main__":
    sys.exit(main())
