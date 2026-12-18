#!/usr/bin/env python3
"""Run a generator of the site only when what it reads has changed (tools/build_site.sh --fast).

    python tools/site_memo.py <name> <script.py> [args ...]

The generator runs in this process, watched: every file it opens for reading (hashed when it is first read), every
folder it lists, whether a path it asks about is there (os.stat: os.path.exists, isfile, isdir), every module it imports from the repository, every command it runs (git: its output is kept) and the
environment variables PHYSICS_*. What it writes and removes under the repository is kept in .cache/site/<name>/ (not
tracked). The next time, if every one of those inputs is still the same (the files hash alike, the folders list alike,
the commands answer alike), the generator is not run: its outputs are put back where they were, byte for byte, and
only the files that differ are written. Anything else changed and it runs again, watched again. A generator that runs
a command other than git is run every time (its inputs cannot be seen). SITE_MEMO=0 runs every generator every time.

Kept beside the generators so that a page's content never depends on the cache: tools/check_fast_build.py builds the
site with the cache and without it and compares the pages.
"""
from __future__ import annotations

import hashlib
import json
import os
import runpy
import shutil
import subprocess
import sys

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
CACHE = os.path.join(ROOT, ".cache", "site")
FORMAT = 2
_SKIP = (os.path.join(ROOT, ".cache") + os.sep, os.path.join(ROOT, ".git") + os.sep)


def _sha(data: bytes) -> str:
    return hashlib.sha256(data).hexdigest()


def _file_sha(path: str) -> str | None:
    try:
        with open(path, "rb") as f:
            return _sha(f.read())
    except OSError:
        return None   # absent (or a folder): absence is an input too


_STAT = os.stat   # the real one: while a generator runs, os.stat is watched (os.path.exists, isfile, isdir use it)


def _kind(path: str) -> str:
    """What is at a path: 'file', 'dir' or 'none' (a generator asks os.path.isfile and decides by it)."""
    import stat as st
    try:
        m = _STAT(path).st_mode
    except (OSError, ValueError):
        return "none"
    return "dir" if st.S_ISDIR(m) else "file" if st.S_ISREG(m) else "other"


def _listing_sha(path: str) -> str | None:
    try:
        return _sha("\0".join(sorted(os.listdir(path))).encode("utf-8"))
    except OSError:
        return None


def _env() -> dict:
    return {k: v for k, v in sorted(os.environ.items()) if k.startswith(("PHYSICS_", "CORE_"))}


_RUN = subprocess.run   # the real one: while a generator runs, subprocess.run is watched


def _command_answer(args, cwd, input_data) -> str:
    r = _RUN(args, cwd=cwd, input=input_data, capture_output=True)
    return _sha(repr((r.returncode, r.stdout, r.stderr)).encode("utf-8"))


def _under_root(p: str) -> str | None:
    p = os.path.abspath(p)
    if not p.startswith(ROOT + os.sep) or p.startswith(_SKIP) or "__pycache__" in p:
        return None
    return os.path.relpath(p, ROOT)


class Watch:
    def __init__(self):
        self.reads: dict[str, str | None] = {}
        self.lists: dict[str, str | None] = {}
        self.kinds: dict[str, str] = {}   # what was there when the generator first asked (os.stat)
        self.writes: set[str] = set()
        self.removed: set[str] = set()
        self.commands: list = []
        self.opaque: list[str] = []   # what makes the run unrepeatable from its inputs
        self.busy = False
        self.in_run = False

    def hook(self, event, args):
        if self.busy:
            return
        self.busy = True
        try:
            if event == "open":
                path, mode, flags = args[0], args[1], args[2]
                if isinstance(path, int) or path is None:
                    return
                rel = _under_root(os.fsdecode(path))
                if rel is None:
                    return
                writing = (any(c in mode for c in "wax+") if isinstance(mode, str)
                           else bool(flags & (os.O_WRONLY | os.O_RDWR | os.O_CREAT | os.O_APPEND | os.O_TRUNC)))
                if writing:
                    self.writes.add(rel)
                    self.removed.discard(rel)
                elif rel not in self.reads and rel not in self.writes:
                    self.reads[rel] = _file_sha(os.path.join(ROOT, rel))
            elif event in ("os.listdir", "os.scandir"):
                path = args[0] if args and args[0] is not None else "."
                if isinstance(path, int):
                    return
                rel = _under_root(os.fsdecode(path))
                if rel is not None and rel not in self.lists:
                    self.lists[rel] = _listing_sha(os.path.join(ROOT, rel))
            elif event in ("os.remove", "os.unlink", "os.rmdir", "shutil.rmtree", "os.rename", "os.replace"):
                for p in args[:2] if event in ("os.rename", "os.replace") else args[:1]:
                    if isinstance(p, (str, bytes, os.PathLike)):
                        rel = _under_root(os.fsdecode(p))
                        if rel is None:
                            continue
                        if event in ("os.rename", "os.replace") and p is args[1]:
                            self.writes.add(rel)
                        elif event == "shutil.rmtree" or event == "os.rmdir":
                            self.opaque.append(f"{event} {rel}")
                        else:
                            self.writes.discard(rel)
                            self.removed.add(rel)
            elif event == "subprocess.Popen" and not self.in_run:
                self.opaque.append(f"command {args[1]!r}")
            elif event in ("os.system", "os.exec", "os.posix_spawn", "os.spawn"):
                self.opaque.append(event)
        finally:
            self.busy = False


def _modules() -> dict[str, str | None]:
    out = {}
    for m in list(sys.modules.values()):
        f = getattr(m, "__file__", None)
        if f:
            rel = _under_root(f)
            if rel is not None:
                out[rel] = _file_sha(os.path.join(ROOT, rel))
    return out


def _still_same(rec: dict, argv: list[str]) -> bool:
    if any(r.startswith("site/") for r in rec.get("reads", {})):   # a page read from site/ is current once the book is made
        sys.path.insert(0, os.path.join(ROOT, "tools"))
        import book_pages
        book_pages.wait_for_book()
    if rec.get("format") != FORMAT or rec.get("argv") != argv or rec.get("env") != _env() or rec.get("python") != sys.version:
        return False
    for rel, h in rec["reads"].items():
        if _file_sha(os.path.join(ROOT, rel)) != h:
            return False
    for rel, k in rec["kinds"].items():
        if _kind(os.path.join(ROOT, rel)) != k:
            return False
    for rel, h in rec["lists"].items():
        if _listing_sha(os.path.join(ROOT, rel)) != h:
            return False
    for args, cwd, inp, h in rec["commands"]:
        if _command_answer(args, cwd, None if inp is None else inp.encode("latin-1")) != h:
            return False
    return all(os.path.exists(os.path.join(CACHE, rec["name"], "blobs", h)) for h in rec["writes"].values())


def _restore(rec: dict) -> int:
    changed = 0
    for rel, h in rec["writes"].items():
        dst = os.path.join(ROOT, rel)
        if _file_sha(dst) != h:
            os.makedirs(os.path.dirname(dst), exist_ok=True)
            shutil.copyfile(os.path.join(CACHE, rec["name"], "blobs", h), dst)
            changed += 1
    for rel in rec["removed"]:
        p = os.path.join(ROOT, rel)
        if os.path.isfile(p):
            os.remove(p)
            changed += 1
    return changed


def main(argv: list[str]) -> int:
    if len(argv) < 2:
        print(__doc__.split("\n\n")[1], file=sys.stderr)
        return 2
    name, script, args = argv[0], argv[1], argv[2:]
    key = [os.path.relpath(os.path.abspath(script), ROOT)] + args
    store = os.path.join(CACHE, name)
    index = os.path.join(store, "inputs.json")
    use = os.environ.get("SITE_MEMO", "1") != "0"
    if use and os.path.exists(index):
        try:
            rec = json.load(open(index, encoding="utf-8"))
        except ValueError:
            rec = None
        if rec and _still_same(rec, key):
            n = _restore(rec)
            print(f"{name}: nothing it reads has changed; its {len(rec['writes'])} files kept ({n} put back)")
            return 0

    w = Watch()
    real_run = _RUN

    def run(cmd, *a, **kw):   # a git command's answer is an input: kept, and asked again next time
        w.in_run = True
        try:
            r = real_run(cmd, *a, **kw)
            args_list = [cmd] if isinstance(cmd, str) else [os.fspath(c) for c in cmd]
            if kw.get("shell") or not args_list or os.path.basename(args_list[0]) != "git" or a:
                w.opaque.append(f"command {args_list!r}")
            else:
                inp = kw.get("input")
                inp_s = None if inp is None else (inp.encode("utf-8") if isinstance(inp, str) else inp).decode("latin-1")
                cwd = kw.get("cwd")
                w.commands.append([args_list, None if cwd is None else os.fspath(cwd), inp_s,
                                   _command_answer(args_list, cwd, None if inp_s is None else inp_s.encode("latin-1"))])
        finally:
            w.in_run = False
        return r

    def stat(path, *a, **kw):   # whether a file is there is an input too (an existing PDF changes a page)
        if not w.busy and not isinstance(path, int):
            rel = _under_root(os.fsdecode(path))
            if rel is not None and rel not in w.kinds and rel not in w.writes:
                w.kinds[rel] = _kind(os.path.join(ROOT, rel))
        return _STAT(path, *a, **kw)

    subprocess.run = run
    os.stat = stat
    sys.addaudithook(w.hook)
    old_argv, old_path = sys.argv, list(sys.path)
    sys.argv = [script] + args
    sys.path.insert(0, os.path.dirname(os.path.abspath(script)))
    code = 0
    try:
        runpy.run_path(script, run_name="__main__")
    except SystemExit as e:
        code = e.code if isinstance(e.code, int) else (0 if e.code is None else 1)
    finally:
        sys.argv, sys.path = old_argv, old_path
        subprocess.run = real_run
        os.stat = _STAT
    w.busy = True   # the hook stays installed: from here on nothing is watched
    if not use or code != 0:
        return code
    if w.opaque:
        print(f"{name}: run every time ({w.opaque[0]}{' ...' if len(w.opaque) > 1 else ''})")
        if os.path.exists(index):
            os.remove(index)
        return code
    reads = dict(w.reads)
    for rel, h in _modules().items():
        reads.setdefault(rel, h)
    writes = {}
    os.makedirs(os.path.join(store, "blobs"), exist_ok=True)
    for rel in sorted(w.writes):
        p = os.path.join(ROOT, rel)
        if not os.path.isfile(p):
            continue
        data = open(p, "rb").read()
        h = _sha(data)
        blob = os.path.join(store, "blobs", h)
        if not os.path.exists(blob):
            with open(blob + ".tmp", "wb") as f:
                f.write(data)
            os.replace(blob + ".tmp", blob)
        writes[rel] = h
    keep = set(writes.values())
    for b in os.listdir(os.path.join(store, "blobs")):
        if b not in keep:
            os.remove(os.path.join(store, "blobs", b))
    rec = {"format": FORMAT, "name": name, "argv": key, "env": _env(), "python": sys.version, "reads": reads,
           "lists": w.lists, "kinds": w.kinds, "commands": w.commands, "writes": writes,
           "removed": sorted(r for r in w.removed if r not in writes)}
    with open(index + ".tmp", "w", encoding="utf-8") as f:
        json.dump(rec, f, indent=0, sort_keys=True)
    os.replace(index + ".tmp", index)
    return code


if __name__ == "__main__":
    sys.exit(main(sys.argv[1:]))
