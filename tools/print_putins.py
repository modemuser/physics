#!/usr/bin/env python3
"""Static fallback for #print putins and #putin_users (requires no Lean build).

Reads:
  1. Put-in definitions and metadata from src/lean/Physics/PutIns.lean.
  2. `**Rests on:**` header lines across src/lean/.
  3. Direct occurrences of PutIns symbols in Lean code (per file and declaration).
  4. Static import graph across src/lean/ to estimate transitive downstream modules.
"""
import argparse
import collections
import glob
import os
import re
import sys

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
LEAN = os.path.join(ROOT, "src", "lean")
LIBS = ("Physics", "Laws", "Reached", "Mixed", "TopDown", "Contrib")


def strip_lean_comments(txt: str) -> str:
    out, i, n, depth = [], 0, len(txt), 0
    while i < n:
        if depth == 0 and txt[i:i+2] == "/-":
            depth = 1; out.append("  "); i += 2
        elif depth > 0 and txt[i:i+2] == "/-":
            depth += 1; out.append("  "); i += 2
        elif depth > 0 and txt[i:i+2] == "-/":
            depth -= 1; out.append("  "); i += 2
        elif depth == 0 and txt[i:i+2] == "--":
            while i < n and txt[i] != "\n":
                out.append(" "); i += 1
        elif depth > 0:
            out.append("\n" if txt[i] == "\n" else " "); i += 1
        else:
            out.append(txt[i]); i += 1
    return "".join(out)


def parse_putins():
    src = open(os.path.join(LEAN, "Physics/PutIns.lean"), encoding="utf-8").read()
    pat = re.compile(
        r"/--\s*Record\(s\):([^\n]+)\n([\s\S]*?)Kind:\s*([^\n]+)\nWithout it:\s*([\s\S]*?)-/\s*(?:abbrev|structure|def)\s+(\w+)"
    )
    entries = []
    for m in pat.finditer(src):
        recs = [x.strip(" `.") for x in m.group(1).split(",") if x.strip(" `.")]
        desc = " ".join(line.strip() for line in m.group(2).splitlines() if line.strip())
        kind = m.group(3).strip().rstrip(".")
        without = " ".join(line.strip() for line in m.group(4).splitlines() if line.strip())
        name = m.group(5)
        entries.append({
            "name": name,
            "records": recs,
            "desc": desc,
            "kind": kind,
            "without_it": without,
        })
    return entries


def extract_module_docstring(txt: str):
    i, n, depth = 0, len(txt), 0
    while i < n:
        if depth == 0 and txt[i:i+2] == "--":
            while i < n and txt[i] != "\n":
                i += 1
        elif depth == 0 and txt[i:i+3] == "/-!":
            start = i
            depth = 1
            i += 3
            while i < n and depth > 0:
                if txt[i:i+2] == "/-":
                    depth += 1; i += 2
                elif txt[i:i+2] == "-/":
                    depth -= 1; i += 2
                else:
                    i += 1
            return txt[start:i]
        elif depth == 0 and txt[i:i+2] == "/-":
            depth = 1; i += 2
        elif depth > 0 and txt[i:i+2] == "/-":
            depth += 1; i += 2
        elif depth > 0 and txt[i:i+2] == "-/":
            depth -= 1; i += 2
        else:
            i += 1
    return ""


def parse_rests_on(doc: str):
    m = re.search(r"(?m)^\*\*Rests on:\*\*\s*(.+)$", doc)
    if not m:
        return []
    val = m.group(1).strip()
    if val.startswith("none"):
        return []
    return [x.strip() for x in val.split(",") if x.strip()]


def collect_project_data(putin_names):
    files = []
    for lib in LIBS:
        d = os.path.join(LEAN, lib)
        if os.path.isdir(d):
            files.extend(sorted(glob.glob(os.path.join(d, "**", "*.lean"), recursive=True)))
        rf = os.path.join(LEAN, f"{lib}.lean")
        if os.path.isfile(rf):
            files.append(rf)

    putin_re = re.compile(r"\b(" + "|".join(re.escape(p) for p in putin_names) + r")\b")
    decl_re = re.compile(
        r"(?m)^(?:noncomputable\s+|private\s+|protected\s+)?(?:theorem|lemma|def|abbrev|structure|inductive)\s+([\w'.]+)"
    )

    mod_info = {}
    rev_graph = collections.defaultdict(set)
    for fp in files:
        mod = os.path.relpath(fp, LEAN)[:-5].replace(os.sep, ".")
        if mod == "Physics.PutIns":
            continue
        txt = open(fp, encoding="utf-8", errors="replace").read()
        doc = extract_module_docstring(txt)
        rests = parse_rests_on(doc)
        code = strip_lean_comments(txt)
        imps = re.findall(r"^import\s+([\w.]+)", code, re.M)
        for imp in imps:
            rev_graph[imp].add(mod)

        direct_hits = sorted(set(putin_re.findall(code)))
        decl_hits = collections.defaultdict(list)
        if direct_hits:
            decls = list(decl_re.finditer(code))
            for idx, dm in enumerate(decls):
                start = dm.start()
                end = decls[idx + 1].start() if idx + 1 < len(decls) else len(code)
                chunk = code[start:end]
                used = sorted(set(putin_re.findall(chunk)))
                if used:
                    dname = dm.group(1)
                    qname = dname if dname.startswith(mod + ".") else f"{mod}.{dname}"
                    for u in used:
                        decl_hits[u].append(qname)

        mod_info[mod] = {
            "path": os.path.relpath(fp, ROOT),
            "rests": rests,
            "direct": direct_hits,
            "decl_hits": dict(decl_hits),
            "imports": imps,
        }

    return mod_info, rev_graph


def transitive_importers(seeds, rev_graph):
    seen = set(seeds)
    stack = list(seeds)
    while stack:
        cur = stack.pop()
        for nxt in rev_graph.get(cur, ()):
            if nxt not in seen:
                seen.add(nxt)
                stack.append(nxt)
    return sorted(seen - set(seeds))


def transitive_imports(mod, mod_info):
    seen = set()
    stack = list(mod_info.get(mod, {}).get("imports", []))
    while stack:
        cur = stack.pop()
        if cur in seen or cur not in mod_info:
            continue
        seen.add(cur)
        stack.extend(mod_info[cur]["imports"])
    return sorted(seen)


def main():
    ap = argparse.ArgumentParser(description="Static fallback for #print putins and #putin_users.")
    ap.add_argument("--putin", help="Show users for a single put-in name.")
    ap.add_argument("--file", help="Show put-ins for a single Lean file or module name.")
    ap.add_argument("--markdown", action="store_true", help="Format output as Markdown.")
    args = ap.parse_args()

    entries = parse_putins()
    by_name = {e["name"]: e for e in entries}
    mod_info, rev_graph = collect_project_data(list(by_name))

    if args.file:
        key = args.file
        if key.endswith(".lean"):
            rel = os.path.relpath(os.path.abspath(key), LEAN) if os.path.isabs(key) else key.removeprefix("src/lean/")
            key = rel[:-5].replace("/", ".")
        if key not in mod_info:
            print(f"Module not found: {args.file}", file=sys.stderr)
            sys.exit(1)
        info = mod_info[key]
        trans_imps = transitive_imports(key, mod_info)
        trans_putins = sorted({
            p for m in [key] + trans_imps
            for p in set(mod_info[m]["rests"]) | set(mod_info[m]["direct"])
        })
        print(f"File: {info['path']} ({key})")
        print(f"  Rests on (header): {info['rests'] or ['none (mathematics only)']}")
        print(f"  Direct hypotheses: {info['direct'] or ['none']}")
        print(f"  Transitive put-ins (header + direct): {trans_putins or ['none']}")
        return

    targets = [args.putin] if args.putin else [e["name"] for e in entries]
    for name in targets:
        if name not in by_name:
            print(f"Unknown put-in: {name}", file=sys.stderr)
            sys.exit(1)
        e = by_name[name]
        direct_mods = sorted(m for m, info in mod_info.items() if name in info["direct"])
        rests_mods = sorted(m for m, info in mod_info.items() if name in info["rests"])
        all_seed_mods = sorted(set(direct_mods) | set(rests_mods))
        trans_mods = transitive_importers(all_seed_mods, rev_graph)
        direct_decls = sorted(d for m in direct_mods for d in mod_info[m]["decl_hits"].get(name, []))

        if args.markdown:
            print(f"### `{name}` ({e['kind']}; records: {', '.join(f'`{r}`' for r in e['records'])})")
            print(f"- **Without it:** {e['without_it']}")
            print(f"- **Direct declarations ({len(direct_decls)}):** " + (", ".join(f"`{d}`" for d in direct_decls) if direct_decls else "none"))
            print(f"- **Rests on header modules ({len(rests_mods)}):** " + (", ".join(f"`{m}`" for m in rests_mods) if rests_mods else "none"))
            print(f"- **Transitive downstream importers ({len(trans_mods)} modules):** " + (f"{len(trans_mods)} modules" if trans_mods else "0"))
            print()
        else:
            print(f"{name} [{e['kind']}] ({', '.join(e['records'])})")
            print(f"  direct modules ({len(direct_mods)}): {', '.join(direct_mods) or 'none'}")
            print(f"  direct decls ({len(direct_decls)}): {', '.join(direct_decls) or 'none'}")
            print(f"  Rests on modules ({len(rests_mods)}): {', '.join(rests_mods) or 'none'}")
            print(f"  transitive downstream importers: {len(trans_mods)} modules")
            if args.putin and trans_mods:
                for tm in trans_mods:
                    print(f"    -> {tm}")


if __name__ == "__main__":
    main()
