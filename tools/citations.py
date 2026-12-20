#!/usr/bin/env python3
"""citations: the one citation pass of the pages, pandoc --citeproc on paper/refs.bib with the numeric style below.

The papers' web pages (scripts/webbook.py) and the method page (METHOD.md and the site's method.html, from
procedure/rules.toml by tools/procedure.py) cite through here, so a mark and an entry look the same on all of them:
numbered in order of first citation, as BibTeX's unsrt does in the PDFs; one entry a work, with its DOI.

    CSL                        the citation style (no CSL file ships with pandoc offline, so it is kept here)
    citeproc_args(csl_path)    pandoc's arguments for the pass, the style written at csl_path
    cited_keys(text)           the keys a Markdown text cites ([@key], [@a; @b]), in order of first citation
    references_markdown(keys)  the list of references for those keys, as Markdown: one paragraph an entry,
                               '<a id="ref-key"></a>[n] ...', as pandoc's citeproc writes it; None without pandoc
"""
from __future__ import annotations

import re
import shutil
import subprocess
import tempfile
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
BIB = ROOT / "paper" / "refs.bib"
REFERENCES = "References"
KEY = r"[A-Za-z0-9][A-Za-z0-9:_-]*"
CITATION = re.compile(r"\[(@" + KEY + r"(?:\s*;\s*@" + KEY + r")*)\]")

CSL = """<?xml version="1.0" encoding="utf-8"?>
<style xmlns="http://purl.org/net/xbiblio/csl" class="in-text" version="1.0" demote-non-dropping-particle="sort-only">
  <info><title>Numeric, order of citation (unsrt-like)</title><id>webbook-numeric</id><updated>2026-12-10T00:00:00+00:00</updated></info>
  <macro name="author"><names variable="author"><name initialize-with=". " delimiter=", " and="text" delimiter-precedes-last="never"/><substitute><names variable="editor"/><text variable="publisher"/></substitute></names></macro>
  <macro name="year"><choose><if variable="issued"><date variable="issued"><date-part name="year"/></date></if></choose></macro>
  <citation collapse="citation-number">
    <sort><key variable="citation-number"/></sort>
    <layout prefix="[" suffix="]" delimiter=", "><group delimiter=", "><text variable="citation-number"/><text variable="locator"/></group></layout>
  </citation>
  <bibliography second-field-align="flush" entry-spacing="0">
    <layout suffix=".">
      <text variable="citation-number" prefix="[" suffix="] "/>
      <group delimiter=", ">
        <text macro="author"/>
        <text variable="title" quotes="true"/>
        <choose>
          <if type="book"><text variable="publisher"/></if>
          <else><group delimiter=" "><text variable="container-title" form="short" font-style="italic"/><text variable="volume" font-weight="bold"/><text variable="page"/></group></else>
        </choose>
        <text macro="year" prefix="(" suffix=")"/>
        <choose><if variable="DOI"><text variable="DOI" prefix="https://doi.org/"/></if><else-if variable="URL"><text variable="URL"/></else-if></choose>
      </group>
    </layout>
  </bibliography>
</style>
"""


def citeproc_args(csl_path: str) -> list[str]:
    """pandoc's arguments for the citation pass; the style is written at csl_path."""
    Path(csl_path).write_text(CSL)
    return ["--citeproc", "--bibliography", str(BIB), "--csl", csl_path,
            "-M", f"reference-section-title={REFERENCES}", "-M", "link-citations=true"]


def cited_keys(text: str) -> list[str]:
    out: list[str] = []
    for m in CITATION.finditer(text):
        for k in re.findall("@(" + KEY + ")", m.group(1)):
            if k not in out:
                out.append(k)
    return out


def references_markdown(keys: list[str]) -> str | None:
    """The entries of `keys`, numbered in that order, by pandoc's citeproc with the pages' style; None without pandoc."""
    if not keys or shutil.which("pandoc") is None:
        return None if keys else ""
    with tempfile.TemporaryDirectory() as d:
        src = Path(d) / "in.md"
        src.write_text(" ".join(f"[@{k}]" for k in keys) + "\n")
        r = subprocess.run(["pandoc", "-f", "markdown", "-t", "gfm", "--wrap=none", *citeproc_args(d + "/numeric.csl"),
                            str(src)], capture_output=True, text=True)
    if r.returncode != 0 or r.stderr.strip():
        raise RuntimeError(f"pandoc --citeproc on {keys}: {r.stderr.strip() or r.returncode}")
    entries = re.findall(r'(?s)<div id="ref-(' + KEY + r')" class="csl-entry">\s*<span class="csl-left-margin">\\\[(\d+)\\\] '
                         r'</span><span class="csl-right-inline">(.*?)</span>\s*</div>', r.stdout)
    if [k for k, _, _ in entries] != keys:
        raise RuntimeError(f"pandoc listed {[k for k, _, _ in entries]} for {keys}")
    return "\n\n".join(f'<a id="ref-{k}"></a>[{n}] {text.strip()}' for k, n, text in entries) + "\n"


if __name__ == "__main__":
    import sys
    print(references_markdown(sys.argv[1:]) or "", end="")
