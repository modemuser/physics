#!/usr/bin/env python3
"""The web book: paper/note.tex -> note.html, paper/letter.tex -> letter.html, paper/article.tex -> article.html and paper/book.tex (with its \\input files under paper/book/) -> book.html,
and paper/questions.tex -> questions.html when it exists. Citations: pandoc --citeproc on paper/refs.bib,
numbered in order of first citation, the references at the end of each page
(read only on the .tex; the pages are generated, never edit by hand). Uses pandoc with
scripts/webbook.lua, the CSS below, and scripts/webbook_live.json (figure
name -> holodeck scene). Run from anywhere: python3 scripts/webbook.py"""
import json, os, re, subprocess, sys, tempfile, html

root = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
sys.dont_write_bytecode = True
sys.path.insert(0, os.path.join(root, 'tools'))
import site_common   # the site's one menu, its stylesheet and the theme button (tools/site_common.py)
SITE = root + '/site'   # the pages are written here, as GitHub Pages serves them (not tracked; tools/build_site.sh)
# the base page style (colours of both themes, body type); taken over from the retired scripts/spine.py
CSS = """
:root { --bg:#fbfaf7; --fg:#1c1b19; --muted:#6b675f; --line:#dcd8cf; --panel:#f3f0e9; --lean:#1f7a4d; --acc:#7a4b1f; }
@media (prefers-color-scheme: dark) { :root:not([data-theme="light"]) { --bg:#16161a; --fg:#e8e6e1; --muted:#9a968d; --line:#33333b; --panel:#1e1e24; --lean:#5fd39a; --acc:#e0a66b; } }
:root[data-theme="dark"] { --bg:#16161a; --fg:#e8e6e1; --muted:#9a968d; --line:#33333b; --panel:#1e1e24; --lean:#5fd39a; --acc:#e0a66b; }
* { box-sizing: border-box; } html { scroll-behavior: smooth; }
body { margin:0; background:var(--bg); color:var(--fg); font: 17px/1.6 Georgia, 'Iowan Old Style', 'Times New Roman', serif; }
.wrap { display:grid; grid-template-columns: 17rem minmax(0, 46rem); gap: 2.5rem; max-width: 68rem; margin: 0 auto; padding: 1.5rem 1rem 6rem; }
.wrap > nav { position: sticky; top: 1rem; align-self: start; max-height: calc(100vh - 2rem); overflow:auto; font: 13px/1.4 -apple-system, 'Helvetica Neue', Arial, sans-serif; }
.wrap > nav h2 { font-size: 11px; letter-spacing: .06em; text-transform: uppercase; color: var(--muted); margin: 1.1em 0 .3em; }
.wrap > nav a { display:block; color: inherit; text-decoration:none; padding: 2px 0 2px 8px; border-left: 2px solid transparent; }
.wrap > nav a:hover { border-left-color: var(--acc); } .wrap > nav a.empty { color: var(--muted); }
.wrap > nav .ch { font-weight: 600; margin-top: .8em; padding-left: 0; }
header h1 { font-size: 2rem; line-height: 1.2; margin: .2em 0 .2em; } header .sub { font-size: 1.15rem; margin: 0 0 .4em; } header .by { color: var(--muted); font-style: italic; }
.abstract { border-left: 3px solid var(--line); padding-left: 1rem; color: var(--fg); }
h1.part { font-size: 1.15rem; letter-spacing: .06em; text-transform: uppercase; margin: 4rem 0 0; padding: .6rem 0; border-top: 3px solid var(--line); border-bottom: 1px solid var(--line); }
.navpart { font-size: .72rem; letter-spacing: .05em; text-transform: uppercase; margin: .9rem 0 .2rem; opacity: .7; }
h2.chapter { font-size: 1.45rem; margin: 3.2rem 0 .4rem; padding-top: 1rem; border-top: 1px solid var(--line); }
table.tab { border-collapse: collapse; margin: 1rem 0; font-size: .95em; } table.tab th, table.tab td { text-align: left; padding: .3rem .9rem .3rem 0; border-bottom: 1px solid var(--line); vertical-align: top; } table.tab th { font: 600 13px/1.4 -apple-system, 'Helvetica Neue', Arial, sans-serif; color: var(--muted); }
h3 { font-size: 1.15rem; line-height: 1.35; margin: 2.2rem 0 .5rem; } h4 { font-size: 1rem; margin: 1.4rem 0 .3rem; }
.num { color: var(--muted); font-weight: 400; margin-right: .5em; font-variant-numeric: tabular-nums; }
main a { color: var(--acc); } p { margin: .7em 0; } .lead { font-size: 1.02em; }
.todo { color: var(--muted); font-style: italic; border: 1px dashed var(--line); border-radius: 6px; padding: .5em .8em; font-size: .92em; }
.box { background: var(--panel); border: 1px solid var(--line); border-radius: 8px; padding: .7rem 1rem; margin: 1rem 0; font: 14px/1.5 -apple-system, 'Helvetica Neue', Arial, sans-serif; }
.box h5 { margin: 0 0 .3em; font-size: 11px; letter-spacing: .06em; text-transform: uppercase; color: var(--muted); }
.box ul { margin: .2em 0; padding-left: 0; list-style: none; } .box li { margin: .35em 0; }
.lev { font-size: 11px; padding: 0 6px; border-radius: 8px; border: 1px solid var(--line); white-space: nowrap; margin-right: .4em; }
.lev-lean { color: var(--lean); border-color: var(--lean); } .lev-reading { border-style: dashed; color: var(--muted); }
.note { color: var(--muted); } .ptr, .recs { font-size: 12px; color: var(--muted); } .ptr a, .recs a { color: inherit; }
dl.terms { margin: .2em 0; } dl.terms dt { font-weight: 600; float: left; clear: left; margin-right: .5em; } dl.terms dd { margin: 0 0 .3em 0; }
.meter { display:flex; height: 8px; border-radius: 4px; overflow:hidden; border: 1px solid var(--line); margin: .4em 0 .2em; }
.meter i { display:block; } .m-lean { background: var(--lean); } .m-exact { background: var(--acc); } .m-numeric { background: var(--acc); opacity:.55; } .m-reading { background: var(--line); }
.small { font: 13px/1.45 -apple-system, 'Helvetica Neue', Arial, sans-serif; color: var(--muted); }
.fig { margin: 1.4rem 0; } .fig svg { max-width: 100%; height: auto; } .fig h4 { margin: 0 0 .4em; } .moves a { color: var(--acc); } .fig figcaption { font: 13px/1.45 -apple-system, 'Helvetica Neue', Arial, sans-serif; color: var(--muted); margin-top: .4em; }
.cite { font-size: .85em; } .missing { color: #c0392b; font-size: .85em; } ol.refs { font: 14px/1.5 -apple-system, 'Helvetica Neue', Arial, sans-serif; padding-left: 2em; } ol.refs li { margin: .4em 0; }
.math.display { display:block; margin: .8em 0; overflow-x:auto; } code { font-size: .88em; }
@media (max-width: 860px) { .wrap { grid-template-columns: minmax(0,1fr); } .wrap > nav { position: static; max-height: none; } }
@media print { .wrap > nav { display:none; } .wrap { display:block; } .box { break-inside: avoid; } }
"""
EXTRA = """
:root { --link:#8f4f12; --blank:#a03c14; }
@media (prefers-color-scheme: dark) { :root:not([data-theme="light"]) { --link:#e6ad72; --blank:#e3876a; } }
:root[data-theme="dark"] { --link:#e6ad72; --blank:#e3876a; }
.wb a, .wb a:visited { color: var(--link); text-decoration: underline; text-decoration-thickness: 1px; text-underline-offset: 2px; text-decoration-color: color-mix(in srgb, var(--link) 35%, transparent); }
.wb a:hover { text-decoration-color: var(--link); }
.wb a[role="doc-biblioref"], .wb .citation a { text-decoration: none; }
.wb div.center { text-align: center; font-size: 0.92em; margin: 0.6rem 0 1.2rem; }
.wbpage { display: grid; grid-template-columns: minmax(0, 46rem); justify-content: center; gap: 0 3.5rem; max-width: 72rem; margin: 0 auto; padding: 0 1.2rem 6rem; }
@media (min-width: 1100px) { .wbpage.hastoc { grid-template-columns: 15rem minmax(0, 46rem); } }
.wb { min-width: 0; }
details.wbtoc { font: 13px/1.45 -apple-system, 'Helvetica Neue', Arial, sans-serif; margin: .4rem 0 1rem; }
details.wbtoc > summary { cursor: pointer; color: var(--muted); font-size: 11px; letter-spacing: .07em; text-transform: uppercase; margin-bottom: .4rem; }
@media (min-width: 1100px) { details.wbtoc { position: sticky; top: 1rem; max-height: calc(100vh - 2rem); overflow-y: auto; margin: 2.2rem 0 0; padding-right: .4rem; } }
.wbtoc ul { list-style: none; margin: 0; padding: 0; }
.wbtoc li a, .wbtoc li a:visited { display: block; color: var(--fg); opacity: .78; text-decoration: none; padding: 2px 0 2px 8px; border-left: 2px solid transparent; }
.wbtoc li a:hover, .wbtoc li a.here { opacity: 1; border-left-color: var(--acc); }
.wbtoc li.t1 a { font-weight: 600; opacity: .95; margin-top: .55rem; }
.wbtoc li.k-part a { text-transform: uppercase; letter-spacing: .05em; font-size: 11.5px; margin-top: 1rem; }
.wbtoc li.t2 a { padding-left: 16px; } .wbtoc li.k-chapter a { padding-left: 8px; font-weight: 600; margin-top: .35rem; }
.wbtoc li.t3 a { padding-left: 20px; font-size: 12.5px; }
.wbtoc .num { color: var(--muted); font-variant-numeric: tabular-nums; margin-right: .25em; }
.wbtoc details.wbch > summary { list-style: none; cursor: default; position: relative; }
.wbtoc details.wbch > summary::-webkit-details-marker { display: none; }
.wbtoc details.wbch > summary::before { content: '\\25B8'; position: absolute; left: -6px; top: 3px; font-size: 10px; color: var(--muted); cursor: pointer; transition: transform .15s; }
.wbtoc details.wbch[open] > summary::before { transform: rotate(90deg); }
.wbtoc details.wbch > ul { margin-bottom: .3rem; }
h1.title { font-size: 2.05rem; line-height: 1.22; margin: 1.6rem 0 .7rem; letter-spacing: -.01em; }
p.subtitle { font-size: 1.28rem; line-height: 1.38; margin: -.2rem 0 1rem; color: var(--fg); opacity: .86; }
p.author { color: var(--muted); font-style: italic; margin: 0 0 1.4rem; }
.wb h2 { font-size: 1.5rem; line-height: 1.25; margin: 3.2rem 0 .8rem; padding-top: 1rem; border-top: 1px solid var(--line); }
.wb h2.chapter { font-size: 1.75rem; margin-top: 3.6rem; }
.wb h2.part { font-size: 1.05rem; letter-spacing: .09em; text-transform: uppercase; text-align: center; margin: 5rem 0 1.4rem; padding: 1.1rem 0; border-top: 3px double var(--line); border-bottom: 1px solid var(--line); }
.wb h3 { font-size: 1.22rem; line-height: 1.3; margin: 2.4rem 0 .55rem; }
.wb h4 { font-size: 1.05rem; margin: 1.7rem 0 .4rem; }
.wb h2 .num, .wb h3 .num, .wb h4 .num { color: var(--muted); font-weight: 400; margin-right: .5em; font-variant-numeric: tabular-nums; }
.wb h2.part .num { display: block; font-size: .8rem; margin: 0 0 .3rem; }
.wb .runin strong { font-weight: 700; }
.wb p { margin: .75em 0; hyphens: auto; -webkit-hyphens: auto; }
.wb ul, .wb ol { padding-left: 1.4rem; } .wb li { margin: .25em 0; }
.wb mjx-container[display="true"] { overflow-x: auto; overflow-y: hidden; padding: .15em 0; }
.wb table { margin: 1.2rem 0; } .wb th { font: 600 12.5px/1.4 -apple-system, 'Helvetica Neue', Arial, sans-serif; color: var(--muted); text-align: left; border-bottom: 1.5px solid var(--muted); vertical-align: bottom; }
.wb td { vertical-align: top; } .wb tbody tr:nth-child(even) td { background: color-mix(in srgb, var(--panel) 70%, transparent); }
.wb figure { margin: 1.6rem 0; text-align: center; } .wb figcaption { text-align: left; margin-top: .5rem; }
.wb #refs { font-size: 14px; } .wb hr { border: 0; border-top: 1px solid var(--line); margin: 2rem 0; }

.wbmk { font: 11px/1 -apple-system, Arial, sans-serif; color: var(--muted); white-space: nowrap; }
.wbmk a { color: var(--muted); text-decoration: none; border-bottom: 1px dotted var(--muted); }
.wbmk-L { color: var(--lean); } .wbmk-L a { color: var(--lean); border-color: var(--lean); }
.wbblank { color: var(--blank); font: 12px -apple-system, Arial, sans-serif; } .wbline { display:inline-block; width:2.2em; border-bottom:1px solid var(--blank); }
figure.wbfig { margin: 1.4rem 0; } figure.wbfig img { background:#fff; } figcaption { font-size: 14px; color: var(--muted); }
.livecap { font: 12px -apple-system, Arial, sans-serif; color: var(--muted); margin-top:.3rem; }
table { border-collapse: collapse; font-size: 14px; display:block; overflow-x:auto; } th, td { padding: .2rem .5rem; border-bottom: 1px solid var(--line); }
.csl-entry { display:flex; gap:.5rem; font-size:14px; margin:.25rem 0; } .csl-left-margin { min-width:2.8em; color: var(--muted); }
.citation a { text-decoration:none; }
h1.title { font-size: 1.8rem; } .quote, blockquote { border-left: 3px solid var(--line); margin-left:0; padding-left:1rem; color: var(--muted); }
"""

# Citations: pandoc --citeproc on paper/refs.bib, numbered in order of first citation (as BibTeX's unsrt does in the PDFs).
# No CSL file ships with pandoc offline, so the style is kept here and written next to the temporary input.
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

REPO_URL = 'https://github.com/modemuser/physics'   # home: the repository, where the README is the front door

def nav(page):
    """The site's one menu (tools/site_common.site_nav, Read marked) and the papers' own sub-links, one secondary
    line under the page's title: the four levels, the questions, how it was made, and this page's PDF."""
    items = [('Note', 'note.html', 'paper/note.pdf', 'note'), ('Letter', 'letter.html', 'paper/letter.pdf', 'letter'),
             ('Article', 'article.html', 'paper/article.pdf', 'article'), ('Book', 'book.html', 'paper/book.pdf', 'book')]
    if os.path.exists(root + '/paper/questions.tex'): items.append(('Questions', 'questions.html', 'paper/questions.pdf', 'questions'))
    if os.path.exists(root + '/METHOD.md'):
        items.append(('Method', 'method.html', None, 'method'))
        items.append(('Code', 'method.html#code', None, 'code'))
    if os.path.exists(root + '/HOW-IT-WAS-MADE.md'): items.append(('How it was made', 'how-it-was-made.html', None, 'made'))
    if HOLO: items.append(('The illustrated article', 'article-illustrated.html', None, 'article-illustrated'))
    # with a version (CI writes paper/version.tex) the PDFs carry their download names (10 Dec):
    # paper/Exceptional-Universe-<Level>-<version>.pdf; without one, the local build's paper/<level>.pdf
    vf = os.path.join(root, 'paper', 'version.tex')
    ver = re.search(r'\\paperversion\}\{([^}]*)\}', open(vf).read()).group(1) if os.path.exists(vf) else None
    links, current, pdf_here = [], '', None
    for name, href, pdf, key in items:
        links.append((name, href))
        if key == page or (page == 'article-illustrated' and key == 'article'):
            current = name if key == page else current
            if pdf:
                stem = pdf[len('paper/'):-len('.pdf')]
                pdf_here = f'paper/Exceptional-Universe-{stem[:1].upper()}{stem[1:]}-{ver}.pdf' if ver else pdf
    if pdf_here: links.append(('PDF of this page', pdf_here))
    return site_common.site_nav(active='read', prefix=''), site_common.subnav(links, current=current)

def balanced(s, i):
    """s[i] == '{'; return index after the matching '}'."""
    d = 0
    while i < len(s):
        c = s[i]
        if c == '\\': i += 2; continue
        d += (c == '{') - (c == '}'); i += 1
        if d == 0: return i
    raise ValueError('unbalanced')

def inline_inputs(tex):
    """The book inputs one file per section (paper/book/...): pandoc gets them inlined."""
    return re.sub(r'^\\input\{([^}]+)\}', lambda m: inline_inputs(open(f'{root}/paper/{m.group(1)}.tex').read()), tex, flags=re.M)

LEVELS = [('note', 'Note', 'note.html'), ('letter', 'Letter', 'letter.html'), ('article', 'Article', 'article.html'), ('book', 'Book', 'book.html')]

def levels_line(m):
    """paper/levels.tex's line under each title, for the web: the present level in bold, the others linked."""
    now = m.group(1)
    items = [f'\\textbf{{{n}}}' if k == now else f'\\href{{{u}}}{{{n}}}' for k, n, u in LEVELS]
    note = ('Beside them: these questions and answers, the objections a referee asks first.' if now == 'questions'
            else 'One work at four lengths: each says what the shorter ones say, with more of the detail and the proofs.')
    return '\\begin{center}' + ' · '.join(items) + '\\\\ \\emph{' + note + '}\\end{center}'

CONTACT = 'physics@misera.org'   # the public contact address (plain in the PDFs; put together in the browser on the pages)

def pre(tex):
    tex = tex.replace(r'>{\raggedright\arraybackslash}', '')   # pandoc eats the first character of every cell after such a column prefix (11 Dec); the PDF keeps it
    tex = tex.replace('\\href{mailto:' + CONTACT + '}{' + CONTACT + '}', ' WBMAILTOKEN')
    tex = re.sub(r'^\\input\{levels\}\s*$', '', tex, flags=re.M)
    tex = re.sub(r'\\levels\{(\w+)\}', levels_line, tex)
    tex = inline_inputs(tex)
    tex = re.sub(r'^\\newcommand\{\\(mk|blank)\}.*$', '', tex, flags=re.M)
    # the PDF's restyled headings (\renewcommand\section{\@startsection...}) hide the headings from pandoc: drop them
    tex = re.sub(r'\\renewcommand\\(?:sub)*(?:section|paragraph)(?=\{)', lambda m: '\\WBDROPDEF', tex)
    while '\\WBDROPDEF' in tex:
        k = tex.index('\\WBDROPDEF'); tex = tex[:k] + tex[balanced(tex, k + len('\\WBDROPDEF')):]
    # the version: paper/version.tex (written by CI from the git tag), else 'draft'; the web pages carry no date
    vf = os.path.join(os.path.dirname(os.path.abspath(__file__)), '..', 'paper', 'version.tex')
    ver = re.search(r'\\paperversion\}\{([^}]*)\}', open(vf).read()).group(1) if os.path.exists(vf) else 'draft'
    tex = tex.replace('\\paperversion, \\today', ver).replace('\\paperversion', ver)
    tex = tex.replace('\\today', '').replace('\\relax', '')
    # the references are made by --citeproc at the end of the page; drop the BibTeX lines
    tex = re.sub(r'^[ \t]*\\bibliography(?:style)?\{[^}]*\}[ \t]*$', '', tex, flags=re.M)
    out = ''; i = 0
    pat = re.compile(r'\\(mk|blank)(?![a-zA-Z])')
    while True:
        m = pat.search(tex, i)
        if not m: out += tex[i:]; break
        out += tex[i:m.start()]; j = m.end()
        while tex[j] in ' ': j += 1
        e = balanced(tex, j); a = tex[j+1:e-1]
        if m.group(1) == 'mk':
            out += '\\href{#wbmk}{' + a + '}'; i = e
        else:
            while tex[e] in ' ': e += 1
            e2 = balanced(tex, e); b = tex[e+1:e2-1]
            out += '\\href{#wbblank-' + a + '}{' + (b if b.strip() != '\\relax' else '') + '}'; i = e2
    return out

def build(tex_name, out_name, page, title):
    md = tex_name.endswith('.md')   # a Markdown page at the repository's root (HOW-IT-WAS-MADE.md), else a paper in paper/
    src = f'{root}/{tex_name}' if md else f'{root}/paper/{tex_name}'
    tex = open(src).read() if md else pre(open(src).read())
    d = tempfile.mkdtemp()
    inp = d + ('/in.md' if md else '/in.tex')
    open(inp, 'w').write(tex)
    live = {k: v for k, v in json.load(open(root + '/scripts/webbook_live.json')).items() if os.path.exists(root + '/' + v)}   # a live figure only where its page is here
    meta = {'wblive': live}; json.dump(meta, open(d + '/meta.json', 'w'))
    menu, sublinks = nav(page)
    tpl = f'''<!DOCTYPE html>
<html lang="en"><head><meta charset="utf-8"><meta name="viewport" content="width=device-width, initial-scale=1">
<title>{html.escape(title)}</title>
{site_common.theme_init_script()}
<style>{CSS}{EXTRA}</style>
{site_common.site_nav_style()}
$math$
$for(header-includes)$$header-includes$$endfor$
</head><body>
{menu}
<div class="wbpage$if(wbtoc)$ hastoc$endif$">
$if(wbtoc)$<details class="wbtoc" id="wbtoc"><summary>Contents</summary>$wbtoc$</details>$endif$
<article class="wb">
$if(title)$<h1 class="title">$title$</h1>$endif$
{sublinks}
$if(author)$<p class="author">$for(author)$$author$$endfor$</p>$endif$
$body$
<p class="livecap">Generated by scripts/webbook.py from {tex_name if md else 'paper/' + tex_name}; never edit by hand.{'' if md else ' Marks: L proven in Lean, C computed exactly, D computed in digits; each links to the index of records.'}</p>
</article></div>
<script>(function () {{ var t = document.getElementById('wbtoc'); if (!t) return;
  var wide = matchMedia('(min-width: 1100px)'); function fit() {{ t.open = wide.matches; }} fit(); wide.addEventListener('change', fit);
  var links = Array.prototype.slice.call(t.querySelectorAll('a')), heads = links.map(function (a) {{ return document.getElementById(a.getAttribute('href').slice(1)); }});
  var auto = null;
  Array.prototype.forEach.call(t.querySelectorAll('details.wbch > summary'), function (sm) {{ sm.addEventListener('click', function (e) {{
    if (e.target.closest('a')) return; e.preventDefault(); var d = sm.parentNode; d.open = !d.open; if (d.open) d.dataset.kept = '1'; else delete d.dataset.kept; }}); }});
  var cur = null; function spy() {{ var i, best = -1, bt = -Infinity, y; for (i = 0; i < heads.length; i++) if (heads[i]) {{ y = heads[i].getBoundingClientRect().top; if (y < 120 && y >= bt) {{ bt = y; best = i; }} }}
    if (best === cur) return; if (cur !== null && links[cur]) links[cur].classList.remove('here'); cur = best;
    if (best >= 0) {{ links[best].classList.add('here'); var ch = links[best].closest('details.wbch'); if (ch !== auto) {{ if (auto && !auto.dataset.kept) auto.open = false; if (ch && !ch.open) {{ ch.open = true; auto = ch; }} else auto = null; }} if (wide.matches) {{ var lr = links[best].getBoundingClientRect(), tr = t.getBoundingClientRect(); if (lr.top < tr.top + 30 || lr.bottom > tr.bottom - 30) t.scrollTop += lr.top - tr.top - tr.height / 3; }} }} }}
  addEventListener('scroll', spy, {{ passive: true }}); spy(); }})();</script>
{site_common.theme_toggle_script()}
</body></html>'''
    open(d + '/tpl.html', 'w').write(tpl)
    open(d + '/numeric.csl', 'w').write(CSL)
    # metadata for the Lua filter
    open(d + '/meta.yaml', 'w').write('---\nwblive:\n' + ''.join(f'  {k}: "{v}"\n' for k, v in live.items()) + '---\n')
    cmd = ['pandoc', '-f', 'markdown' if md else 'latex+raw_tex', '-t', 'html5', '--math-method=mathjax', '--template', d + '/tpl.html', '--metadata-file', d + '/meta.yaml',
           '-M', 'wbkind=' + ('essay' if md else 'book' if page == 'book' else 'paper'),
           '--lua-filter', root + '/scripts/webbook.lua',
           '--citeproc', '--bibliography', root + '/paper/refs.bib', '--csl', d + '/numeric.csl',
           '-M', 'reference-section-title=References', '-M', 'link-citations=true', '--wrap=none', '-o', f'{SITE}/{out_name}', inp]
    r = subprocess.run(cmd, capture_output=True, text=True, cwd=root)
    if r.stderr.strip(): print(r.stderr.strip(), file=sys.stderr)
    if r.returncode: sys.exit(r.returncode)
    t = open(f'{SITE}/{out_name}').read()
    # the contact address: plain in the PDFs, put together in the browser here so that harvesters do not read it in the source
    t = t.replace('WBMAILTOKEN', f'<a class="wbmail" href="#" data-m="{CONTACT[::-1]}">e-mail</a>'
                  '<script>document.querySelectorAll("a.wbmail").forEach(function (a) { var m = a.dataset.m.split("").reverse().join(""); a.href = "mai" + "lto:" + m; a.textContent = m; });</script>')
    t = re.sub(r'<h1 class="title">(.*?)<br />\s*(.*?)</h1>', r'<h1 class="title">\1</h1>\n<p class="subtitle">\2</p>', t, count=1, flags=re.S)
    t = re.sub(r'(src=")(?:\./)?figures/([^"]+?)\.pdf"', lambda m: f'{m.group(1)}paper/figures/{m.group(2)}.svg"', t)
    if page == 'book':
        t = apply_chapter_keys(t)
    t = apply_anchor_aliases(t, page)
    if page == 'method':
        t = link_method_checks(t)
    open(f'{SITE}/{out_name}', 'w').write(t)


METHOD_CHECK_LINKS = (
    ('<code>test_config</code>', f'{REPO_URL}/blob/main/src/python/physics/tests/test_config.py'),
    ('<code>test_numbers</code>', f'{REPO_URL}/blob/main/src/python/physics/tests/test_numbers.py'),
    ('<code>test_sides</code>', f'{REPO_URL}/blob/main/src/python/physics/tests/test_sides.py'),
    ('<code>lake build</code>', f'{REPO_URL}/blob/main/lakefile.toml'),
    ('the axiom check', f'{REPO_URL}/blob/main/tools/check_axioms.py'),
    ('<code>physics/config.py</code>', f'{REPO_URL}/blob/main/src/python/physics/config.py'),
    ('<code>physics.codata</code>', f'{REPO_URL}/blob/main/src/python/physics/codata.py'),
    ('<code>particles.measured</code>', f'{REPO_URL}/blob/main/src/python/physics/particles/measured.py'),
    ('<code>atoms.measured</code>', f'{REPO_URL}/blob/main/src/python/physics/atoms/measured.py'),
    ('<code>nuclei.measured</code>', f'{REPO_URL}/blob/main/src/python/physics/nuclei/measured.py'),
    ('<code>spacetime.measured</code>', f'{REPO_URL}/blob/main/src/python/physics/spacetime/measured.py'),
    ('<code>particles/pdg_views.py</code>', f'{REPO_URL}/blob/main/src/python/physics/particles/pdg_views.py'),
    ('the atoms against NIST', f'{REPO_URL}/blob/main/src/python/physics/atoms/valence.py'),
    ('the nuclear chart against the IAEA', f'{REPO_URL}/blob/main/src/python/physics/nuclei/chart.py'),
    ('<code>sims/runNNNN/lab_notes.md</code>', f'{REPO_URL}/tree/main/sims'),
    ('<code>/claims/&lt;ID&gt;.html</code>', 'claims/index.html'),
)

METHOD_CODE_LINKS = (
    ('<code>src/python/physics</code>', f'{REPO_URL}/tree/main/src/python/physics'),
    ('<code>physics/sides.py</code>', f'{REPO_URL}/blob/main/src/python/physics/sides.py'),
    ('<code>e8</code>', f'{REPO_URL}/tree/main/src/python/physics/e8'),
    ('<code>alphabet</code>', f'{REPO_URL}/blob/main/src/python/physics/alphabet.py'),
    ('<code>units</code>', f'{REPO_URL}/blob/main/src/python/physics/units.py'),
    ('<code>machine</code>', f'{REPO_URL}/tree/main/src/python/physics/machine'),
    ('<code>particles</code>', f'{REPO_URL}/tree/main/src/python/physics/particles'),
    ('<code>modem</code>', f'{REPO_URL}/tree/main/src/python/physics/modem'),
    ('<code>stack</code>', f'{REPO_URL}/tree/main/src/python/physics/stack'),
    ('<code>spacetime</code>', f'{REPO_URL}/tree/main/src/python/physics/spacetime'),
    ('<code>observer</code>', f'{REPO_URL}/blob/main/src/python/physics/observer.py'),
    ('<code>universe</code>', f'{REPO_URL}/blob/main/src/python/physics/universe.py'),
    ('<code>atoms</code>', f'{REPO_URL}/tree/main/src/python/physics/atoms'),
    ('<code>nuclei</code>', f'{REPO_URL}/tree/main/src/python/physics/nuclei'),
    ('<code>molecules</code>', f'{REPO_URL}/tree/main/src/python/physics/molecules'),
    ('<code>light</code>', f'{REPO_URL}/tree/main/src/python/physics/light'),
    ('<code>quantum</code>', f'{REPO_URL}/tree/main/src/python/physics/quantum'),
    ('<code>thermo</code>', f'{REPO_URL}/tree/main/src/python/physics/thermo'),
    ('<code>config</code>', f'{REPO_URL}/blob/main/src/python/physics/config.py'),
    ('<code>bus</code>', f'{REPO_URL}/blob/main/src/python/physics/bus.py'),
    ('<code>codata.py</code>', f'{REPO_URL}/blob/main/src/python/physics/codata.py'),
    ('<code>registry/data/</code>', f'{REPO_URL}/tree/main/registry/data'),
    ('<code>physics/tests/</code>', f'{REPO_URL}/tree/main/src/python/physics/tests'),
    ('<code>tests/laws/</code>', f'{REPO_URL}/tree/main/src/python/physics/tests/laws'),
    ('<code>tests/NOT_TESTED.md</code>', f'{REPO_URL}/blob/main/src/python/physics/tests/NOT_TESTED.md'),
    ('<code>src/lean/</code>', f'{REPO_URL}/tree/main/src/lean'),
    ('<code>Physics</code>', f'{REPO_URL}/tree/main/src/lean/Physics'),
    ('<code>Reached</code>', f'{REPO_URL}/tree/main/src/lean/Reached'),
    ('<code>Laws</code>', f'{REPO_URL}/tree/main/src/lean/Laws'),
    ('<code>Mixed</code>', f'{REPO_URL}/tree/main/src/lean/Mixed'),
    ('<code>Contrib</code>', f'{REPO_URL}/tree/main/src/lean/Contrib'),
    ('<code>registry/</code>', f'{REPO_URL}/tree/main/registry'),
    ('<code>results/*.jsonl</code>', f'{REPO_URL}/tree/main/registry/results'),
    ('<code>established.json</code>', f'{REPO_URL}/blob/main/registry/established.json'),
    ('<code>headlines.json</code>', f'{REPO_URL}/blob/main/registry/headlines.json'),
    ('<code>sheets/</code>', f'{REPO_URL}/tree/main/sheets'),
    ('<code>tools/</code>', f'{REPO_URL}/tree/main/tools'),
    ('<code>physics/machine_sheet.py</code>', f'{REPO_URL}/blob/main/src/python/physics/machine_sheet.py'),
    ('<code>physics/universe.py</code>', f'{REPO_URL}/blob/main/src/python/physics/universe.py'),
    ('<code>physics/tests/laws/test_established.py</code>', f'{REPO_URL}/blob/main/src/python/physics/tests/laws/test_established.py'),
)


def _replace_outside_links(html_text: str, repls: tuple[tuple[str, str], ...]) -> str:
    parts = re.split(r'(<a\b[^>]*>.*?</a>|<pre\b[^>]*>.*?</pre>)', html_text, flags=re.S)
    for i in range(0, len(parts), 2):
        seg = parts[i]
        for target, url in repls:
            if target in seg:
                seg = seg.replace(target, f'<a href="{html.escape(url)}">{target}</a>')
        parts[i] = seg
    return ''.join(parts)


def link_method_checks(html_text: str) -> str:
    """Wrap the code section in <section id='code'> and link checks and code paths to their GitHub sources."""
    code_hdr = '<h3 class="sub" id="the-code-a-generator-with-the-world-as-its-test-suite">'
    next_hdr = '<h3 class="sub" id="four-lengths-of-text">'
    c_start = html_text.find(code_hdr)
    if c_start >= 0:
        c_end = html_text.find(next_hdr, c_start)
        if c_end < 0:
            c_end = html_text.find('<p class="livecap">', c_start)
        if c_end > c_start:
            code_sec = html_text[c_start:c_end]
            code_sec = _replace_outside_links(code_sec, METHOD_CODE_LINKS)
            html_text = html_text[:c_start] + '<section id="code" class="code-section">\n' + code_sec + '</section>\n' + html_text[c_end:]
            html_text = html_text.replace('href="#the-code-a-generator-with-the-world-as-its-test-suite"', 'href="#code"')
    a = html_text.find('<article class="wb">')
    end = html_text.find('</article>', a) if a >= 0 else -1
    if a < 0 or end < 0:
        return html_text
    head, body, tail = html_text[:a], html_text[a:end], html_text[end:]
    body = _replace_outside_links(body, METHOD_CHECK_LINKS)
    return head + body + tail


ANCHOR_ALIASES = {
    'book': [
        ('the-number-120', 'the-number-beth-120'),
        ('four-days-and-the-number-120-again', 'four-days-and-the-number-beth-again'),
        ('how-many-links-and-a-body-as-120-bits', 'how-many-links-and-a-year-of-beth-bits-the-length-of-a-body'),
        ('why-no-sizes', 'why-counts-give-no-sizes'),
    ],
    'article': [
        ('bits-in-a-wave-out-modulation', 'sec:modulation'),
        ('a-body-as-120-dots.', 'a-body-as-beth-dots.'),
    ],
    'article-illustrated': [
        ('bits-in-a-wave-out-modulation', 'sec:modulation'),
        ('a-body-as-120-dots.', 'a-body-as-beth-dots.'),
    ],
    'letter': [
        ('ref-maxwell1854', 'refs'),
    ],
}


def apply_anchor_aliases(t, page):
    """Preserve retired live anchors as hidden span aliases right at their current targets."""
    for old_id, target_id in ANCHOR_ALIASES.get(page, ()):
        if f'id="{old_id}"' in t:
            continue
        pat = re.compile(rf'(<[a-zA-Z0-9]+\b[^>]*?\bid="{re.escape(target_id)}"[^>]*>)')
        t, _ = pat.subn(lambda m: f'<span id="{old_id}" aria-hidden="true"></span>{m.group(1)}', t, count=1)
    return t


def apply_chapter_keys(t):
    """Give book chapters stable keys from registry/chapters.json while keeping old title anchors as aliases."""
    cp = os.path.join(root, 'registry', 'chapters.json')
    if not os.path.exists(cp):
        return t
    chapters = json.load(open(cp, encoding='utf-8'))
    for old_id, new_id in chapters.items():
        if not old_id or not new_id or old_id == new_id:
            continue
        t = t.replace(f'href="#{old_id}"', f'href="#{new_id}"')
        pat = re.compile(rf'(<h2\b[^>]*?\bid="){re.escape(old_id)}("[^>]*>)')
        t, n = pat.subn(rf'<span id="{old_id}" aria-hidden="true"></span>\1{new_id}\2', t, count=1)
        if n == 0:
            pat_any = re.compile(rf'(\bid="){re.escape(old_id)}(")')
            t = pat_any.sub(rf'\1{new_id}\2', t, count=1)
    return t

def ensure_svgs():
    for t in ('note.tex', 'letter.tex', 'article.tex', 'questions.tex'):
        if not os.path.exists(f'{root}/paper/{t}'): continue
        for f in re.findall(r'\\includegraphics(?:\[[^\]]*\])?\{([^}]+)\}', open(f'{root}/paper/{t}').read()):
            svg = f'{root}/paper/' + re.sub(r'\.pdf$', '.svg', f)
            if not os.path.exists(svg): subprocess.run(['pdftocairo', '-svg', f'{root}/paper/{f}', svg], check=True)

# The holodeck (its scenes, the engine's page, the beat map holodeck/article_beats.json) is kept apart until it is ready
# (11 Dec: private until v0.2). Without a holodeck/ folder the illustrated article is not built and the nav does not name it.
HOLO = os.path.isdir(root + '/holodeck/scenes') and os.path.exists(root + '/holodeck/article_beats.json')
BEATS = root + '/holodeck/article_beats.json'
# ---- the illustrated article (10 Dec): the web article with a sticky stage of holodeck scenes beside the text --------
# Made from site/article.html (the same pandoc pass, so headings and numbering are the web article's) and
# holodeck/article_beats.json (each beat of notes/illustrated-article/STORYBOARD.md: status, scene, where it starts).
# A beat that fits a scene (EXISTS, ADAPT) loads holodeck/scenes/<scene>/scene.html?embed=1&beat=<id> on the stage;
# NEW and NONE beats leave the stage empty. Fails on a start not found, on a paragraph head the map does not list,
# and on an illustrated beat that its scene does not declare (Deck.beats in the scene).
ICSS = """
.wbpage.ipage { grid-template-columns: minmax(0, 46rem); max-width: 112rem; }
@media (min-width: 1100px) {
  .wbpage.ipage { grid-template-columns: minmax(0, 40rem) minmax(0, 1fr); justify-content: stretch; gap: 0 2.4rem; }
  .ipage > details.wbtoc, .ipage > article.wb { grid-column: 1; }
  .ipage > details.wbtoc { position: static; max-height: none; margin: 1.2rem 0 0; }
  .ipage > .istage { grid-column: 2; grid-row: 1 / span 2; position: sticky; top: 0; height: 100vh; padding: 1rem 0; }
}
.istage { display: flex; flex-direction: column; gap: .4rem; min-width: 0; }
.istage #ibox { flex: 1; position: relative; min-height: 0; overflow: hidden; display: flex; }
.istage iframe { position: absolute; top: 0; left: 0; width: 100%; height: 100%; transform-origin: 0 0; border: 1px solid var(--line); border-radius: 10px; background: var(--panel); transition: opacity .25s; }
.istage .icap { font: 12px/1.4 -apple-system, 'Helvetica Neue', Arial, sans-serif; color: var(--muted); display: flex; flex-wrap: wrap; gap: .2rem .8rem; transition: opacity .25s; }
.istage .icap b { color: var(--fg); font-weight: 600; }
.istage .icard { flex: 1; display: flex; flex-direction: column; justify-content: center; gap: .6rem; padding: 2rem; border: 1px solid var(--line); border-radius: 10px; font-size: 15px; }
.istage.off iframe, .istage.off .icap, .istage.off .icard { opacity: 0; visibility: hidden; }
.wb .ibm { display: inline; }
.wb .ilit { box-shadow: -.9rem 0 0 -.75rem var(--acc); }
.ihint { font: 13px/1.45 -apple-system, 'Helvetica Neue', Arial, sans-serif; color: var(--muted); border: 1px solid var(--line); border-radius: 8px; padding: .6rem .8rem; margin: 1rem 0; }
@media (max-width: 1099px) {
  .ipage > .istage { position: fixed; z-index: 5; top: 0; left: 0; right: 0; height: 42vh; padding: .4rem .6rem .5rem; background: var(--bg); border-bottom: 1px solid var(--line); box-shadow: 0 6px 18px rgba(0,0,0,.18); transition: transform .3s; }
  .ipage > .istage.off { transform: translateY(-110%); box-shadow: none; }
}
"""

IJS = """<script>(function () {
  var B = __BEATS__, T = __TITLES__;
  var marks = Array.prototype.slice.call(document.querySelectorAll('article.wb [data-beat]'));
  var stage = document.getElementById('istage'), cap = document.getElementById('icap'), box = document.getElementById('ibox');
  var wide = matchMedia('(min-width: 1100px)'), fr = null, frScene = null, cur, timer = null, lit = [];
  function theme() { return document.documentElement.getAttribute('data-theme') || (matchMedia('(prefers-color-scheme: dark)').matches ? 'dark' : 'light'); }
  function which() { var y = innerHeight * (wide.matches ? 0.38 : 0.62), id = null;
    for (var i = 0; i < marks.length; i++) { if (marks[i].getBoundingClientRect().top < y) id = marks[i].getAttribute('data-beat'); else break; } return id; }
  function url(s, id) { return 'holodeck/scenes/' + s + '/scene.html?embed=1&beat=' + encodeURIComponent(id) + '&theme=' + theme(); }
  function light(id) { lit.forEach(function (m) { m.classList.remove('ilit'); }); lit = [];
    if (!id || !B[id] || !B[id].s) return;
    marks.forEach(function (m) { if (m.getAttribute('data-beat') === id) { var p = m.closest('p, li, tr, h2, h3, div') || m; p.classList.add('ilit'); lit.push(p); } }); }
  function show(id, force) {
    if (id === cur && !force) return; cur = id; light(id);
    var b = id && B[id];
    if (!b || !b.s) { stage.classList.add('off'); return; }
    stage.classList.remove('off');
    var full = 'holodeck/scenes/' + b.s + '/scene.html';
    if (b.s === 'engine') {
      if (fr) { fr.remove(); fr = null; frScene = null; }
      box.innerHTML = '<div class="icard"><b>The engine</b><span>The machine played through, tick by tick, frame by frame: every pixel an E8, its day of thirty ticks, the stack at nine and the four links at twelve. It runs live on the front page of the holodeck.</span><a href="holodeck/index.html">open the engine</a></div>';
      cap.innerHTML = ''; return;
    }
    cap.innerHTML = '<span><b>' + b.n + '</b> · ' + (T[b.s] || b.s) + '</span><a href="' + full + '">open the full scene</a>';
    if (!fr) { box.innerHTML = ''; fr = document.createElement('iframe'); fr.title = 'figure for this passage'; fr.addEventListener('load', refit); box.appendChild(fr); }
    if (frScene === b.s && !force && fr.contentWindow) { fr.contentWindow.postMessage({ type: 'deck-beat', beat: id }, '*'); refit(); }
    else { frScene = b.s; fr.src = url(b.s, id); }
  }
  // a scene taller than the stage is scaled down to fit it (never below 0.45), so nothing is cut off on a phone
  var sc = 1, fits = [];
  function setScale(k) { sc = k; fr.style.width = (100 / k) + '%'; fr.style.height = (100 / k) + '%'; fr.style.transform = k < 1 ? 'scale(' + k + ')' : ''; }
  function measure() { if (!fr) return;
    try { var d = fr.contentDocument; if (!d || !d.body) return;
      var H = box.clientHeight / sc, h = Math.max(d.body.scrollHeight, d.documentElement.scrollHeight);
      if (h > H + 4) setScale(Math.max(0.45, sc * H / h)); } catch (e) {} }
  function refit() { fits.forEach(clearTimeout); if (!fr) return; setScale(1); fits = [300, 900, 1800].map(function (ms) { return setTimeout(measure, ms); }); }
  function tick() { clearTimeout(timer); timer = setTimeout(function () { show(which()); }, 140); }
  addEventListener('scroll', tick, { passive: true }); addEventListener('resize', function () { tick(); refit(); });
  new MutationObserver(function () { if (frScene) show(cur, true); }).observe(document.documentElement, { attributes: true, attributeFilter: ['data-theme'] });
  show(which());
}());</script>"""


def illustrate(src='article.html', out='article-illustrated.html', strict=True):
    """site/article.html -> site/article-illustrated.html (see the note above ICSS)."""
    spec = json.load(open(BEATS))
    beats, starts = spec['beats'], spec['starts']
    t = open(f'{SITE}/{src}').read()
    errs = []
    a = t.index('<article class="wb">') + len('<article class="wb">')
    end = t.find('id="' + spec['end'].lstrip('#') + '"', a)
    if end < 0: sys.exit('illustrate: the end ' + spec['end'] + ' is not in the article')
    end = t.rfind('<', a, end)
    body = t[a:end]
    # the heads (sections, subsections, run-in paragraph heads) the map was written against
    heads = re.findall(r'<h[23][^>]* id="([^"]+)"|<span id="([^"]+)" class="runin"', body)
    heads = [x or y for x, y in heads]
    if heads != spec.get('heads'):
        old = spec.get('heads') or []
        errs.append('paragraph heads differ from holodeck/article_beats.json: new ' + ', '.join(h for h in heads if h not in old)[:600]
                    + '; gone ' + ', '.join(h for h in old if h not in heads)[:600] + ' (place the new ones in starts, then run python3 scripts/webbook.py --beat-heads)')
    # text positions outside tags, for starts given as a phrase
    text, where = [], []
    i = 0
    while i < len(body):
        if body[i] == '<':
            i = body.index('>', i) + 1; continue
        text.append(body[i]); where.append(i); i += 1
    text = ''.join(text)
    ins, pos = [], 0
    for bid, at in starts:
        if bid not in beats: errs.append(f'start for unknown beat {bid}'); continue
        if at.startswith('#'):
            k = body.find(f'id="{at[1:]}"', pos)
            if k < 0: errs.append(f'beat {bid}: {at} not found after the previous start'); continue
            k2 = k + len(f'id="{at[1:]}"')
            ins.append((k2, f' data-beat="{bid}"')); pos = k2
        else:
            ti = text.find(at, where.index(pos) if pos in where else next((j for j, w in enumerate(where) if w >= pos), len(text)))
            if ti < 0: errs.append(f'beat {bid}: phrase "{at}" not found after the previous start'); continue
            k = where[ti]
            ins.append((k, f'<span class="ibm" data-beat="{bid}"></span>')); pos = k + 1
    # every illustrated beat is declared by its scene
    titles = {}
    for bid, b in beats.items():
        s = b.get('scene')
        if not s or s == 'engine': continue
        f = f'{root}/holodeck/scenes/{s}/scene.html'
        if not os.path.exists(f): errs.append(f'beat {bid}: no scene {s}'); continue
        sh = open(f).read()
        if f'"{bid}":' not in sh and strict: errs.append(f'beat {bid}: scene {s} does not declare it (Deck.beats)')
        m = re.search(r'<title>(.*?)</title>', sh)
        titles[s] = html.unescape(m.group(1)) if m else s
    if errs:
        print('illustrate: ' + '\n  '.join(errs), file=sys.stderr); sys.exit(1)
    for k, s in sorted(ins, reverse=True):
        body = body[:k] + s + body[k:]
    t = t[:a] + body + t[end:]
    # the page: the stage beside the text, the contents folded above it
    t = t.replace('<div class="wbpage hastoc">', '<div class="wbpage ipage">', 1)
    t = t.replace('function fit() { t.open = wide.matches; }', 'function fit() { t.open = false; }', 1)
    hint = ('<p class="ihint">The article, with the holodeck beside it: where a passage has a figure, it plays on the stage '
            + 'as you read. Passages with no figure leave the stage empty. The same text as <a href="article.html">the article</a>.</p>')
    t = t.replace('<article class="wb">', '<article class="wb">' + hint, 1)
    t = t.replace('</article></div>', '</article>\n<aside class="istage off" id="istage" aria-label="figure for the passage being read"><div class="icap" id="icap"></div><div id="ibox"></div></aside></div>', 1)
    t = t.replace('Generated by scripts/webbook.py from paper/article.tex;', 'Generated by scripts/webbook.py from paper/article.tex and holodeck/article_beats.json;', 1)
    t = t.replace('</style>', ICSS + '</style>', 1)
    js = {bid: {'n': bid, 's': b.get('scene') if b['status'] in ('EXISTS', 'ADAPT') else None} for bid, b in beats.items()}
    t = t.replace('</body>', IJS.replace('__BEATS__', json.dumps(js, separators=(',', ':'))).replace('__TITLES__', json.dumps(titles)) + '\n</body>', 1)
    open(f'{SITE}/{out}', 'w').write(t)
    n_ill = sum(1 for b in beats.values() if b['status'] in ('EXISTS', 'ADAPT'))
    return n_ill, len(beats)

def beat_heads():
    """Record the article's paragraph heads in holodeck/article_beats.json (after placing new ones in starts)."""
    p = BEATS; spec = json.load(open(p))
    t = open(f'{SITE}/article.html').read()
    a = t.index('<article class="wb">'); end = t.find('id="' + spec['end'].lstrip('#') + '"', a)
    spec['heads'] = [x or y for x, y in re.findall(r'<h[23][^>]* id="([^"]+)"|<span id="([^"]+)" class="runin"', t[a:end])]
    s = json.dumps(spec, indent=1, ensure_ascii=False)
    open(p, 'w').write(s + '\n')
    print(f'recorded {len(spec["heads"])} heads in holodeck/article_beats.json')

if __name__ == '__main__':
    if '--beat-heads' in sys.argv: beat_heads(); sys.exit(0)
    ensure_svgs()
    build('note.tex', 'note.html', 'note', 'Gravity, the quantum and the atom from one ratio of counts: the note')
    build('letter.tex', 'letter.html', 'letter', 'The Exceptional Universe: the letter')
    build('article.tex', 'article.html', 'article', 'The Exceptional Universe: the article')
    if HOLO:
        build('article.tex', 'article-illustrated.html', 'article-illustrated', 'The Exceptional Universe: the article, illustrated')
        n_ill, n_all = illustrate('article-illustrated.html', 'article-illustrated.html')
    if os.path.exists(root + '/paper/book.tex'): build('book.tex', 'book.html', 'book', 'The Exceptional Universe: the book')
    if os.path.exists(root + '/paper/questions.tex'): build('questions.tex', 'questions.html', 'questions', 'The Exceptional Universe: questions and answers')
    if os.path.exists(root + '/METHOD.md'): build('METHOD.md', 'method.html', 'method', f'Method — {site_common.SITE_TITLE}')
    if os.path.exists(root + '/HOW-IT-WAS-MADE.md'): build('HOW-IT-WAS-MADE.md', 'how-it-was-made.html', 'made', 'The Exceptional Universe: how this was made')
    print('wrote site/: note.html, letter.html, article.html' + (f', article-illustrated.html ({n_ill} of {n_all} beats on the stage)' if HOLO else '') + (', book.html' if os.path.exists(root + '/paper/book.tex') else '')
          + (', questions.html' if os.path.exists(root + '/paper/questions.tex') else '')
          + (', method.html' if os.path.exists(root + '/METHOD.md') else ''))
