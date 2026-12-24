#!/usr/bin/env python3
"""The web book: paper/note.tex -> note.html, paper/letter.tex -> letter.html, paper/article.tex -> article.html and paper/book.tex (with its \\input files under paper/book/) -> book.html,
and paper/questions.tex -> questions.html, paper/answers.tex -> answers.html when they exist. Citations: pandoc --citeproc on paper/refs.bib,
numbered in order of first citation, the references at the end of each page
(read only on the .tex; the pages are generated, never edit by hand). Uses pandoc with
scripts/webbook.lua, the CSS below, and scripts/webbook_live.json (figure
name -> holodeck scene). Run from anywhere: python3 scripts/webbook.py"""
import json, os, re, subprocess, sys, tempfile, html

root = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
sys.dont_write_bytecode = True
sys.path.insert(0, os.path.join(root, 'tools'))
import build_sheets
import site_common   # the site's one menu, its stylesheet and the theme button (tools/site_common.py)
from site_words import sw, sw_html
SITE = root + '/site'   # the pages are written here, as GitHub Pages serves them (not tracked; tools/build_site.sh)
# All webbook styles live in SITE_CSS (tools/site_common.py) so every page uses the house style.

# Citations: pandoc --citeproc on paper/refs.bib, numbered in order of first citation (as BibTeX's unsrt does in the PDFs).
# The style and the pass's arguments are tools/citations.py's (no CSL file ships with pandoc offline; it is written next to the temporary input).
from citations import citeproc_args   # the one citation pass (tools/citations.py), shared with the method page

REPO_URL = 'https://github.com/modemuser/physics'   # home: the repository, where the README is the front door

# pandoc reads the papers' LaTeX with this format. A heading's id is made by scripts/webbook.lua, not by pandoc's own
# numbering through the whole page: a heading with a \label keeps it; an unlabelled one gets its words' slug scoped by
# its enclosing section (<section>--<slug>, -2, -3 within that section only), so an edit in an earlier section never
# moves a later id. Checked by tools/test_webbook_ids.py.
READ_LATEX = 'latex+raw_tex-auto_identifiers'


def heading_ids(tex: str, kind: str = 'book', aliases: bool = False) -> list[str]:
    """The ids the web pages give the headings of a piece of LaTeX, in order (headings and run-in heads; with
    aliases=True the plain-slug aliases instead); the same reader and filter as build(). For tools/test_webbook_ids.py."""
    r = subprocess.run(['pandoc', '-f', READ_LATEX, '-t', 'html5', '--lua-filter', root + '/scripts/webbook.lua',
                        '-M', 'wbkind=' + kind, '--wrap=none'], input=tex, capture_output=True, text=True, check=True)
    tags = re.findall(r'<(?:h[2-6]|span)\b[^>]*>', r.stdout)
    return [m.group(1) for t in tags if ('aria-hidden' in t) == aliases and (m := re.search(r'\bid="([^"]+)"', t))]


def answer_badge(key: str) -> str:
    """An answer's state as the Answers page draws it (answers.state_<key> in paper/site-words.tex; .astate in the CSS)."""
    return f'<span class="astate astate-{key}">{sw_html("answers.state_" + key)}</span>'


def page_outline(name: str) -> list[dict]:
    """A companion page in brief, read once from paper/<name>.tex (answers: the open problems; questions: the referee's
    objections): its groups (the \\section* titles) in order, each {'title', 'id', 'questions': [{'state' (key, or None
    where the page gives none), 'html' (the question's words), 'id'}]}. The headings alone go through the page's own
    preparation, reader and filter (pre(), READ_LATEX, webbook.lua), so every id is the id the page gives (an id
    depends only on its heading and its section) and the words read as they do there. The pandoc pass is kept in
    .cache/webbook/ by what it reads (the headings, the filter, the pandoc binary), so a build that finds it there runs
    no command (tools/site_memo.py can then skip the home page's generator)."""
    import hashlib
    import shutil
    tex = open(f'{root}/paper/{name}.tex', encoding='utf-8').read()
    heads = []
    for line in tex.splitlines():
        if re.match(r'\\section\*\{', line):
            heads.append(line.strip())
        elif line.startswith('\\paragraph{'):
            heads.append(line[:balanced(line, len('\\paragraph'))])
    skeleton = pre('\n\n'.join(heads))
    cmd = ['pandoc', '-f', READ_LATEX, '-t', 'html5', '--math-method=mathml', '--lua-filter',
           root + '/scripts/webbook.lua', '-M', 'wbkind=questions', '--wrap=none']
    exe = os.stat(os.path.realpath(shutil.which('pandoc') or 'pandoc'))
    h = hashlib.sha256(f'{exe.st_size}:{exe.st_mtime_ns}\0{" ".join(cmd[:4] + cmd[6:])}\0{skeleton}\0'.encode('utf-8'))
    h.update(open(root + '/scripts/webbook.lua', 'rb').read())
    kept = os.path.join(CACHE_DIR, f'outline-{name}-{h.hexdigest()}.html')
    if os.path.exists(kept):
        out = open(kept, encoding='utf-8').read()
    else:
        out = subprocess.run(cmd, input=skeleton, capture_output=True, text=True, check=True).stdout
        os.makedirs(CACHE_DIR, exist_ok=True)
        with open(kept + f'.{os.getpid()}.tmp', 'w', encoding='utf-8') as f:
            f.write(out)
        os.replace(kept + f'.{os.getpid()}.tmp', kept)
    groups: list[dict] = []
    for m in re.finditer(r'<h2\b[^>]*\bid="([^"]+)"[^>]*>(?:<span class="num">[^<]*</span>\s*)?(.*?)</h2>'
                         r'|<span id="([^"]+)" class="runin"><strong>(.*?)</strong></span>\s*(?:WBASTATE(\w+)WB)?', out, re.S):
        if m.group(1):
            groups.append({'title': m.group(2).strip(), 'id': m.group(1), 'questions': []})
        else:
            groups[-1]['questions'].append({'state': m.group(5), 'html': m.group(4), 'id': m.group(3)})
    return groups

PDF_ICON_SVG = (
    "<svg class='pdf-ico' viewBox='0 0 16 16' width='14' height='14' aria-hidden='true' "
    "fill='none' stroke='currentColor' stroke-width='1.35' stroke-linecap='round' stroke-linejoin='round'>"
    "<path d='M3.5 1.75h5.75L12.5 5v9.25h-9z'/>"
    "<path d='M9.25 1.75V5H12.5'/>"
    "<path d='M5.5 8.5h5M5.5 11h3.5'/>"
    "</svg>"
)


def nav(page, out_name):
    """The site's one menu (tools/site_common.site_nav) and the section line from SITE_SECTIONS, plus any page-specific PDF action."""
    sec = site_common.nav_section_for(out_name)
    pdf_action = ''
    if page in ('note', 'letter', 'article', 'book', 'questions', 'answers'):
        href = f'paper/{page}.pdf'
        pdf_action = f"<p class='paper-pdf'><a class='iconlink' href='{html.escape(href)}' aria-label='{sw_html('nav.pdf_action')}' title='{sw_html('nav.pdf_action')}'>{PDF_ICON_SVG}<span>{sw_html('nav.pdf_short')}</span></a></p>"
    cur_key = 'article' if page == 'article-illustrated' else page
    return site_common.site_nav(active=sec, prefix=''), site_common.section_line(sec, current_key=cur_key, prefix=''), pdf_action

def balanced(s, i):
    """s[i] == '{'; return index after the matching '}'."""
    d = 0
    while i < len(s):
        c = s[i]
        if c == '\\': i += 2; continue
        d += (c == '{') - (c == '}'); i += 1
        if d == 0: return i
    raise ValueError('unbalanced')

def _read_input_tex(name: str) -> str:
    txt = open(f'{root}/paper/{name}.tex', encoding='utf-8').read()
    if name == 'abstract':
        txt = '\n'.join(ln for ln in txt.splitlines() if not ln.lstrip().startswith('%')) + '\n'
    return txt


# a section of the article taken as a chapter of the book (book.tex): in LaTeX its headings go one level up inside a group
ONE_LEVEL_UP = re.compile(r'^\\begingroup\\let\\subsection\\section\\let\\section\\chapter[ \t]*\n\\input\{([^}]+)\}\n\\endgroup[ \t]*$', re.M)


def one_level_up(tex: str) -> str:
    """The text with \\section made \\chapter and \\subsection made \\section: pandoc keeps a \\let past its group."""
    return tex.replace('\\section{', '\\chapter{').replace('\\subsection{', '\\section{')


def inline_inputs(tex):
    """The book inputs one file per section (paper/book/...), plus title and abstract: pandoc gets them inlined."""
    tex = ONE_LEVEL_UP.sub(lambda m: one_level_up(inline_inputs(_read_input_tex(m.group(1)))), tex)
    return re.sub(r'^[ \t]*\\input\{([^}]+)\}', lambda m: inline_inputs(_read_input_tex(m.group(1))), tex, flags=re.M)

LEVELS = [('note', 'Note', 'note.html'), ('letter', 'Letter', 'letter.html'), ('article', 'Article', 'article.html'), ('book', 'Book', 'book.html')]

def levels_line(m):
    """Nothing on the web: the section bar carries the four levels, so the PDF's line under the title (its links and
    its sentence, paper/levels.tex) is not repeated in the middle of the page (the owner, 16 Dec)."""
    return ''

CONTACT = 'physics@misera.org'   # the public contact address (plain in the PDFs; put together in the browser on the pages)

def pre(tex):
    tex = tex.replace(r'>{\raggedright\arraybackslash}', '')   # pandoc eats the first character of every cell after such a column prefix (11 Dec); the PDF keeps it
    tex = tex.replace('\\href{mailto:' + CONTACT + '}{' + CONTACT + '}', ' WBMAILTOKEN')
    tex = tex.replace(' \\quad \\url{' + site_common.SITE_BASE_URL + '}', '')   # a page has its address in the address bar; the PDFs keep it
    tex = re.sub(r'^\\input\{levels\}\s*$', '', tex, flags=re.M)
    tex = re.sub(r'\\levels\{(\w+)\}', levels_line, tex)
    tex = re.sub(r'^[ \t]*\\input\{sheets/pages-full\}[ \t]*$', '\n\nWBPAGESSHEETSFULL\n\n', tex, flags=re.M)
    tex = re.sub(r'^[ \t]*\\input\{sheets/pages-condensed\}[ \t]*$', '\n\nWBPAGESSHEETSCONDENSED\n\n', tex, flags=re.M)
    tex = re.sub(r'^.*% web: drop[ \t]*$', '', tex, flags=re.M)   # a PDF-only line (answers.tex: the state label's LaTeX)
    # the questions page's links (its PDF macros are PDF-only lines): a page of this site, an observation's entry, a
    # test of the package (tools/site_common.py draws a link to a test file as the mark [T])
    tex = re.sub(r'\\obs\{([^{}]*)\}', r'\\href{status/observations.html\\#\1}{\1}', tex)
    tex = re.sub(r'\\site\{([^{}]*)\}', r'\\href{\1}', tex)
    tex = re.sub(r'\\tst\{([^{}]*)\}\{([^{}]*)\}',
                 lambda m: '\\href{' + site_common.REPO_URL + '/blob/main/src/python/physics/tests/' + m.group(1)
                 + '.py}{\\texttt{' + m.group(2).replace('_', '\\_') + '}}', tex)
    # an answer's state, in front of its question: taken out of the heading (its anchor stays the question's), a badge in build()
    tex = re.sub(r'\\paragraph\{\\answerstate\{(\w+)\}((?:[^{}]|\{[^{}]*\})*)\}', r'\\paragraph{\2} WBASTATE\1WB ', tex)
    tex = re.sub(r'\\answerlabel\{(\w+)\}\s*', r'WBASTATE\1WB ', tex)
    tex = inline_inputs(tex)
    title_macros: dict[str, str] = {}
    for macro in ('worktitle', 'worksubtitle'):
        m_macro = re.search(rf'^\\newcommand\{{\\{macro}\}}\{{(.*)\}}[ \t]*$', tex, flags=re.M)
        if m_macro:
            title_macros[macro] = m_macro.group(1).strip()
        else:
            t_raw = open(f'{root}/paper/title.tex', encoding='utf-8').read()
            m_fb = re.search(rf'^\\newcommand\{{\\{macro}\}}\{{(.*)\}}[ \t]*$', t_raw, flags=re.M)
            if m_fb:
                title_macros[macro] = m_fb.group(1).strip()
    tex = re.sub(r'^\\newcommand\{\\(?:worktitle|worksubtitle)\}.*$', '', tex, flags=re.M)
    # the PDF sets the subtitle in a narrow centred box so it breaks evenly; a page breaks its own lines
    tex = re.sub(r'\\parbox\{[^{}]*\}\{\\centering\\worksubtitle\}', lambda m: '\\worksubtitle', tex)
    for macro, val in title_macros.items():
        tex = re.sub(rf'\\{macro}(?![a-zA-Z])', lambda _m, v=val: v, tex)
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

def _prep_markdown(raw_md: str) -> tuple[str, str]:
    """Extract leading '# Title' and promote '##' -> '#', '###' -> '##' outside fenced code blocks."""
    lines = raw_md.splitlines(keepends=True)
    md_title = ''
    out = []
    in_fence = False
    for idx, ln in enumerate(lines):
        if idx == 0 and ln.startswith('# '):
            md_title = ln[2:].strip()
            continue
        if ln.lstrip().startswith('```'):
            in_fence = not in_fence
            out.append(ln)
            continue
        if not in_fence and ln.startswith('##'):
            ln = ln[1:]
        out.append(ln)
    return md_title, ''.join(out)


# ---- the pandoc pass, kept by its inputs (16 Dec) -----------------------------------------------------------------
# A page's pandoc pass depends only on what it reads: the command, the files written next to the input (the input
# itself, the template, the metadata, the citation style), the filter and what the filter reads, the bibliography and
# pandoc's version. Its output is kept in .cache/webbook/ (not tracked) under a hash of all of them, so a page whose
# inputs did not change is not read by pandoc again; WEBBOOK_NO_CACHE=1 runs pandoc every time.
CACHE_DIR = root + '/.cache/webbook'
_PANDOC_READS = ('scripts/webbook.lua', 'scripts/webbook_live.json', 'registry/chapters.json', 'paper/refs.bib')
_PANDOC_VERSION = None


def _pandoc_version() -> str:
    global _PANDOC_VERSION
    if _PANDOC_VERSION is None:
        _PANDOC_VERSION = subprocess.run(['pandoc', '--version'], capture_output=True, text=True).stdout
    return _PANDOC_VERSION


def _pandoc_key(cmd: list, d: str) -> str:
    import hashlib
    h = hashlib.sha256()
    for part in [_pandoc_version()] + [c.replace(d, '<tmp>') for c in cmd]:
        h.update(part.encode('utf-8')); h.update(b'\0')
    for name in sorted(os.listdir(d)):
        h.update(name.encode('utf-8')); h.update(b'\0')
        with open(os.path.join(d, name), 'rb') as f: h.update(f.read())
        h.update(b'\0')
    for rel in _PANDOC_READS:
        p = os.path.join(root, rel)
        h.update(rel.encode('utf-8')); h.update(b'\0')
        if os.path.exists(p):
            with open(p, 'rb') as f: h.update(f.read())
        h.update(b'\0')
    return h.hexdigest()


def _pandoc_cached(cmd: list, d: str, out_path: str) -> str:
    """Run the pandoc command `cmd` (whose -o is out_path) or take its output from the cache; returns the output."""
    use = os.environ.get('WEBBOOK_NO_CACHE', '') != '1'
    key = _pandoc_key(cmd, d) if use else ''
    kept = os.path.join(CACHE_DIR, key + '.html')
    if use and os.path.exists(kept):
        with open(kept, encoding='utf-8') as f:
            return f.read()
    r = subprocess.run(cmd, capture_output=True, text=True, cwd=root)
    if r.stderr.strip(): print(r.stderr.strip(), file=sys.stderr)
    if r.returncode: sys.exit(r.returncode)
    with open(out_path, encoding='utf-8') as f:
        t = f.read()
    if use:
        os.makedirs(CACHE_DIR, exist_ok=True)
        tmp = kept + f'.{os.getpid()}.tmp'
        with open(tmp, 'w', encoding='utf-8') as f: f.write(t)
        os.replace(tmp, kept)
    return t


def build(tex_name, out_name, page, title):
    md = tex_name.endswith('.md')   # a Markdown page at the repository's root (HOW-IT-WAS-MADE.md), else a paper in paper/
    src = f'{root}/{tex_name}' if md else f'{root}/paper/{tex_name}'
    raw_src = open(src).read()
    if page == 'method':   # the page as pandoc reads it: the citations still keys ([@key]), numbered and listed by the same pass as the papers'
        import procedure
        raw_src = procedure.render_method(site=True)
    md_title = ''
    if md:
        md_title, tex = _prep_markdown(raw_src)
        if page == 'method':   # the rules carry their own numbers (procedure/rules.toml): the page adds none
            tex = re.sub(r'(?m)^(#{1,6} .*?)\s*$', r'\1 {.unnumbered}', tex)
    else:
        tex = pre(raw_src)
    d = tempfile.mkdtemp()
    inp = d + ('/in.md' if md else '/in.tex')
    open(inp, 'w').write(tex)
    live = {k: v for k, v in json.load(open(root + '/scripts/webbook_live.json')).items() if os.path.exists(root + '/' + v)}   # a live figure only where its page is here
    meta = {'wblive': live}; json.dump(meta, open(d + '/meta.json', 'w'))
    menu, sublinks, pdf_action = nav(page, out_name)
    pdf_line = f'\n{pdf_action}' if pdf_action else ''
    h1_id = ' id="method"' if page == 'method' else (' id="how-this-was-made"' if page == 'made' else '')
    src_label = tex_name if md else 'paper/' + tex_name
    footer_marks = '' if md else ' ' + sw_html('wb.footer_marks')
    illus_words = json.dumps({
        "eng_title": sw("wb.illus_eng_title"),
        "eng_desc": sw("wb.illus_eng_desc"),
        "open_eng": sw("wb.illus_open_eng"),
        "open_full": sw("wb.illus_open_full"),
    }, separators=(",", ":"))
    tpl = f'''<!DOCTYPE html>
<html lang="en"><head><meta charset="utf-8"><meta name="viewport" content="width=device-width, initial-scale=1">
<title>{html.escape(title)}</title>
{site_common.site_head_scripts()}
<link rel="stylesheet" href="site.css">
$math$
$for(header-includes)$$header-includes$$endfor$
</head><body>
{menu}
{sublinks}
<div class="wbpage$if(wbtoc)$ hastoc$endif$">
$if(wbtoc)$<details class="wbtoc" id="wbtoc"><summary>Contents</summary>$wbtoc$</details>$endif$
<article class="wb">
$if(title)$<h1 class="title"{h1_id}>$title$</h1>$endif${pdf_line}
$if(author)$<p class="author">$for(author)$$author$$endfor$</p>$endif$
$body$
<p class="livecap">{sw_html('wb.footer_pre', src=src_label)}{footer_marks}</p>
</article></div>
<script>(function () {{ var t = document.getElementById('wbtoc'); if (!t) return;
  var wide = matchMedia('(min-width: 1100px)'); function fit() {{ t.open = wide.matches; }} fit(); wide.addEventListener('change', fit);
  var links = Array.prototype.slice.call(t.querySelectorAll('a')), heads = links.map(function (a) {{ var r = a.getAttribute('href'), h = r.charAt(0) === '#' ? document.getElementById(r.slice(1)) : null;
    return h && h.parentNode.classList.contains('wbsec') ? h.parentNode : h; }});   // a section the browser skips (content-visibility) is measured by its own box, never laid out for it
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
    # metadata for the Lua filter
    open(d + '/meta.yaml', 'w').write('---\nwblive:\n' + ''.join(f'  {k}: "{v}"\n' for k, v in live.items()) + '---\n')
    cmd = ['pandoc', '-f', 'markdown' if md else READ_LATEX, '-t', 'html5', '--math-method=mathml', '--template', d + '/tpl.html', '--metadata-file', d + '/meta.yaml',
           '-M', 'wbkind=' + ('essay' if md else 'book' if page == 'book' else 'questions' if page in ('questions', 'answers') else 'paper'),
           '--lua-filter', root + '/scripts/webbook.lua',
           *citeproc_args(d + '/numeric.csl'), '--wrap=none', '-o', d + '/out.html', inp]
    if md and md_title:
        cmd.extend(['-M', f'title={md_title}'])
    t = _pandoc_cached(cmd, d, d + '/out.html')   # pandoc writes beside its input: a page in site/ is only ever whole
    # the contents end with the references, where the page has them (the book's contents list theirs on their own)
    if page != 'book' and 'id="bibliography"' in t and 'href="#bibliography"' not in t.split('</details>', 1)[0]:
        t = re.sub(r'(<details class="wbtoc" id="wbtoc">.*?)</ul></details>',
                   lambda m: m.group(1) + '<li class="t1 k-section"><a href="#bibliography">References</a></li></ul></details>',
                   t, count=1, flags=re.S)
    badge = answer_badge
    t = re.sub(r'(<span id="[^"]*" class="runin">)(<strong>.*?</strong></span>) WBASTATE(\w+)WB ?',
               lambda m: f'{m.group(1)}{badge(m.group(3))} {m.group(2)} ', t)   # the badge inline in the heading, before the question
    t = re.sub(r'WBASTATE(\w+)WB ?', lambda m: badge(m.group(1)) + ' ', t)
    # the contact address: plain in the PDFs, put together in the browser here so that harvesters do not read it in the source
    t = t.replace('WBMAILTOKEN', f'<a class="wbmail" href="#" data-m="{CONTACT[::-1]}">e-mail</a>'
                  '<script>document.querySelectorAll("a.wbmail").forEach(function (a) { var m = a.dataset.m.split("").reverse().join(""); a.href = "mai" + "lto:" + m; a.textContent = m; });</script>')
    t = re.sub(
        r'<h1 class="title"([^>]*)>(.*?)<br />\s*(.*?)</h1>',
        r'<h1 class="title"\1>\2</h1>\n<p class="subtitle">\3</p>',
        t, count=1, flags=re.S,
    )
    # a mark inside a formula (scripts/webbook.lua writes it as text in brackets): gray, as in the PDF
    t = re.sub(r'<mtext((?: [a-z]+="[^"]*")*)>(\[[A-Z]{1,2} [^\]<]{1,60}\])</mtext>', r'<mtext\1 mathcolor="gray">\2</mtext>', t)
    t = stretch_sized_scripts(t)
    t = re.sub(r'(src=")(?:\./)?figures/([^"]+?)\.pdf"', lambda m: f'{m.group(1)}paper/figures/{m.group(2)}.svg"', t)
    t = re.sub(r'<table\b.*?</table>', lambda m: f'<div class="table-scroll">{m.group(0)}</div>', t, flags=re.S)
    if 'WBPAGESSHEETSFULL' in t:
        art_sheets = mathml_in_html(build_sheets.render_article_sheets_html(prefix=''))
        t = t.replace('<p>WBPAGESSHEETSFULL</p>', art_sheets).replace('WBPAGESSHEETSFULL', art_sheets)
    if 'WBPAGESSHEETSCONDENSED' in t:
        cond_sheets = mathml_in_html(build_sheets.render_condensed_sheets_html(prefix=''))
        t = t.replace('<p>WBPAGESSHEETSCONDENSED</p>', cond_sheets).replace('WBPAGESSHEETSCONDENSED', cond_sheets)
    if page == 'book':
        t = apply_chapter_keys(t)
    t = apply_anchor_aliases(t, page)
    if page == 'method':
        t = link_method_checks(t)
    t = site_common.marks_for_tests(t)   # tests cited as [T] marks, never by their long names (18 Dec)
    rp = os.path.join(root, 'registry', 'redirects.json')
    if os.path.isfile(rp):
        hmap = {}
        pref = '/' + out_name + '#'
        for old_u, tgt in json.load(open(rp, encoding='utf-8')).items():
            if old_u.startswith(pref):
                hmap[old_u.split('#', 1)[1]] = tgt.lstrip('/')
        if hmap:
            hjs = (
                "<script>(function(){function r(){var h=location.hash.replace(/^#/,'');"
                "if(!h)return;var m=" + json.dumps(hmap, separators=(',', ':')) + ";"
                "if(m[h])location.replace(m[h]);}r();addEventListener('hashchange',r);})();</script>"
            )
            t = t.replace('</body>', hjs + '\n</body>', 1)
    # a function's name (\cos, \ln) and its argument: TeX's thin space, unless a bracket follows (MathML's U+2061 has none)
    t = re.sub(r'<mo>&#8289;</mo>(?!(?:</mrow>)?<mo\b[^>]*>[(\[{|\u27e8])', '<mo rspace="0.1667em">&#8289;</mo>', t)
    t = t.replace(' xmlns="http://www.w3.org/1998/Math/MathML"', '')   # an HTML page puts <math> in MathML's namespace itself
    # the TeX source of each formula is in paper/ and the PDF; on the page it would only add weight (a sixth of the book)
    t = re.sub(r'<semantics>(.*?)<annotation encoding="application/x-tex">.*?</annotation></semantics>', r'\1', t, flags=re.S)
    # a bar | or \\| is an ordinary symbol in TeX: no space inside |x| or ||R|| (a browser spaces them as relations)
    t = re.sub(r'<mo((?: (?!lspace|rspace)[a-z-]+="[^"]*")*)>(\||\u2225|\u2016)</mo>', r'<mo\1 lspace="0" rspace="0">\2</mo>', t)
    t = split_display_rows(t)   # after the annotation goes: the pieces are cut at the formula's own top level
    open(f'{SITE}/{out_name}', 'w').write(t)


METHOD_CHECK_LINKS = (
    ('<code>test_config</code>', f'{REPO_URL}/blob/main/src/python/physics/tests/test_config.py'),
    ('<code>test_numbers</code>', f'{REPO_URL}/blob/main/src/python/physics/tests/test_numbers.py'),
    ('<code>test_sides</code>', f'{REPO_URL}/blob/main/src/python/physics/tests/test_sides.py'),
    ('<code>lake build</code>', f'{REPO_URL}/blob/main/lakefile.toml'),
    ('the axiom check', f'{REPO_URL}/blob/main/tools/check_axioms.py'),
    ('<code>physics/config.py</code>', f'{REPO_URL}/blob/main/src/python/physics/config.py'),
    ('<code>physics.data</code>', f'{REPO_URL}/tree/main/src/python/physics/data'),
    ('<code>data.codata</code>', f'{REPO_URL}/blob/main/src/python/physics/data/codata.py'),
    ('<code>data.codata_transitions</code>', f'{REPO_URL}/blob/main/src/python/physics/data/codata_transitions.py'),
    ('<code>data.pdg</code>', f'{REPO_URL}/blob/main/src/python/physics/data/pdg.py'),
    ('<code>data.nist</code>', f'{REPO_URL}/blob/main/src/python/physics/data/nist.py'),
    ('<code>data.iaea</code>', f'{REPO_URL}/blob/main/src/python/physics/data/iaea.py'),
    ('<code>data.planck</code>', f'{REPO_URL}/blob/main/src/python/physics/data/planck.py'),
    ('<code>data.gwtc</code>', f'{REPO_URL}/blob/main/src/python/physics/data/gwtc.py'),
    ('<code>data.gpb</code>', f'{REPO_URL}/blob/main/src/python/physics/data/gpb.py'),
    ('<code>particles/pdg_views.py</code>', f'{REPO_URL}/blob/main/src/python/physics/observer/particles/pdg_views.py'),
    ('the atoms against NIST', f'{REPO_URL}/blob/main/src/python/physics/observer/atoms/valence.py'),
    ('the nuclear chart against the IAEA', f'{REPO_URL}/blob/main/src/python/physics/observer/nuclei/chart.py'),
    ('<code>sims/runNNNN/lab_notes.md</code>', f'{REPO_URL}/tree/main/sims'),
    ('<code>/claims/&lt;ID&gt;.html</code>', 'claims/index.html'),
    ('<code>procedure/rules.toml</code>', f'{REPO_URL}/blob/main/procedure/rules.toml'),
    ('<code>procedure/README.md</code>', f'{REPO_URL}/blob/main/procedure/README.md'),
    ('<code>tools/commit.py</code>', f'{REPO_URL}/blob/main/tools/commit.py'),
    ('<code>tools/brief.py</code>', f'{REPO_URL}/blob/main/tools/brief.py'),
    ('<code>tools/check.sh</code>', f'{REPO_URL}/blob/main/tools/check.sh'),
    ('<code>test_procedure</code>', f'{REPO_URL}/blob/main/src/python/physics/tests/test_procedure.py'),
)

METHOD_CODE_LINKS = (
    ('<code>src/python/physics</code>', f'{REPO_URL}/tree/main/src/python/physics'),
    ('<code>physics/sides.py</code>', f'{REPO_URL}/blob/main/src/python/physics/sides.py'),
    ('<code>e8</code>', f'{REPO_URL}/tree/main/src/python/physics/math/e8'),
    ('<code>alphabet</code>', f'{REPO_URL}/blob/main/src/python/physics/math/alphabet.py'),
    ('<code>units</code>', f'{REPO_URL}/blob/main/src/python/physics/math/units.py'),
    ('<code>machine</code>', f'{REPO_URL}/tree/main/src/python/physics/machine'),
    ('<code>particles</code>', f'{REPO_URL}/tree/main/src/python/physics/math/kind'),
    ('<code>modem</code>', f'{REPO_URL}/tree/main/src/python/physics/modem'),
    ('<code>stack</code>', f'{REPO_URL}/tree/main/src/python/physics/modem/stack'),
    ('<code>spacetime</code>', f'{REPO_URL}/tree/main/src/python/physics/observer/spacetime'),
    ('<code>observer</code>', f'{REPO_URL}/blob/main/src/python/physics/observer/__init__.py'),
    ('<code>universe</code>', f'{REPO_URL}/blob/main/src/python/physics/observer/universe.py'),
    ('<code>atoms</code>', f'{REPO_URL}/tree/main/src/python/physics/observer/atoms'),
    ('<code>nuclei</code>', f'{REPO_URL}/tree/main/src/python/physics/observer/nuclei'),
    ('<code>molecules</code>', f'{REPO_URL}/tree/main/src/python/physics/observer/molecules'),
    ('<code>light</code>', f'{REPO_URL}/tree/main/src/python/physics/observer/light'),
    ('<code>quantum</code>', f'{REPO_URL}/tree/main/src/python/physics/observer/quantum'),
    ('<code>thermo</code>', f'{REPO_URL}/tree/main/src/python/physics/observer/matter/thermo'),
    ('<code>config</code>', f'{REPO_URL}/blob/main/src/python/physics/config.py'),
    ('<code>bus</code>', f'{REPO_URL}/blob/main/src/python/physics/bus.py'),
    ('<code>physics/data/</code>', f'{REPO_URL}/tree/main/src/python/physics/data'),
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
    ('<code>physics/observer/sheets/machine_sheet.py</code>', f'{REPO_URL}/blob/main/src/python/physics/observer/sheets/machine_sheet.py'),
    ('<code>physics/observer/universe.py</code>', f'{REPO_URL}/blob/main/src/python/physics/observer/universe.py'),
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
    code_id = html_text.find(' id="the-code">')
    c_start = html_text.rfind('<h2', 0, code_id) if code_id >= 0 else -1
    next_hdr = ' id="four-lengths-of-text">'
    if c_start >= 0:
        c_end = html_text.find(next_hdr, c_start)
        c_end = html_text.rfind('<h2', c_start, c_end) if c_end >= 0 else -1
        if c_end < 0:
            c_end = html_text.find('<p class="livecap">', c_start)
        if c_end > c_start:
            code_sec = html_text[c_start:c_end]
            code_sec = _replace_outside_links(code_sec, METHOD_CODE_LINKS)
            html_text = html_text[:c_start] + '<section id="code" class="code-section">\n' + code_sec + '</section>\n' + html_text[c_end:]
            html_text = html_text.replace('href="#the-code"', 'href="#code"')
    a = html_text.find('<article class="wb">')
    end = html_text.find('</article>', a) if a >= 0 else -1
    if a < 0 or end < 0:
        return html_text
    head, body, tail = html_text[:a], html_text[a:end], html_text[end:]
    body = _replace_outside_links(body, METHOD_CHECK_LINKS)
    # section 2 speaks of the ledger: its first "the ledger" in the text links the page that lists it (ledger.html)
    r2, r3 = body.find('id="rule-2"'), body.find('id="rule-3"')
    if 0 <= r2 < r3:
        parts = re.split(r'(<a\b[^>]*>.*?</a>|<h[1-6]\b[^>]*>.*?</h[1-6]>|<[^>]+>)', body[r2:r3], flags=re.S)
        for i in range(0, len(parts), 2):
            if 'the ledger' in parts[i]:
                parts[i] = parts[i].replace('the ledger', 'the <a href="ledger.html">ledger</a>', 1)
                break
        body = body[:r2] + ''.join(parts) + body[r3:]
    return head + body + tail


ANCHOR_ALIASES = {
    'answers': [
        ('is-the-world-holographic', 'is-the-universe-holographic'),
        ('gravity-spacetime-and-time--is-the-world-holographic', 'gravity-spacetime-and-time--is-the-universe-holographic'),
        ('why-does-time-have-a-direction-and-why-did-the-world-start-in-order', 'why-does-time-have-a-direction-and-why-did-the-universe-start-in-order'),
        ('foundations--why-does-time-have-a-direction-and-why-did-the-world-start-in-order', 'foundations--why-does-time-have-a-direction-and-why-did-the-universe-start-in-order'),
    ],
    'book': [
        ('the-number-120', 'the-number-beth-120'),
        ('four-days-and-the-number-120-again', 'four-days-and-the-number-beth-again'),
        ('how-many-links-and-a-body-as-120-bits', 'how-many-links-and-a-year-of-beth-bits-the-length-of-a-body'),
        ('why-no-sizes', 'why-counts-give-no-sizes'),
        ('the-nucleon-and-the-nucleus-on-the-screen-on-the-holon-net-and-in-the-views', 'the-nucleon-and-the-nucleus-on-the-screen-on-the-screen-and-in-the-views'),
        ('nucleus-in-units-of-e8--the-nucleon-and-the-nucleus-on-the-screen-on-the-holon-net-and-in-the-views', 'nucleus-in-units-of-e8--the-nucleon-and-the-nucleus-on-the-screen-on-the-screen-and-in-the-views'),
        ('the-stack-as-the-history-of-the-world', 'the-stack-as-the-history-of-the-universe'),
        ('stack-as-time--the-stack-as-the-history-of-the-world', 'stack-as-time--the-stack-as-the-history-of-the-universe'),
        ('the-hubble-constant-a-target-not-reached', 'the-hubble-constant'),
        ('the-established-results', 'the-published-and-measured-results'),
        ('nucleus-in-units-of-e8--the-established-results', 'nucleus-in-units-of-e8--the-published-and-measured-results'),
        ('universe-count--the-hubble-constant-a-target-not-reached', 'universe-count--the-hubble-constant'),
        ('the-couplings', 'forces-are-the-clocks--the-couplings'),
        ('meetings-of-chronons-and-a-plate-of-pixels', 'meetings-of-chronons-and-a-screen-of-pixels'),
        ('one-e8-at-every-place--meetings-of-chronons-and-a-plate-of-pixels', 'one-e8-at-every-place--meetings-of-chronons-and-a-screen-of-pixels'),
        ('running-back-on-the-plate', 'running-back-on-the-screen'),
        ('reversing-the-turn--running-back-on-the-plate', 'reversing-the-turn--running-back-on-the-screen'),
        ('failed-predictions-running-back-on-the-plate', 'failed-predictions-running-back-on-the-screen'),
        ('negative-results--failed-predictions-running-back-on-the-plate', 'negative-results--failed-predictions-running-back-on-the-screen'),
        ('ref-brewer2019', 'app-not-reached--references'),
        # appendix A (ledger): headings without parenthesized counts
        ('app:ledger--borrowed-laws-24', 'app:ledger--borrowed-laws'),
        ('borrowed-laws-24', 'app:ledger--borrowed-laws'),
        ('app:ledger--found-laws-6', 'app:ledger--found-laws'),
        ('found-laws-6', 'app:ledger--found-laws'),
        ('app:ledger--given-4', 'app:ledger--given'),
        ('given-4', 'app:ledger--given'),
        ('app:ledger--interpretations-21', 'app:ledger--interpretations'),
        ('interpretations-21', 'app:ledger--interpretations'),
        ('app:ledger--numerics-7', 'app:ledger--numerics'),
        ('numerics-7', 'app:ledger--numerics'),
        ('app:ledger--put-in-55', 'app:ledger--put-in'),
        ('put-in-55', 'app:ledger--put-in'),
        # appendix B (not-reached): headings without parenthesized counts
        ('app:not-reached--compact-stars-9', 'app:not-reached--compact-stars'),
        ('compact-stars-9', 'app:not-reached--compact-stars'),
        ('app:not-reached--dark-matter-1', 'app:not-reached--dark-matter'),
        ('dark-matter-1', 'app:not-reached--dark-matter'),
        ('app:not-reached--electromagnetism-and-light-7', 'app:not-reached--electromagnetism-and-light'),
        ('electromagnetism-and-light-7', 'app:not-reached--electromagnetism-and-light'),
        ('app:not-reached--gravity-beyond-the-vacuum-the-greybody-factors-and-the-echoes-9', 'app:not-reached--gravity-beyond-the-vacuum-the-greybody-factors-and-the-echoes'),
        ('gravity-beyond-the-vacuum-the-greybody-factors-and-the-echoes-9', 'app:not-reached--gravity-beyond-the-vacuum-the-greybody-factors-and-the-echoes'),
        ('app:not-reached--lorentz-invariance-and-its-theorems-4', 'app:not-reached--lorentz-invariance-and-its-theorems'),
        ('lorentz-invariance-and-its-theorems-4', 'app:not-reached--lorentz-invariance-and-its-theorems'),
        ('app:not-reached--meetings-annihilation-pair-creation-and-binding-33', 'app:not-reached--meetings-annihilation-pair-creation-and-binding'),
        ('meetings-annihilation-pair-creation-and-binding-33', 'app:not-reached--meetings-annihilation-pair-creation-and-binding'),
        ('app:not-reached--mirrors-and-the-arrow-of-time-18', 'app:not-reached--mirrors-and-the-arrow-of-time'),
        ('mirrors-and-the-arrow-of-time-18', 'app:not-reached--mirrors-and-the-arrow-of-time'),
        ('app:not-reached--phases-and-the-clock-4', 'app:not-reached--phases-and-the-clock'),
        ('phases-and-the-clock-4', 'app:not-reached--phases-and-the-clock'),
        ('app:not-reached--quantum-mechanics-on-the-walk-6', 'app:not-reached--quantum-mechanics-on-the-walk'),
        ('quantum-mechanics-on-the-walk-6', 'app:not-reached--quantum-mechanics-on-the-walk'),
        ('app:not-reached--the-atoms-18', 'app:not-reached--the-atoms'),
        ('the-atoms-18', 'app:not-reached--the-atoms'),
        ('app:not-reached--the-couplings-8', 'app:not-reached--the-couplings'),
        ('the-couplings-8', 'app:not-reached--the-couplings'),
        ('app:not-reached--the-data-sets-5', 'app:not-reached--the-data-sets'),
        ('the-data-sets-5', 'app:not-reached--the-data-sets'),
        ('app:not-reached--the-dictionary-10', 'app:not-reached--the-dictionary'),
        ('the-dictionary-10', 'app:not-reached--the-dictionary'),
        ('app:not-reached--the-expanding-universe-4', 'app:not-reached--the-expanding-universe'),
        ('the-expanding-universe-4', 'app:not-reached--the-expanding-universe'),
        ('app:not-reached--the-gauge-fields-2', 'app:not-reached--the-gauge-fields'),
        ('the-gauge-fields-2', 'app:not-reached--the-gauge-fields'),
        ('app:not-reached--the-hubble-constant-1', 'app:not-reached--the-expanding-universe'),
        ('the-hubble-constant-1', 'app:not-reached--the-expanding-universe'),
        ('app:not-reached--the-magnetic-anomalies-4', 'app:not-reached--the-magnetic-anomalies'),
        ('the-magnetic-anomalies-4', 'app:not-reached--the-magnetic-anomalies'),
        ('app:not-reached--the-mixing-11', 'app:not-reached--the-mixing'),
        ('the-mixing-11', 'app:not-reached--the-mixing'),
        ('app:not-reached--the-nuclei-30', 'app:not-reached--the-nuclei'),
        ('the-nuclei-30', 'app:not-reached--the-nuclei'),
        ('app:not-reached--the-quark-and-family-masses-38', 'app:not-reached--the-quark-and-family-masses'),
        ('the-quark-and-family-masses-38', 'app:not-reached--the-quark-and-family-masses'),
        ('app:not-reached--the-screen-the-bulk-and-the-fluid-40', 'app:not-reached--the-screen-the-bulk-and-the-fluid'),
        ('the-screen-the-bulk-and-the-fluid-40', 'app:not-reached--the-screen-the-bulk-and-the-fluid'),
        ('app:not-reached--the-strong-force-and-collisions-15', 'app:not-reached--the-strong-force-and-collisions'),
        ('the-strong-force-and-collisions-15', 'app:not-reached--the-strong-force-and-collisions'),
        ('app:not-reached--the-texts-own-targets-2', 'app:not-reached--the-texts-own-targets'),
        ('the-texts-own-targets-2', 'app:not-reached--the-texts-own-targets'),
        ('app:not-reached--thermodynamics-6', 'app:not-reached--thermodynamics'),
        ('thermodynamics-6', 'app:not-reached--thermodynamics'),
        ('app:not-reached--time-translation-state-and-hidden-choices-3', 'app:not-reached--time-translation-state-and-hidden-choices'),
        ('time-translation-state-and-hidden-choices-3', 'app:not-reached--time-translation-state-and-hidden-choices'),
        # negative-results: headings without parenthesized counts
        ('negative-results--compact-stars-9.', 'negative-results--compact-stars.'),
        ('compact-stars-9.', 'negative-results--compact-stars.'),
        ('negative-results--dark-matter-1.', 'negative-results--dark-matter.'),
        ('dark-matter-1.', 'negative-results--dark-matter.'),
        ('negative-results--electromagnetism-and-light-7.', 'negative-results--electromagnetism-and-light.'),
        ('electromagnetism-and-light-7.', 'negative-results--electromagnetism-and-light.'),
        ('negative-results--gravity-beyond-the-vacuum-the-greybody-factors-and-the-echoes-9.', 'negative-results--gravity-beyond-the-vacuum-the-greybody-factors-and-the-echoes.'),
        ('gravity-beyond-the-vacuum-the-greybody-factors-and-the-echoes-9.', 'negative-results--gravity-beyond-the-vacuum-the-greybody-factors-and-the-echoes.'),
        ('negative-results--lorentz-invariance-and-its-theorems-4.', 'negative-results--lorentz-invariance-and-its-theorems.'),
        ('lorentz-invariance-and-its-theorems-4.', 'negative-results--lorentz-invariance-and-its-theorems.'),
        ('negative-results--meetings-annihilation-pair-creation-and-binding-6.', 'negative-results--meetings-annihilation-pair-creation-and-binding.'),
        ('meetings-annihilation-pair-creation-and-binding-6.', 'negative-results--meetings-annihilation-pair-creation-and-binding.'),
        ('negative-results--mirrors-and-the-arrow-of-time-18.', 'negative-results--mirrors-and-the-arrow-of-time.'),
        ('mirrors-and-the-arrow-of-time-18.', 'negative-results--mirrors-and-the-arrow-of-time.'),
        ('negative-results--phases-and-the-clock-4.', 'negative-results--phases-and-the-clock.'),
        ('phases-and-the-clock-4.', 'negative-results--phases-and-the-clock.'),
        ('negative-results--quantum-mechanics-on-the-walk-6.', 'negative-results--quantum-mechanics-on-the-walk.'),
        ('quantum-mechanics-on-the-walk-6.', 'negative-results--quantum-mechanics-on-the-walk.'),
        ('negative-results--the-atoms-16.', 'negative-results--the-atoms.'),
        ('the-atoms-16.', 'negative-results--the-atoms.'),
        ('negative-results--the-couplings-8.', 'negative-results--the-couplings.'),
        ('the-couplings-8.', 'negative-results--the-couplings.'),
        ('negative-results--the-data-sets-5.', 'negative-results--the-data-sets.'),
        ('the-data-sets-5.', 'negative-results--the-data-sets.'),
        ('negative-results--the-expanding-universe-5.', 'negative-results--the-expanding-universe.'),
        ('the-expanding-universe-5.', 'negative-results--the-expanding-universe.'),
        ('negative-results--the-gauge-fields-3.', 'negative-results--the-gauge-fields.'),
        ('the-gauge-fields-3.', 'negative-results--the-gauge-fields.'),
        ('negative-results--the-hubble-constant-1.', 'negative-results--the-expanding-universe.'),
        ('the-hubble-constant-1.', 'negative-results--the-expanding-universe.'),
        ('negative-results--the-magnetic-anomalies-4.', 'negative-results--the-magnetic-anomalies.'),
        ('the-magnetic-anomalies-4.', 'negative-results--the-magnetic-anomalies.'),
        ('negative-results--the-mixing-11.', 'negative-results--the-mixing.'),
        ('the-mixing-11.', 'negative-results--the-mixing.'),
        ('negative-results--the-nuclei-30.', 'negative-results--the-nuclei.'),
        ('the-nuclei-30.', 'negative-results--the-nuclei.'),
        ('negative-results--the-quark-and-family-masses-38.', 'negative-results--the-quark-and-family-masses.'),
        ('the-quark-and-family-masses-38.', 'negative-results--the-quark-and-family-masses.'),
        ('negative-results--the-strong-force-and-collisions-15.', 'negative-results--the-strong-force-and-collisions.'),
        ('the-strong-force-and-collisions-15.', 'negative-results--the-strong-force-and-collisions.'),
        ('negative-results--thermodynamics-6.', 'negative-results--thermodynamics.'),
        ('thermodynamics-6.', 'negative-results--thermodynamics.'),
        ('negative-results--time-translation-state-and-hidden-choices-6.', 'negative-results--time-translation-state-and-hidden-choices.'),
        ('time-translation-state-and-hidden-choices-6.', 'negative-results--time-translation-state-and-hidden-choices.'),
    ],
    'article': [
        ('bits-in-a-wave-out-modulation', 'from-e_8-to-spacetime--modulation.'),
        ('a-body-as-120-dots.', 'sec:tick--the-marks-and-the-year.'),   # the year beth = 4 days, one day on each link
        # appendix A (ledger): headings without parenthesized counts
        ('app:ledger--borrowed-laws-24', 'app:ledger--borrowed-laws'),
        ('borrowed-laws-24', 'app:ledger--borrowed-laws'),
        ('app:ledger--found-laws-6', 'app:ledger--found-laws'),
        ('found-laws-6', 'app:ledger--found-laws'),
        ('app:ledger--given-4', 'app:ledger--given'),
        ('given-4', 'app:ledger--given'),
        ('app:ledger--interpretations-21', 'app:ledger--interpretations'),
        ('interpretations-21', 'app:ledger--interpretations'),
        ('app:ledger--numerics-7', 'app:ledger--numerics'),
        ('numerics-7', 'app:ledger--numerics'),
        ('app:ledger--put-in-55', 'app:ledger--put-in'),
        ('put-in-55', 'app:ledger--put-in'),
        # appendix B (not-reached): headings without parenthesized counts
        ('app:not-reached--compact-stars-9', 'app:not-reached--compact-stars'),
        ('compact-stars-9', 'app:not-reached--compact-stars'),
        ('app:not-reached--dark-matter-1', 'app:not-reached--dark-matter'),
        ('dark-matter-1', 'app:not-reached--dark-matter'),
        ('app:not-reached--electromagnetism-and-light-7', 'app:not-reached--electromagnetism-and-light'),
        ('electromagnetism-and-light-7', 'app:not-reached--electromagnetism-and-light'),
        ('app:not-reached--gravity-beyond-the-vacuum-the-greybody-factors-and-the-echoes-9', 'app:not-reached--gravity-beyond-the-vacuum-the-greybody-factors-and-the-echoes'),
        ('gravity-beyond-the-vacuum-the-greybody-factors-and-the-echoes-9', 'app:not-reached--gravity-beyond-the-vacuum-the-greybody-factors-and-the-echoes'),
        ('app:not-reached--lorentz-invariance-and-its-theorems-4', 'app:not-reached--lorentz-invariance-and-its-theorems'),
        ('lorentz-invariance-and-its-theorems-4', 'app:not-reached--lorentz-invariance-and-its-theorems'),
        ('app:not-reached--meetings-annihilation-pair-creation-and-binding-33', 'app:not-reached--meetings-annihilation-pair-creation-and-binding'),
        ('meetings-annihilation-pair-creation-and-binding-33', 'app:not-reached--meetings-annihilation-pair-creation-and-binding'),
        ('app:not-reached--mirrors-and-the-arrow-of-time-18', 'app:not-reached--mirrors-and-the-arrow-of-time'),
        ('mirrors-and-the-arrow-of-time-18', 'app:not-reached--mirrors-and-the-arrow-of-time'),
        ('app:not-reached--phases-and-the-clock-4', 'app:not-reached--phases-and-the-clock'),
        ('phases-and-the-clock-4', 'app:not-reached--phases-and-the-clock'),
        ('app:not-reached--quantum-mechanics-on-the-walk-6', 'app:not-reached--quantum-mechanics-on-the-walk'),
        ('quantum-mechanics-on-the-walk-6', 'app:not-reached--quantum-mechanics-on-the-walk'),
        ('app:not-reached--the-atoms-18', 'app:not-reached--the-atoms'),
        ('the-atoms-18', 'app:not-reached--the-atoms'),
        ('app:not-reached--the-couplings-8', 'app:not-reached--the-couplings'),
        ('the-couplings-8', 'app:not-reached--the-couplings'),
        ('app:not-reached--the-data-sets-5', 'app:not-reached--the-data-sets'),
        ('the-data-sets-5', 'app:not-reached--the-data-sets'),
        ('app:not-reached--the-dictionary-10', 'app:not-reached--the-dictionary'),
        ('the-dictionary-10', 'app:not-reached--the-dictionary'),
        ('app:not-reached--the-expanding-universe-4', 'app:not-reached--the-expanding-universe'),
        ('the-expanding-universe-4', 'app:not-reached--the-expanding-universe'),
        ('app:not-reached--the-gauge-fields-2', 'app:not-reached--the-gauge-fields'),
        ('the-gauge-fields-2', 'app:not-reached--the-gauge-fields'),
        ('app:not-reached--the-hubble-constant-1', 'app:not-reached--the-expanding-universe'),
        ('the-hubble-constant-1', 'app:not-reached--the-expanding-universe'),
        ('app:not-reached--the-magnetic-anomalies-4', 'app:not-reached--the-magnetic-anomalies'),
        ('the-magnetic-anomalies-4', 'app:not-reached--the-magnetic-anomalies'),
        ('app:not-reached--the-mixing-11', 'app:not-reached--the-mixing'),
        ('the-mixing-11', 'app:not-reached--the-mixing'),
        ('app:not-reached--the-nuclei-30', 'app:not-reached--the-nuclei'),
        ('the-nuclei-30', 'app:not-reached--the-nuclei'),
        ('app:not-reached--the-quark-and-family-masses-38', 'app:not-reached--the-quark-and-family-masses'),
        ('the-quark-and-family-masses-38', 'app:not-reached--the-quark-and-family-masses'),
        ('app:not-reached--the-screen-the-bulk-and-the-fluid-40', 'app:not-reached--the-screen-the-bulk-and-the-fluid'),
        ('the-screen-the-bulk-and-the-fluid-40', 'app:not-reached--the-screen-the-bulk-and-the-fluid'),
        ('app:not-reached--the-strong-force-and-collisions-15', 'app:not-reached--the-strong-force-and-collisions'),
        ('the-strong-force-and-collisions-15', 'app:not-reached--the-strong-force-and-collisions'),
        ('app:not-reached--the-texts-own-targets-2', 'app:not-reached--the-texts-own-targets'),
        ('the-texts-own-targets-2', 'app:not-reached--the-texts-own-targets'),
        ('app:not-reached--thermodynamics-6', 'app:not-reached--thermodynamics'),
        ('thermodynamics-6', 'app:not-reached--thermodynamics'),
        ('app:not-reached--time-translation-state-and-hidden-choices-3', 'app:not-reached--time-translation-state-and-hidden-choices'),
        ('time-translation-state-and-hidden-choices-3', 'app:not-reached--time-translation-state-and-hidden-choices'),
    ],
    'letter': [
        ('ref-maxwell1854', 'refs'),
        ('a-black-sphere.', 'the-dark-sphere.'),
        ('a-constant-through-the-modem-from-1128-to-1137.036.', 'the-charges-are-counts.'),
        ('an-electron-and-light.', 'the-walk-and-diracs-mass-shell.'),
        ('an-electron-in-spacetime', 'quantum'),
        ('charge-symmetry-and-the-first-body-through-the-screen.', 'the-charges-are-counts.'),
        ('e_8-what-is-counted-particles-and-forces', 'sec:tick'),
        ('e_9-the-modem-from-counting-to-measuring', 'the-modem.'),
        ('e_12-what-is-measured-spacetime', 'four-null-links.'),
        ('four-whole-numbers.', 'the-tick-and-the-day.'),
        ('gravity-the-shares-read-as-a-clock-and-a-ruler.', 'gravity--a-clock-and-a-ruler.'),
        ('its-limits.', 'the-walk-and-diracs-mass-shell.'),
        ('modulation-and-demodulation.', 'three-clocks-added-and-multiplied.'),
        ('numbers-and-what-is-put-in.', 'what-is-put-in-and-what-is-not-reached'),
        ('one-e_8-holds-the-building-blocks.', 'the-multiplets.'),
        ('one-root-followed-all-the-way.', 'the-chronon.'),
        ('the-atom-the-chronon-read-as-time-and-space.', 'the-modem.'),
        ('the-atom.', 'focks-sphere.'),
        ('the-chain.', 'one-diagram.'),
        ('the-charges.', 'the-charges-are-counts.'),
        ('the-five.', 'the-five-and-the-day-vector.'),
        ('the-ladder-of-numbers.', 'one-diagram.'),
        ('the-observers-angle-and-depth.', 'the-modem.'),
        ('the-projection-both-ways.', 'the-modem.'),
        ('the-quantum-the-chronon-read-as-a-direction.', 'quantum'),
        ('the-standard-model-input-by-input.', 'the-multiplets.'),
        ('the-storey-as-a-function.', 'one-diagram.'),
        ('the-triangle-and-the-bracket.', 'trinification.'),
        ('the-view-from-inside.', 'the-modem.'),
        ('the-walk.', 'the-walk-and-diracs-mass-shell.'),
        ('two-bodies-and-the-field-through-the-modem.', 'two-bodies.'),
        ('what-is-read-and-what-is-not-there', 'what-is-put-in-and-what-is-not-reached'),
        ('where-the-picture-stops.', 'what-is-not-reached.'),
        ('windows-of-resolution.', 'the-tick-and-the-day.'),
    ],
}
ANCHOR_ALIASES['article-illustrated'] = ANCHOR_ALIASES['article']
# the questions page, sorted by today's state (18 Dec): three questions changed section; their old scoped anchors stay
ANCHOR_ALIASES['questions'] = [
    ('the-objections-not-yet-decided--does-sin2theta_w-38-run-to-the-measured-value',
     'the-objections-that-stand--does-sin2theta_w-38-run-to-the-measured-value'),
    ('the-objections-that-dissolve-and-the-failures-we-already-state--do-colemanmandula-and-haagłopuszańskisohnius-not-forbid-mixing-internal-and-spacetime-symmetry',
     'the-objections-not-yet-decided--do-colemanmandula-and-haagłopuszańskisohnius-not-forbid-mixing-internal-and-spacetime-symmetry'),
    ('the-objections-not-yet-decided--is-the-lepton-phase-not-numerology-and-is-it-not-already-off',   # 18 Dec: H-022 is part, the answer is back under the failures we state
     'the-objections-that-dissolve-and-the-failures-we-already-state--is-the-lepton-phase-not-numerology-and-is-it-not-already-off'),
]

# the addresses the new order of the levels retired (24 Dec), old -> new by page: registry/retired_anchors.json. An entry
# there goes before one above, whose own target may have been retired since.
for _page, _new in json.load(open(os.path.join(root, 'registry', 'retired_anchors.json'), encoding='utf-8')).items():
    ANCHOR_ALIASES[_page] = [(o, g) for o, g in ANCHOR_ALIASES.get(_page, ()) if o not in _new] + list(_new.items())
ANCHOR_ALIASES['article-illustrated'] = ANCHOR_ALIASES['article']


_TAG_OPEN = re.compile(r'<[a-zA-Z0-9]+\b')


def _tag_with_id(t: str, target_id: str, start: int = 0):
    """(start, end) of the first tag that carries id="target_id", as the pattern <name ... id="target_id" ...> finds
    it, or None. Found by the id itself and not by trying the pattern at every '<' of a page of megabytes (that took
    37 s a build, 16 Dec)."""
    needle = f'id="{target_id}"'
    i = t.find(needle, start)
    while i >= 0:
        if i == 0 or not (t[i - 1].isalnum() or t[i - 1] == '_'):   # \bid: no word character before the id
            gt = t.rfind('>', 0, i)
            m = _TAG_OPEN.search(t, gt + 1, i)
            if m:
                end = t.find('>', i + len(needle))
                if end >= 0:
                    return m.start(), end + 1
        i = t.find(needle, i + 1)
    return None


_ID_ATTR = re.compile(r'id="([^"]*)"')


# hidden anchors right inside the page's grid would be its first cells and push the contents and the text over
_ANCHORS_IN_THE_GRID = re.compile(r'(<div class="wbpage[^"]*">\s*)((?:<span id="[^"]*" aria-hidden="true"></span>\s*)+)')


def apply_anchor_aliases(t, page):
    """Preserve retired live anchors as hidden span aliases right at their current targets; those of the contents
    stand before the page's grid, not in it."""
    return _ANCHORS_IN_THE_GRID.sub(r'\2\1', _alias_spans(t, page))


def _alias_spans(t, page):
    pairs = ANCHOR_ALIASES.get(page, ())
    olds = [o for o, _ in pairs]
    if len(set(olds)) == len(olds) and not set(olds) & {g for _, g in pairs}:
        # no alias names another alias (none repeated, none a target): one pass over the page finds every place
        have = {m.group(1): m.start() for m in reversed(list(_ID_ATTR.finditer(t)))}   # each id's first place
        at = {}
        for g in {g for o, g in pairs if o not in have}:
            hit = _tag_with_id(t, g, have[g]) if g in have else None
            at[g] = hit[0] if hit else None
        ins = [(at[g], k, o) for k, (o, g) in enumerate(pairs) if o not in have and at.get(g) is not None]
        for pos, _, o in sorted(ins, reverse=True):
            t = t[:pos] + f'<span id="{o}" aria-hidden="true"></span>' + t[pos:]
        return t
    for old_id, target_id in pairs:
        if f'id="{old_id}"' in t:
            continue
        at = _tag_with_id(t, target_id)
        if at is not None:
            t = t[:at[0]] + f'<span id="{old_id}" aria-hidden="true"></span>' + t[at[0]:]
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

# ---- formulas drawn at build (16 Dec) ---------------------------------------------------------------------------
# pandoc writes every formula of the papers as MathML, which browsers draw natively: no script typesets the page at
# load. A generator that wrote TeX for the browser (the sheets: \(...\), \[...\]) is put through pandoc the same way.
_TEX_IN_HTML = re.compile(r'\\\((.+?)\\\)|\\\[(.+?)\\\]', re.S)


_MTAG = re.compile(r'<(/?)([a-z]+)\b[^>]*?(/?)>')


def split_display_rows(t: str) -> str:
    """A display formula that sets several formulas side by side with a wide space (\\qquad) is cut there into one
    formula a piece, in a row that wraps: on a narrow column the pieces go onto the next line and nothing scrolls
    sideways (the owner, 16 Dec: "horizontal scrolling. That won't work")."""
    def cuts(body):
        depth, out, start = 0, [], 0
        for m in _MTAG.finditer(body):
            close, name, selfclose = m.group(1), m.group(2), m.group(3)
            if name == 'mspace' and not close and depth == 0 and 'width="2.0em"' in m.group(0):
                out.append(body[start:m.start()])
                end = body.find('</mspace>', m.end())
                start = end + len('</mspace>') if end >= 0 else m.end()
                continue
            if name == 'mspace':
                continue
            if close:
                depth -= 1
            elif not selfclose and name != 'mspace':
                depth += 1
        return out + [body[start:]] if out else []
    def outer_mrow(inner):
        if not (inner.startswith('<mrow>') and inner.endswith('</mrow>')):
            return None
        depth = 0
        for m in _MTAG.finditer(inner):
            close, name, selfclose = m.group(1), m.group(2), m.group(3)
            if name == 'mspace':
                continue
            if close:
                depth -= 1
                if depth == 0 and m.end() != len(inner):
                    return None
            elif not selfclose and name != 'mspace':
                depth += 1
        return inner[len('<mrow>'):-len('</mrow>')]
    def one(m):
        inner = m.group(1).strip()
        body = outer_mrow(inner)
        pieces = [p.strip() for p in cuts(body if body is not None else inner)]
        pieces = [p for p in pieces if p]
        if len(pieces) < 2:
            return m.group(0)
        return '<span class="eqrow">' + ''.join(f'<math display="block"><mrow>{p}</mrow></math>' for p in pieces) + '</span>'
    return re.sub(r'<math display="block"[^>]*>(.*?)</math>', one, t, flags=re.S)


def stretch_sized_scripts(t: str) -> str:
    """A sized bracket that carries a power (\\Big)^2): pandoc makes the bracket the base of an <msup>, where Chrome
    does not stretch it (the owner, 16 Dec: "a bracket problem"). The bracket goes into an <mrow> with a zero-width strut,
    which gives it a size to stretch to; its own minsize and maxsize then fix the size, and the power sits as in TeX."""
    def one(m):
        attrs = m.group(2)   # its form (prefix, postfix) kept: without it a closing bracket gets an opening one's spacing
        return (f'<{m.group(1)}><mrow><mo{attrs}>{m.group(3)}</mo>'
                '<mspace width="0" height=".8em" depth=".3em"></mspace></mrow>')
    return re.sub(r'<(msup|msub|msubsup)><mo((?: [a-z-]+="[^"]*")* minsize="[^"]*"(?: [a-z-]+="[^"]*")*)>([^<]*)</mo>', one, t)


def mathml_in_html(h: str) -> str:
    """Every \\(...\\) and \\[...\\] in a piece of HTML rendered to MathML, all in one pandoc call."""
    found = list(dict.fromkeys(m.group(0) for m in _TEX_IN_HTML.finditer(h)))
    if not found:
        return h
    def readable(f):   # the same TeX that scripts/webbook.lua makes readable: {\rm x} is \mathrm{x}
        return re.sub(r'\{\\rm\s*([^{}]*)\}', r'\\mathrm{\1}', html.unescape(f))
    src = '\n\n'.join(f'WBF{i}: {readable(f)}' for i, f in enumerate(found))
    r = subprocess.run(['pandoc', '-f', 'markdown+tex_math_single_backslash', '-t', 'html5', '--math-method=mathml', '--wrap=none'],
                       input=src, capture_output=True, text=True, check=True)
    if r.stderr.strip(): print(r.stderr.strip(), file=sys.stderr)
    out = {int(m.group(1)): m.group(2).strip() for m in re.finditer(r'<p>WBF(\d+): (.*?)</p>', r.stdout, re.S)}
    if len(out) != len(found):
        sys.exit(f'mathml_in_html: {len(found)} formulas in, {len(out)} out')
    rep = {f: out[i] for i, f in enumerate(found)}
    return _TEX_IN_HTML.sub(lambda m: stretch_sized_scripts(rep[m.group(0)]), h)


# ---- the book, a page per chapter (16 Dec) ------------------------------------------------------------------------
# pandoc makes the whole book as one page (so numbers, references and ids are the book's own); it is then cut at its
# chapters: site/book/<chapter>.html, one a chapter (the appendices, the sheets and the references included), and
# site/book.html becomes the contents: the title, the abstract, each part's opening and every chapter and section,
# each entry carrying the id of what it lists (so an address book.html#<id> of a chapter or section still lands on
# its entry). Every link into the book goes to the page that holds its anchor: site/book/anchors.json, read by the
# generators of the other pages through tools/book_pages.py. Inside a chapter page each section is a
# <section class="wbsec">, which the browser lays out only when it is on screen (content-visibility in site.css).
BOOK_DIR = SITE + '/book'
_URL_ATTR = re.compile(r'\b(href|src)=(["\'])(.*?)\2')


def _plain(h: str) -> str:
    """A heading's words as plain text (MathML's TeX annotation dropped)."""
    h = re.sub(r'<annotation\b.*?</annotation>', '', h, flags=re.S)
    h = re.sub(r'<span class="num">.*?</span>', '', h, flags=re.S)
    return re.sub(r'\s+', ' ', html.unescape(re.sub(r'<[^>]+>', '', h))).strip()


def _page_name(hid: str, taken: set) -> str:
    base = re.sub(r'[^A-Za-z0-9_-]+', '-', hid.split(':', 1)[1] if ':' in hid else hid).strip('-') or 'chapter'
    name, k = base, 2
    while name + '.html' in taken or name in ('index', 'anchors', 'references'):
        name, k = f'{base}-{k}', k + 1
    taken.add(name + '.html')
    return name + '.html'


def _heads_with_aliases(h: str, tag: str) -> list[int]:
    """Where each <tag> heading starts, a run of alias spans directly before it counted with it."""
    out = []
    for m in re.finditer(rf'<{tag}\b', h):
        s = m.start()
        while (pm := re.search(r'<span id="[^"]+" aria-hidden="true"></span>\s*$', h[max(0, s - 400):s])):
            s = max(0, s - 400) + pm.start()
        out.append(s)
    return out


def _balanced(h: str) -> bool:
    return all(len(re.findall(rf'<{tag}\b', h)) == len(re.findall(rf'</{tag}>', h)) for tag in ('div', 'section', 'details', 'table', 'ul', 'ol', 'blockquote', 'figure'))


def _relink(h: str, here: str, where: dict, up: str, local: set | None = None) -> str:
    """Links of a piece of the book as seen from the page `here` (a name in book/, or 'book.html'): an anchor held
    on another page goes to that page (an anchor the page itself holds, `local`, stays); any other address relative
    to the site's root gets `up` in front."""
    def one(m):
        attr, q, url = m.group(1), m.group(2), m.group(3)
        if url.startswith('#'):
            aid = html.unescape(url[1:])
            page = where.get(aid)
            if page is None or page == here or (local is not None and aid in local):
                return m.group(0)
            if here == 'book.html':
                target = page if page == 'book.html' else 'book/' + page
            else:
                target = '../book.html' if page == 'book.html' else page
            return f'{attr}={q}{target}{url}{q}'
        if not url or re.match(r'[A-Za-z][A-Za-z0-9+.-]*:', url) or url.startswith(('/', '//')):
            return m.group(0)
        return f'{attr}={q}{up}{url}{q}'
    return _URL_ATTR.sub(one, h)


def split_book() -> dict:
    """site/book.html (the whole book, as pandoc made it) -> site/book/<chapter>.html and the contents page."""
    t = open(f'{SITE}/book.html', encoding='utf-8').read()
    i_page = t.index('<div class="wbpage')
    head = t[:i_page]
    i_art = t.index('<article class="wb">', i_page)
    toc = re.search(r'<details class="wbtoc" id="wbtoc">.*?</details>\s*(?=<article)', t[i_page:i_art + 9], re.S).group(0).strip()
    i_body = i_art + len('<article class="wb">')
    i_cap = t.index('<p class="livecap">', i_body)
    i_end = t.index('</article></div>', i_cap)
    cap, tail = t[i_cap:i_end], t[i_end + len('</article></div>'):]
    body = t[i_body:i_cap]
    # the references (pandoc's --citeproc, at the end): a page of their own, and each chapter keeps the ones it cites
    i_bib = body.find('<h1 class="unnumbered" id="bibliography">')
    refs_html = body[i_bib:] if i_bib >= 0 else ''
    body = body[:i_bib] if i_bib >= 0 else body
    entries = {m.group(1): m.group(0) for m in re.finditer(r'(?s)<div id="(ref-[^"]+)" class="csl-entry"[^>]*>.*?</div>\s*</div>', refs_html)}
    # the units: what comes before the first part or chapter, then one unit a part or chapter (its alias spans with it)
    starts = _heads_with_aliases(body, 'h2')
    front = body[:starts[0]]
    units = []
    taken: set = set()
    for k, s in enumerate(starts):
        u = body[s:starts[k + 1] if k + 1 < len(starts) else len(body)]
        h2 = re.search(r'<h2\b([^>]*)>(.*?)</h2>', u, re.S)
        hid = re.search(r'\bid="([^"]+)"', h2.group(1)).group(1)
        part = 'part' in re.search(r'class="([^"]*)"', h2.group(1)).group(1).split()
        units.append({'id': hid, 'part': part, 'html': u, 'title': h2.group(2),
                      'page': 'book.html' if part else _page_name(hid, taken)})
    # where every anchor lives
    where: dict = {}
    for aid in re.findall(r'\bid="([^"]+)"', front):
        where[html.unescape(aid)] = 'book.html'
    for u in units:
        for aid in re.findall(r'\bid="([^"]+)"', u['html']):
            where.setdefault(html.unescape(aid), u['page'])
    for rid in entries:
        where.setdefault(rid, 'references.html')
    where.setdefault('bibliography', 'references.html')
    chapters = [u for u in units if not u['part']]
    pages = [(u['page'], u['title'], u) for u in chapters] + ([('references.html', 'References', None)] if refs_html else [])
    os.makedirs(BOOK_DIR, exist_ok=True)
    for old in os.listdir(BOOK_DIR):
        if old.endswith('.html') and old not in {p for p, _, _ in pages}:
            os.remove(os.path.join(BOOK_DIR, old))
    book_title = re.search(r'<title>(.*?)</title>', head, re.S).group(1)
    head_up = _relink(head, 'x', {}, '../')
    tail_ch = re.sub(r'<script>\(function\(\)\{function r\(\).*?</script>\n?', '', tail, flags=re.S)   # the old-address forwarding stays on book.html
    tail_up = _relink(tail_ch, 'x', {}, '../')
    for k, (name, title, u) in enumerate(pages):
        if u is not None:
            inner = u['html']
            # each section a <section class="wbsec"> (only where the cut leaves every piece whole)
            sec_starts = _heads_with_aliases(inner, 'h3')
            if sec_starts:
                bits = [inner[:sec_starts[0]]] + [inner[a:b] for a, b in zip(sec_starts, sec_starts[1:] + [len(inner)])]
                if all(_balanced(b) for b in bits):
                    inner = bits[0] + ''.join(f'<section class="wbsec">\n{b}</section>\n' for b in bits[1:])
            cited = list(dict.fromkeys(re.findall(r'href="#(ref-[^"]+)"', inner)))
            refs_part = ''
            if cited:
                refs_part = ('<h3 class="unnumbered wbrefs" id="' + re.sub(r'\W+', '-', u['id']) + '--references">References</h3>\n'
                          '<div class="references csl-bib-body" role="list">\n' + '\n'.join(entries[c] for c in cited if c in entries) + '\n</div>\n')
            plain = _plain(title)
        else:
            inner = refs_html
            refs_part = ''
            plain = 'References'
        here = name
        prev = pages[k - 1] if k > 0 else None
        nxt = pages[k + 1] if k + 1 < len(pages) else None
        def lab(p):
            n = re.search(r'<span class="num">(.*?)</span>', p[1])
            return html.escape(((n.group(1) + ' ') if n else '') + _plain(p[1]))
        pager = ('<p class="wbpager">'
                 + (f'<a href="{prev[0]}" rel="prev">&#8592; {lab(prev)}</a> · ' if prev else '')
                 + '<a href="../book.html">Contents</a>'
                 + (f' · <a href="{nxt[0]}" rel="next">{lab(nxt)} &#8594;</a>' if nxt else '') + '</p>')
        side = _relink(toc, here, where, '../')
        if u is not None:
            side = side.replace(f'<details class="wbch"><summary><a href="#{u["id"]}"', f'<details class="wbch" open data-kept="1"><summary><a href="#{u["id"]}"', 1)
        page_head = head_up.replace(f'<title>{book_title}</title>', f'<title>{html.escape(plain)} — {book_title}</title>', 1)
        # the pager follows the text at once, the chapter's references after it (the owner, 16 Dec)
        local = set(html.unescape(x) for x in re.findall(r'\bid="([^"]+)"', inner + refs_part))
        out = (page_head + '<div class="wbpage hastoc">\n' + side + '\n<article class="wb">\n'
               + _relink(inner, here, where, '../', local) + '\n' + pager + '\n'
               + _relink(refs_part, here, where, '../', local) + cap + '</article></div>' + tail_up)
        out = apply_anchor_aliases(out, 'book')
        open(os.path.join(BOOK_DIR, name), 'w', encoding='utf-8').write(out)
    # the contents page: the front (title, abstract), then each part's opening and its chapters with their sections
    items = re.findall(r'<li class="t(\d) k-(part|chapter|section)">(?:<details class="wbch"><summary>)?<a href="#([^"]+)">(.*?)</a>', toc, re.S)
    secs: dict = {}
    cur = None
    for depth, kind, aid, inner in items:
        if kind == 'chapter': cur = aid; secs[cur] = []
        elif kind == 'section' and cur is not None: secs[cur].append((aid, inner))
        elif kind == 'part': cur = None
    def aliases(u_html, aid):
        m = re.search(r'((?:<span id="[^"]+" aria-hidden="true"></span>\s*)+)<h[23]\b[^>]*\bid="' + re.escape(aid) + '"', u_html)
        return re.sub(r'\s+', '', m.group(1)) if m else ''
    # every other anchor of a chapter (a paragraph's head, a figure, a retired alias) stands at the chapter's entry, so
    # an address book.html#<anchor> made before the book had pages still opens the contents where its chapter is listed
    def ids_in(h):
        return set(html.unescape(x) for x in re.findall(r'\bid="([^"]+)"', h))
    def rest(ids, shown):
        return ''.join(f'<span id="{html.escape(a)}" aria-hidden="true"></span>' for a in sorted(ids - shown))
    parts_html, open_list = [], False   # the side contents (below) hold the address wbtoc
    shown = ids_in(front) | {'wbtoc'}
    for u in units:
        if u['part']:
            if open_list: parts_html.append('</ul>'); open_list = False
            parts_html.append(_relink(u['html'], 'book.html', where, ''))
            shown |= ids_in(u['html'])
            continue
        if not open_list: parts_html.append('<ul class="wbcontents">'); open_list = True
        href = 'book/' + u['page']
        sub = ''.join(f'<li id="{html.escape(a)}">{aliases(u["html"], a)}<a href="{href}#{html.escape(a)}">{inner}</a></li>' for a, inner in secs.get(u['id'], []))
        entry = (f'<a href="{href}">{u["title"]}</a>' + (f'<ul>{sub}</ul>' if sub else ''))
        head_aliases = aliases(u['html'], u['id'])
        here_ids = ids_in(entry) | ids_in(head_aliases) | {u['id']}
        parts_html.append(f'<li class="k-chapter" id="{html.escape(u["id"])}">{head_aliases}{rest(ids_in(u["html"]), shown | here_ids)}{entry}</li>')
        shown |= here_ids | ids_in(u['html'])
    if open_list: parts_html.append('</ul>')
    if refs_html:
        parts_html.append(f'<ul class="wbcontents"><li class="k-chapter" id="bibliography">{rest(ids_in(refs_html), shown | {"bibliography"})}'
                          '<a href="book/references.html">References</a></li></ul>')
    # book.html#<key> is a section's address (tools/check_urls.AddressRule): for every key of registry/headlines.json it
    # opens the section itself, on the page that holds it; no list of sent links is kept
    keys = [h['key'] for h in json.load(open(os.path.join(root, 'registry', 'headlines.json'), encoding='utf-8')) if h.get('key')]
    cited = {k: 'book/' + where[k] + '#' + k for k in keys if where.get(k, 'book.html') != 'book.html'}
    fwd = ('<script>(function(){var m=' + json.dumps(cited, separators=(',', ':')) + ',h=location.hash.slice(1);'
           'try{h=decodeURIComponent(h);}catch(e){}if(m[h])location.replace(m[h]);})();</script>\n') if cited else ''
    # the contents page has the side contents too, as the note, the letter and the article do: the parts and their
    # chapters, each chapter's sections folded under it (the owner, 18 Dec)
    contents = (head + fwd + '<div class="wbpage hastoc">\n' + _relink(toc, 'book.html', where, '')
                + '\n<article class="wb">' + _relink(front, 'book.html', where, '')
                + '\n'.join(parts_html) + '\n' + cap + '</article></div>' + tail)
    open(f'{SITE}/book.html', 'w', encoding='utf-8').write(contents)
    json.dump({a: 'book/' + p if p != 'book.html' else p for a, p in sorted(where.items())},
              open(os.path.join(BOOK_DIR, 'anchors.json'), 'w', encoding='utf-8'), separators=(',', ':'))
    return {'pages': len(pages), 'anchors': len(where)}


def ensure_svgs():
    for t in ('note.tex', 'letter.tex', 'article.tex', 'questions.tex', 'answers.tex'):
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
  var W = __ILLUS_WORDS__;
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
      box.innerHTML = '<div class="icard"><b>' + W.eng_title + '</b><span>' + W.eng_desc + '</span><a href="holodeck/index.html">' + W.open_eng + '</a></div>';
      cap.innerHTML = ''; return;
    }
    cap.innerHTML = '<span><b>' + b.n + '</b> · ' + (T[b.s] || b.s) + '</span><a href="' + full + '">' + W.open_full + '</a>';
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
    hint = (f'<p class="ihint">{sw_html("wb.illus_hint")} {sw_html("wb.illus_same")} <a href="article.html">{sw_html("wb.illus_article")}</a>.</p>')
    t = t.replace('<article class="wb">', '<article class="wb">' + hint, 1)
    t = t.replace('</article></div>', f'</article>\n<aside class="istage off" id="istage" aria-label="{sw_html("wb.illus_aria")}"><div class="icap" id="icap"></div><div id="ibox"></div></aside></div>', 1)
    t = t.replace(site_common.section_line('read', current_key='article', prefix=''), '', 1)
    crumb = site_common.breadcrumb([('Read', 'note.html'), ('Article', 'article.html')], 'Illustrated article')
    t = re.sub(
        r'(<h1\b[^>]*>.*?</h1>(?:\s*<p class="subtitle">.*?</p>)?(?:\s*<p class=[\'"]paper-pdf[\'"]>.*?</p>)?)',
        lambda m: m.group(1) + '\n' + crumb,
        t, count=1, flags=re.S,
    )
    t = t.replace('</style>', ICSS + '</style>', 1)
    js = {bid: {'n': bid, 's': b.get('scene') if b['status'] in ('EXISTS', 'ADAPT') else None} for bid, b in beats.items()}
    iw = json.dumps({
        'eng_title': sw('wb.illus_eng_title'),
        'eng_desc': sw('wb.illus_eng_desc'),
        'open_eng': sw('wb.illus_open_eng'),
        'open_full': sw('wb.illus_open_full'),
    }, separators=(',', ':'))
    t = t.replace('</body>', IJS.replace('__ILLUS_WORDS__', iw).replace('__BEATS__', json.dumps(js, separators=(',', ':'))).replace('__TITLES__', json.dumps(titles)) + '\n</body>', 1)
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

def _job(name):
    """One independent piece of the web pages (run in its own process; the pieces write different files)."""
    t = site_common.SITE_TITLE
    if name == 'note': build('note.tex', 'note.html', 'note', f'{t}: the note')
    elif name == 'letter': build('letter.tex', 'letter.html', 'letter', f'{t}: the letter')
    elif name == 'article': build('article.tex', 'article.html', 'article', f'{t}: the article')
    elif name == 'article-illustrated':
        build('article.tex', 'article-illustrated.html', 'article-illustrated', sw('wb.title_illus', title=t))
        return illustrate('article-illustrated.html', 'article-illustrated.html')
    elif name == 'book':
        build('book.tex', 'book.html', 'book', f'{t}: the book')
        return split_book()
    elif name == 'questions': build('questions.tex', 'questions.html', 'questions', sw('wb.title_questions', title=t))
    elif name == 'answers': build('answers.tex', 'answers.html', 'answers', f'{t}: answers')
    elif name == 'method': build('METHOD.md', 'method.html', 'method', f'Method — {t}')
    elif name == 'made': build('HOW-IT-WAS-MADE.md', 'how-it-was-made.html', 'made', sw('wb.title_made', title=t))
    return None


if __name__ == '__main__':
    if '--beat-heads' in sys.argv: beat_heads(); sys.exit(0)
    ensure_svgs()
    jobs = ['book', 'note', 'letter', 'article']   # the book first: it is the longest
    if HOLO: jobs.append('article-illustrated')
    if not os.path.exists(root + '/paper/book.tex'): jobs.remove('book')
    if os.path.exists(root + '/paper/questions.tex'): jobs.append('questions')
    if os.path.exists(root + '/paper/answers.tex'): jobs.append('answers')
    if os.path.exists(root + '/METHOD.md'): jobs.append('method')
    if os.path.exists(root + '/HOW-IT-WAS-MADE.md'): jobs.append('made')
    # the pieces run side by side (WEBBOOK_WORKERS processes, 4 by default; 1 runs them one after another here)
    workers = int(os.environ.get('WEBBOOK_WORKERS', '4') or 1)
    if workers > 1:
        import concurrent.futures
        with concurrent.futures.ProcessPoolExecutor(max_workers=min(workers, len(jobs))) as ex:
            res = dict(zip(jobs, ex.map(_job, jobs)))
    else:
        res = {j: _job(j) for j in jobs}
    if 'book' in res:
        sb = res['book']
        print(f"book: {sb['pages']} pages in site/book/, {sb['anchors']} anchors in site/book/anchors.json")
    if HOLO: n_ill, n_all = res['article-illustrated']
    print('wrote site/: note.html, letter.html, article.html' + (f', article-illustrated.html ({n_ill} of {n_all} beats on the stage)' if HOLO else '') + (', book.html' if os.path.exists(root + '/paper/book.tex') else '')
          + (', questions.html' if os.path.exists(root + '/paper/questions.tex') else '')
          + (', answers.html' if os.path.exists(root + '/paper/answers.tex') else '')
          + (', method.html' if os.path.exists(root + '/METHOD.md') else ''))
