-- Pandoc filter for scripts/webbook.py. Marks and blanks arrive as links with
-- the url "#wbmk" and "#wbblank-N" (set by the preprocessor).
local live = {}
local function esc(s) return (s:gsub('&','&amp;'):gsub('<','&lt;'):gsub('>','&gt;')) end

do
  local dir = PANDOC_SCRIPT_FILE:match('^(.*)/[^/]*$') or '.'
  local f = io.open(dir .. '/webbook_live.json')
  if f then live = pandoc.json.decode(f:read('a'), false); f:close() end
  -- a live figure only where its page is in the tree (the holodeck is private until v0.2)
  for k, v in pairs(live) do
    local g = io.open(dir .. '/../' .. v)
    if g then g:close() else live[k] = nil end
  end
end

-- a mark inside a formula: plain gray text; inside \text{...} already, no second \text
function Math(el)
  local s, out, pos, changed = el.text, '', 1, false
  while true do
    local a, b, body = s:find('\\href{#wbmk}{([^}]*)}', pos)
    if not a then out = out .. s:sub(pos); break end
    local before = s:sub(1, a - 1)
    -- depth of text-mode groups: count braces opened after the last unclosed \text{
    local intext = false
    local d, stack = 0, {}
    for i = 1, #before do
      local c = before:sub(i, i)
      if c == '{' then
        local istext = before:sub(math.max(1, i - 5), i - 1):match('\\text$') ~= nil
        stack[#stack + 1] = istext
      elseif c == '}' then stack[#stack] = nil end
    end
    for _, v in ipairs(stack) do if v then intext = true end end
    local r = intext and ('[' .. body .. ']') or ('\\text{[' .. body .. ']}')   -- gray on the page (scripts/webbook.py, mathcolor)
    out = out .. s:sub(pos, a - 1) .. r
    pos = b + 1; changed = true
  end
  -- TeX that pandoc's MathML does not read, said the way it does: {\rm x} is \mathrm{x}, \overline\mathrm{x} braced,
  -- \tbinom and \dbinom are \binom
  out = out:gsub('{\\rm%s*([^{}]*)}', '\\mathrm{%1}'):gsub('\\overline\\mathrm(%b{})', '\\overline{\\mathrm%1}'):gsub('\\[td]binom', '\\binom')
  if out ~= s then el.text = out; changed = true end
  -- a citation inside a formula's text: the formula, then the words and the citation outside it (citeproc numbers it)
  local a, b, pre, key, post = el.text:find('\\text{([^{}]*)\\cite{([^}]+)}([^{}]*)}')
  if a then
    local res = pandoc.List()
    local before, after = el.text:sub(1, a - 1), el.text:sub(b + 1)
    if before:match('%S') then res:insert(pandoc.Math(el.mathtype, before)) end
    res:insert(pandoc.Space())
    if pre:match('%S') then res:insert(pandoc.Str((pre:gsub('~', ' '):gsub('^%s+', '')))) end
    res:insert(pandoc.Cite({ pandoc.Str('[@' .. key .. ']') }, { pandoc.Citation(key, 'NormalCitation') }))
    if post:match('%S') then res:insert(pandoc.Str(post)) end
    if after:match('%S') then
      if after:match('^[%s,.;:]+$') then res:insert(pandoc.Str((after:gsub('%s', '')))) else res:insert(pandoc.Math('InlineMath', after)) end
    end
    return res
  end
  if changed then return el end
end

function Link(el)
  if el.target == '#wbmk' then
    local s = pandoc.utils.stringify(el.content)
    local out = {}
    local pos = 1
    local body = ''
    while true do
      local a, b = s:find('%u%u?%u?%u?%-[NEW%-]*%d+', pos)  -- ONE-171, CRY-642, H-020, BOT-091 whole
      if not a then body = body .. esc(s:sub(pos)); break end
      body = body .. esc(s:sub(pos, a - 1))
      local id = s:sub(a, b)
      body = body .. '<a href="claims/' .. id .. '.html" title="claim ' .. id .. '">' .. id .. '</a>'
      pos = b + 1
    end
    local cls = s:match('^%s*(%a+)') or ''
    return pandoc.RawInline('html', '<span class="wbmk wbmk-' .. cls .. '">[' .. body .. ']</span>')
  end
  local n = el.target:match('^#wbblank%-(.*)$')
  if n then
    local t = el.content
    local out = {pandoc.RawInline('html', '<span class="wbblank"><span class="wbline"></span> <b>B&nbsp;' .. esc(n) .. '</b>')}
    if #t > 0 then out[#out+1] = pandoc.Str(': ') ; for _, x in ipairs(t) do out[#out+1] = x end end
    out[#out+1] = pandoc.RawInline('html', '</span>')
    return out
  end
end

function Figure(el)
  local img
  el:walk({Image = function(i) img = i end})
  local cap = pandoc.utils.blocks_to_inlines(el.caption.long)
  local name = img and img.src:match('([^/]+)%.%a+$')
  local html = '<figure class="wbfig"' .. (el.identifier ~= '' and (' id="' .. el.identifier .. '"') or '') .. '>'
  local blocks = {}
  if img then blocks[#blocks+1] = pandoc.RawBlock('html', html .. '<img src="' .. img.src .. '" alt="' .. esc(name or '') .. '" style="width:100%">') end
  blocks[#blocks+1] = pandoc.RawBlock('html', '<figcaption>')
  blocks[#blocks+1] = pandoc.Plain(cap)
  blocks[#blocks+1] = pandoc.RawBlock('html', '</figcaption>')
  if name and live[name] then
    local u = live[name]
    blocks[#blocks+1] = pandoc.RawBlock('html', '<div class="live"><iframe src="' .. u .. '" loading="lazy" title="live: ' .. esc(name) .. '" style="width:100%;height:560px;border:1px solid var(--line)"></iframe><div class="livecap">live: the same figure as a scene. <a href="' .. u .. '">open full scene</a></div></div>')
  end
  blocks[#blocks+1] = pandoc.RawBlock('html', '</figure>')
  return blocks
end

-- ---- structure (10 Dec): headings as in the PDF ----------------------------------------------
-- pandoc reads \part, \chapter, \section, \subsection, \paragraph as levels 1, 2, 3, 4, 6 in the book
-- (wbkind=book) and \section, \subsection, \paragraph as 1, 2, 4 elsewhere. Here: the page title is h1;
-- parts and chapters (book) or sections (papers) are h2, then h3, h4; numbers as LaTeX gives them
-- (chapters run on across parts); a \paragraph becomes a run-in bold head of its own paragraph;
-- and a table of contents is built for the sidebar.
local ROMAN = {'I','II','III','IV','V','VI','VII','VIII','IX','X'}

-- ---- stable ids (15 Dec) ----------------------------------------------------------------------------------
-- pandoc numbers a repeated heading through the whole page (what-is-open-6), so an edit early in the book moved every
-- later id, and a cited link silently landed in another section. The papers are read without pandoc's identifiers
-- (READ_LATEX in webbook.py); here a heading with a \label keeps it, and an unlabelled one gets the slug of its words
-- (pandoc's own rule) scoped by where it stands:
--   book:   a part or chapter its slug; a section <chapter>--<slug>; below a section <section>--<slug>
--   papers: a section its slug; below it <section>--<slug>
-- (a chapter by its key in registry/chapters.json), with -2, -3 for a repeat inside that one scope only. A heading
-- whose slug occurs once in the page also keeps the plain slug as an alias (an empty span at it), so the addresses
-- cited before stay where they were; when a second heading of the same words appears, the alias goes, and the URL
-- check fails loudly instead of the link moving. Checked by tools/test_webbook_ids.py.
local CHAPTER_KEYS = {}
do
  local dir = PANDOC_SCRIPT_FILE:match('^(.*)/[^/]*$') or '.'
  local f = io.open(dir .. '/../registry/chapters.json')
  if f then CHAPTER_KEYS = pandoc.json.decode(f:read('a'), false); f:close() end
end

local function slug(content)
  -- pandoc's own identifier for these words: a one-line Markdown heading read back;
  -- strip trailing parenthesized counts like " (33)" or " (38)." so count changes never move anchors,
  -- while keeping mathematical names like SU(5), SO(16), U(1), or cycles (5)(3)(2) intact
  local md = pandoc.write(pandoc.Pandoc({ pandoc.Header(1, content) }), 'markdown', { wrap_text = 'wrap-none' }):gsub('%s+$', '')
  md = md:gsub('%s+%((%d+)%)(%.?)$', '%2')
  local d = pandoc.read(md, 'markdown')
  local h = d.blocks[1]
  if h and h.t == 'Header' and h.identifier ~= '' then return h.identifier end
  return 'section'
end

local function stable_ids(doc, book)
  local top, slev = book and 2 or 0, book and 3 or 1   -- containers (parts, chapters) and the scoping section's level
  local heads, taken, count = {}, {}, {}
  doc:walk({ Header = function(h)
    local x = { level = h.level, label = h.identifier }
    if h.identifier == '' then x.base = slug(h.content); count[x.base] = (count[x.base] or 0) + 1
    else taken[h.identifier] = true end
    heads[#heads + 1] = x
  end })
  local outer, section, seen = nil, nil, {}
  for _, x in ipairs(heads) do
    local id = x.label
    if id == '' then
      local scope
      if x.level <= top then scope = nil elseif x.level == slev then scope = outer else scope = section or outer end
      local stem = (scope and (scope .. '--') or '') .. x.base
      local n = (seen[stem] or 0) + 1
      local cand = n == 1 and stem or (stem .. '-' .. n)
      while taken[cand] do n = n + 1; cand = stem .. '-' .. n end
      seen[stem] = n; taken[cand] = true; id = cand
      if count[x.base] == 1 and id ~= x.base and not taken[x.base] then x.alias = x.base; taken[x.base] = true end
    end
    x.id = id
    if x.level <= top then outer = CHAPTER_KEYS[id] or id; section = nil
    elseif x.level == slev then section = id end
  end
  local i = 0
  return doc:walk({ Header = function(h)
    i = i + 1
    local x = heads[i]
    h.identifier = x.id
    if x.alias then h.attributes['wbalias'] = x.alias end
    return h
  end })
end

local function alias_of(b)
  local a = b.attributes['wbalias']
  b.attributes['wbalias'] = nil
  return a
end

-- the alias of a heading that stays a heading: an empty span just before it
local function header_aliases(blocks)
  local out = pandoc.List()
  for _, b in ipairs(blocks) do
    if b.t == 'Header' then
      local a = alias_of(b)
      if a then out:insert(pandoc.RawBlock('html', '<span id="' .. a .. '" aria-hidden="true"></span>')) end
    elseif b.t == 'Div' then b.content = header_aliases(b.content) end
    out:insert(b)
  end
  return out
end

local SECIDS = {}   -- ids of real headings; a run-in head with the same id gets its own (\label on a section, \paragraph of the same words)
local function rid(id) if id ~= '' and SECIDS[id] then return id .. '-p' end return id end

local UNNUM = {}   -- run-in heads set with a star (\paragraph*): no number, as the summary of the note
local function runin(blocks, plevel)
  local out, i = pandoc.List(), 1
  while i <= #blocks do
    local b = blocks[i]
    if b.t == 'Header' and b.level >= plevel then
      local nxt = blocks[i + 1]
      local head = pandoc.Strong(b.content)
      if b.classes:includes('unnumbered') then UNNUM[rid(b.identifier)] = true end
      local ins = pandoc.List({ pandoc.Span({ head }, { id = rid(b.identifier), class = 'runin' }) })
      local a = alias_of(b)
      if a then ins:insert(1, pandoc.Span({}, { id = a, ['aria-hidden'] = 'true' })) end
      if nxt and nxt.t == 'Para' then
        ins:insert(pandoc.Space())
        nxt.content = ins .. nxt.content
        out:insert(nxt); i = i + 2
      else
        out:insert(pandoc.Para(ins)); i = i + 1
      end
    else
      if b.t == 'Div' then b.content = runin(b.content, plevel) end
      out:insert(b); i = i + 1
    end
  end
  return out
end

function Pandoc(doc)
  local book = pandoc.utils.stringify(doc.meta.wbkind or '') == 'book'
  local questions = pandoc.utils.stringify(doc.meta.wbkind or '') == 'questions'
  local plevel = book and 5 or 4
  if pandoc.utils.stringify(doc.meta.wbkind or '') ~= 'essay' then doc = stable_ids(doc, book) end
  doc:walk({ Header = function(h) if h.level < plevel and h.identifier ~= '' then SECIDS[h.identifier] = true end end })
  doc.blocks = runin(doc.blocks, plevel)
  local c = { part = 0, ch = 0, sec = 0, sub = 0 }
  local toc = {}
  local tocitems = {}
  for _, b in ipairs(doc.blocks) do
    if b.t == 'Header' then
      local un = (not questions) and b.classes:includes('unnumbered')
      local kind, num
      if book then
        if b.level == 1 then kind = 'part'; if not un then c.part = c.part + 1; num = 'Part ' .. (ROMAN[c.part] or c.part) end
        elseif b.level == 2 then kind = 'chapter'; if not un then c.ch = c.ch + 1; c.sec = 0; num = tostring(c.ch) end
        elseif b.level == 3 then kind = 'section'; if not un and c.ch > 0 then c.sec = c.sec + 1; c.sub = 0; num = c.ch .. '.' .. c.sec end
        else kind = 'sub'; if not un and c.ch > 0 then c.sub = c.sub + 1; num = c.ch .. '.' .. c.sec .. '.' .. c.sub end end
        b.level = ({ 2, 2, 3, 4 })[math.min(b.level, 4)]
      else
        if b.level == 1 then kind = 'section'; if not un then c.sec = c.sec + 1; c.sub = 0; num = tostring(c.sec) end
        else kind = 'sub'; if not un and c.sec > 0 then c.sub = c.sub + 1; num = c.sec .. '.' .. c.sub end end
        b.level = math.min(b.level + 1, 4)
      end
      b.classes:insert(kind)
      if num then b.content = pandoc.List({ pandoc.Span({ pandoc.Str(num) }, { class = 'num' }), pandoc.Space() }) .. b.content end
      local depth = book and ({ part = 1, chapter = 2, section = 3 })[kind] or ({ section = 1, sub = 2 })[kind]
      if depth and b.identifier ~= '' then
        local inner = pandoc.write(pandoc.Pandoc({ pandoc.Plain(b.content) }), 'html', { html_math_method = 'mathml' }):gsub('%s+$', '')
        toc[#toc + 1] = '<li class="t' .. depth .. ' k-' .. kind .. '"><a href="#' .. b.identifier .. '">' .. inner .. '</a></li>'
        tocitems[#tocitems + 1] = { kind = kind, link = '<a href="#' .. b.identifier .. '">' .. inner .. '</a>' }
      end
    end
  end
  -- a \ref that pandoc left inside a formula (it shows as ??? in MathJax): a link with the number
  local nums, fig = {}, 0
  for _, b in ipairs(doc.blocks) do
    if b.t == 'Header' and b.identifier ~= '' then
      local n = b.content[1]
      if n and n.t == 'Span' and n.classes:includes('num') then nums[b.identifier] = pandoc.utils.stringify(n) end
    end
  end
  doc:walk({ Block = function(x)
    if x.t == 'Figure' then fig = fig + 1; if x.identifier ~= '' then nums[x.identifier] = tostring(fig) end
    elseif x.t == 'RawBlock' and x.format == 'html' then
      for id in x.text:gmatch('<figure[^>]-id="([^"]+)"') do fig = fig + 1; nums[id] = tostring(fig) end
    end
  end })
  local function reflink(t)
    local id = t:match('^%s*\\ref{([^}]+)}%s*$')
    if id then return pandoc.Link({ pandoc.Str(nums[id] or id) }, '#' .. id) end
  end
  doc = doc:walk({ Math = function(m) return reflink(m.text) end,
                   RawInline = function(r) if r.format:match('latex') then return reflink(r.text) end end })
  -- a paper with (almost) no sections, such as the note: its run-in paragraph heads are the contents
  if not book and #toc < 3 then
    toc = {}
    local n = 0
    doc = doc:walk({ Span = function(sp)
      if sp.classes:includes('runin') and sp.identifier ~= '' then
        local un = UNNUM[sp.identifier]
        if not un then n = n + 1 end
        local c = sp.content
        if #c == 1 and c[1].t == 'Strong' then c = c[1].content end
        local inner = pandoc.write(pandoc.Pandoc({ pandoc.Plain(c) }), 'html', { html_math_method = 'mathml' }):gsub('%s+$', ''):gsub('%.$', '')
        if un then
          toc[#toc + 1] = '<li class="t1 k-section"><a href="#' .. sp.identifier .. '">' .. inner .. '</a></li>'
          return sp
        end
        local numspan = pandoc.Span({ pandoc.Str(tostring(n)) }, { class = 'num' })
        toc[#toc + 1] = '<li class="t1 k-section"><a href="#' .. sp.identifier .. '"><span class="num">' .. n .. '</span> ' .. inner .. '</a></li>'
        sp.content = pandoc.List({ numspan, pandoc.Space() }) .. sp.content
        return sp
      end
    end })
  end
  if book then
    -- parts and chapters always shown (the overview); a chapter's sections fold out under it
    local out, open = {}, false
    local function close() if open then out[#out + 1] = '</ul></details></li>'; open = false end end
    for _, it in ipairs(tocitems) do
      if it.kind == 'part' then close(); out[#out + 1] = '<li class="t1 k-part">' .. it.link .. '</li>'
      elseif it.kind == 'chapter' then close(); out[#out + 1] = '<li class="t2 k-chapter"><details class="wbch"><summary>' .. it.link .. '</summary><ul>'; open = true
      else out[#out + 1] = '<li class="t3 k-section">' .. it.link .. '</li>' end
    end
    close()
    toc = out
  end
  doc.meta.wbtoc = pandoc.RawBlock('html', '<ul>' .. table.concat(toc) .. '</ul>')
  doc.blocks = header_aliases(doc.blocks)
  return doc
end
