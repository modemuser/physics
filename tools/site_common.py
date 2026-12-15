#!/usr/bin/env python3
"""Shared constants, stylesheet, navigation bar, and redirect stub helpers for the generated web site."""
from __future__ import annotations

import html
import json
import os
import re
import subprocess

SITE_BASE_URL = "https://physics.misera.org"
LEGACY_BASE_URL = "https://modemuser.github.io/physics"
REPO_URL = "https://github.com/modemuser/physics"
SITE_TITLE = "Generating the Effective Theories of Physics from Counts and Reflections"
SITE_SUBTITLE = "From quarks to water: Einstein, Dirac, Schrödinger and Bell on one ladder"
MATHJAX_HEAD = (
    "<script>window.MathJax = { tex: { inlineMath: [['$', '$'], ['\\\\(', '\\\\)']] } };</script>\n"
    "<script id='MathJax-script' async src='https://cdn.jsdelivr.net/npm/mathjax@3/es5/tex-mml-chtml.js'></script>\n"
)

SITE_CSS_BODY = """\
@font-face {
  font-family: 'Latin Modern Roman';
  src: url('__FONT_PREFIX__lmroman10-regular.woff2') format('woff2');
  font-weight: 400;
  font-style: normal;
  font-display: swap;
}
@font-face {
  font-family: 'Latin Modern Roman';
  src: url('__FONT_PREFIX__lmroman10-italic.woff2') format('woff2');
  font-weight: 400;
  font-style: italic;
  font-display: swap;
}
@font-face {
  font-family: 'Latin Modern Roman';
  src: url('__FONT_PREFIX__lmroman10-bold.woff2') format('woff2');
  font-weight: 700;
  font-style: normal;
  font-display: swap;
}
@font-face {
  font-family: 'Latin Modern Roman';
  src: url('__FONT_PREFIX__lmroman10-bolditalic.woff2') format('woff2');
  font-weight: 700;
  font-style: italic;
  font-display: swap;
}
@font-face {
  font-family: 'Latin Modern Roman Caps';
  src: url('__FONT_PREFIX__lmromancaps10-regular.woff2') format('woff2');
  font-weight: 400;
  font-style: normal;
  font-display: swap;
}
@font-face {
  font-family: 'Latin Modern Mono';
  src: url('__FONT_PREFIX__lmmono10-regular.woff2') format('woff2');
  font-weight: 400;
  font-style: normal;
  font-display: swap;
}

/* Default / Theme B ("journal-light"): middle path — Latin Modern prose & headings, quiet sans UI */
:root,
:root[data-theme="light"],
:root[data-theme="journal-light"] {
  --bg: #fdfcfa;
  --fg: #18181b;
  --muted: #5c5e66;
  --line: #e4e2dc;
  --rule-heavy: #2c2d33;
  --rule-mid: #71737c;
  --panel: #f7f5f0;
  --lean: #166534;
  --acc: #1e4b82;
  --link: #1e4b82;
  --warn: #9a3412;
  --warnbg: transparent;
  --ok: #166534;
  --okbg: transparent;
  --comp: #1e4b82;
  --compbg: transparent;
  --put: #6b21a8;
  --putbg: transparent;
  --code: #f3f1eb;
  --statbg: transparent;
  --blank: #9a3412;
  --surface-hover: rgba(30, 75, 130, 0.045);
  --font-body: 'Latin Modern Roman', Georgia, "Times New Roman", serif;
  --font-head: 'Latin Modern Roman', Georgia, "Times New Roman", serif;
  --font-ui: ui-sans-serif, -apple-system, BlinkMacSystemFont, "Helvetica Neue", Arial, sans-serif;
  --font-caps: ui-sans-serif, -apple-system, BlinkMacSystemFont, "Helvetica Neue", Arial, sans-serif;
  --font-mono: 'Latin Modern Mono', ui-monospace, SFMono-Regular, Menlo, Consolas, monospace;
  --sn-bg: #fdfcfa;
  --sn-fg: #18181b;
  --sn-muted: #5c5e66;
  --sn-line: #e4e2dc;
  --sn-panel: #f7f5f0;
  --sn-acc: #1e4b82;
  --sn-link: #1e4b82;
}
@media (prefers-color-scheme: dark) {
  :root:not([data-theme]) {
    --bg: #141518;
    --fg: #e7e7e4;
    --muted: #989ba3;
    --line: #2b2d34;
    --rule-heavy: #d2d4da;
    --rule-mid: #7d818b;
    --panel: #1b1d22;
    --lean: #5fd39a;
    --acc: #7db0f2;
    --link: #7db0f2;
    --warn: #f0946d;
    --warnbg: transparent;
    --ok: #6ee7b7;
    --okbg: transparent;
    --comp: #93c5fd;
    --compbg: transparent;
    --put: #d8b4fe;
    --putbg: transparent;
    --code: #1f2127;
    --statbg: transparent;
    --blank: #f0946d;
    --surface-hover: rgba(125, 176, 242, 0.08);
    --sn-bg: #141518;
    --sn-fg: #e7e7e4;
    --sn-muted: #989ba3;
    --sn-line: #2b2d34;
    --sn-panel: #1b1d22;
    --sn-acc: #7db0f2;
    --sn-link: #7db0f2;
  }
}
:root[data-theme="dark"],
:root[data-theme="journal-dark"] {
  --bg: #141518;
  --fg: #e7e7e4;
  --muted: #989ba3;
  --line: #2b2d34;
  --rule-heavy: #d2d4da;
  --rule-mid: #7d818b;
  --panel: #1b1d22;
  --lean: #5fd39a;
  --acc: #7db0f2;
  --link: #7db0f2;
  --warn: #f0946d;
  --warnbg: transparent;
  --ok: #6ee7b7;
  --okbg: transparent;
  --comp: #93c5fd;
  --compbg: transparent;
  --put: #d8b4fe;
  --putbg: transparent;
  --code: #1f2127;
  --statbg: transparent;
  --blank: #f0946d;
  --surface-hover: rgba(125, 176, 242, 0.08);
  --font-body: 'Latin Modern Roman', Georgia, "Times New Roman", serif;
  --font-head: 'Latin Modern Roman', Georgia, "Times New Roman", serif;
  --font-ui: ui-sans-serif, -apple-system, BlinkMacSystemFont, "Helvetica Neue", Arial, sans-serif;
  --font-caps: ui-sans-serif, -apple-system, BlinkMacSystemFont, "Helvetica Neue", Arial, sans-serif;
  --font-mono: 'Latin Modern Mono', ui-monospace, SFMono-Regular, Menlo, Consolas, monospace;
  --sn-bg: #141518;
  --sn-fg: #e7e7e4;
  --sn-muted: #989ba3;
  --sn-line: #2b2d34;
  --sn-panel: #1b1d22;
  --sn-acc: #7db0f2;
  --sn-link: #7db0f2;
}

/* Theme A ("paper"): LaTeX article look — white page, Latin Modern throughout, booktabs, small caps */
:root[data-theme="paper-light"] {
  --bg: #ffffff;
  --fg: #111111;
  --muted: #555555;
  --line: #d4d4d4;
  --rule-heavy: #111111;
  --rule-mid: #555555;
  --panel: transparent;
  --lean: #166534;
  --acc: #1a3b7a;
  --link: #1a3b7a;
  --warn: #9a3412;
  --warnbg: transparent;
  --ok: #166534;
  --okbg: transparent;
  --comp: #1a3b7a;
  --compbg: transparent;
  --put: #6b21a8;
  --putbg: transparent;
  --code: transparent;
  --statbg: transparent;
  --blank: #9a3412;
  --surface-hover: #f7f7f7;
  --font-body: 'Latin Modern Roman', Georgia, "Times New Roman", serif;
  --font-head: 'Latin Modern Roman', Georgia, "Times New Roman", serif;
  --font-ui: 'Latin Modern Roman', Georgia, "Times New Roman", serif;
  --font-caps: 'Latin Modern Roman Caps', 'Latin Modern Roman', Georgia, serif;
  --font-mono: 'Latin Modern Mono', ui-monospace, SFMono-Regular, Menlo, Consolas, monospace;
  --sn-bg: #ffffff;
  --sn-fg: #111111;
  --sn-muted: #555555;
  --sn-line: #d4d4d4;
  --sn-panel: transparent;
  --sn-acc: #1a3b7a;
  --sn-link: #1a3b7a;
}
:root[data-theme="paper-dark"] {
  --bg: #121316;
  --fg: #e6e6e3;
  --muted: #9b9b96;
  --line: #34363c;
  --rule-heavy: #d6d6d2;
  --rule-mid: #808288;
  --panel: transparent;
  --lean: #6ee7b7;
  --acc: #8bb4f8;
  --link: #8bb4f8;
  --warn: #f0946d;
  --warnbg: transparent;
  --ok: #6ee7b7;
  --okbg: transparent;
  --comp: #93c5fd;
  --compbg: transparent;
  --put: #d8b4fe;
  --putbg: transparent;
  --code: transparent;
  --statbg: transparent;
  --blank: #f0946d;
  --surface-hover: #1b1d22;
  --font-body: 'Latin Modern Roman', Georgia, "Times New Roman", serif;
  --font-head: 'Latin Modern Roman', Georgia, "Times New Roman", serif;
  --font-ui: 'Latin Modern Roman', Georgia, "Times New Roman", serif;
  --font-caps: 'Latin Modern Roman Caps', 'Latin Modern Roman', Georgia, serif;
  --font-mono: 'Latin Modern Mono', ui-monospace, SFMono-Regular, Menlo, Consolas, monospace;
  --sn-bg: #121316;
  --sn-fg: #e6e6e3;
  --sn-muted: #9b9b96;
  --sn-line: #34363c;
  --sn-panel: transparent;
  --sn-acc: #8bb4f8;
  --sn-link: #8bb4f8;
}

/* Theme C ("refined"): current warm parchment look minus tiles and pills, with Latin Modern headings */
:root[data-theme="refined-light"] {
  --bg: #fbfaf7;
  --fg: #1c1b19;
  --muted: #6b675f;
  --line: #dcd8cf;
  --rule-heavy: #6b675f;
  --rule-mid: #9a9488;
  --panel: #f5f2eb;
  --lean: #1f7a4d;
  --acc: #7a4b1f;
  --link: #8f4f12;
  --warn: #9a3412;
  --warnbg: transparent;
  --ok: #166534;
  --okbg: transparent;
  --comp: #1e3a8a;
  --compbg: transparent;
  --put: #6b21a8;
  --putbg: transparent;
  --code: #f0ede5;
  --statbg: transparent;
  --blank: #a03c14;
  --surface-hover: rgba(143, 79, 18, 0.06);
  --font-body: Georgia, "Iowan Old Style", "Times New Roman", serif;
  --font-head: 'Latin Modern Roman', Georgia, "Times New Roman", serif;
  --font-ui: -apple-system, BlinkMacSystemFont, "Helvetica Neue", Arial, sans-serif;
  --font-caps: -apple-system, BlinkMacSystemFont, "Helvetica Neue", Arial, sans-serif;
  --font-mono: ui-monospace, SFMono-Regular, Menlo, Consolas, monospace;
  --sn-bg: #fbfaf7;
  --sn-fg: #1c1b19;
  --sn-muted: #6b675f;
  --sn-line: #dcd8cf;
  --sn-panel: #f3f0e9;
  --sn-acc: #7a4b1f;
  --sn-link: #8f4f12;
}
:root[data-theme="refined-dark"] {
  --bg: #16161a;
  --fg: #e8e6e1;
  --muted: #9a968d;
  --line: #33333b;
  --rule-heavy: #9a968d;
  --rule-mid: #63636e;
  --panel: #1e1e24;
  --lean: #5fd39a;
  --acc: #e0a66b;
  --link: #e6ad72;
  --warn: #f0946d;
  --warnbg: transparent;
  --ok: #6ee7b7;
  --okbg: transparent;
  --comp: #93c5fd;
  --compbg: transparent;
  --put: #d8b4fe;
  --putbg: transparent;
  --code: #23232b;
  --statbg: transparent;
  --blank: #e3876a;
  --surface-hover: rgba(230, 173, 114, 0.09);
  --font-body: Georgia, "Iowan Old Style", "Times New Roman", serif;
  --font-head: 'Latin Modern Roman', Georgia, "Times New Roman", serif;
  --font-ui: -apple-system, BlinkMacSystemFont, "Helvetica Neue", Arial, sans-serif;
  --font-caps: -apple-system, BlinkMacSystemFont, "Helvetica Neue", Arial, sans-serif;
  --font-mono: ui-monospace, SFMono-Regular, Menlo, Consolas, monospace;
  --sn-bg: #16161a;
  --sn-fg: #e8e6e1;
  --sn-muted: #9a968d;
  --sn-line: #33333b;
  --sn-panel: #1e1e24;
  --sn-acc: #e0a66b;
  --sn-link: #e6ad72;
}

* { box-sizing: border-box; }
html { scroll-behavior: smooth; }
body {
  margin: 0;
  background: var(--bg);
  color: var(--fg);
  font: 17px/1.62 var(--font-body);
  -webkit-font-smoothing: antialiased;
}
h1, h2, h3, h4 { font-family: var(--font-head); }
a, a:visited { color: var(--link); text-decoration: none; }
a:hover { text-decoration: underline; }
a:focus-visible, button:focus-visible, summary:focus-visible {
  outline: 2px solid var(--link);
  outline-offset: 2px;
}
code, pre {
  font: 13.5px/1.45 var(--font-mono);
}
code {
  background: var(--code);
  padding: 0.06rem 0.25rem;
  border-radius: 3px;
}
pre {
  background: var(--code);
  padding: 0.75rem 0.95rem;
  border-radius: 4px;
  border-top: 1px solid var(--line);
  border-bottom: 1px solid var(--line);
  overflow-x: auto;
}
.site-wrap, main {
  max-width: 68rem;
  margin: 0 auto;
  padding: 0 1.35rem 5rem;
}
.site-narrow, main {
  max-width: 54rem;
}
.hero {
  padding: 0.9rem 0 1.4rem;
  border-bottom: 1px solid var(--line);
  margin-bottom: 1.8rem;
}
.hero h1 {
  font-size: 2.15rem;
  line-height: 1.18;
  margin: 0.2rem 0 0.55rem;
  letter-spacing: -0.01em;
  font-weight: 700;
}
.hero .lead {
  font-size: 1.12rem;
  margin: 0.45rem 0 0.7rem;
  max-width: 52rem;
}
.meta-line {
  font: 13.5px/1.5 var(--font-ui);
  color: var(--muted);
}
p.meta-line { margin: 0.5rem 0; }
.home-lead {
  font-size: 1.03rem;
  line-height: 1.62;
  max-width: 56rem;
  margin: 0.7rem 0 0.9rem;
}
.quick-links {
  font: 13.5px/1.55 var(--font-ui);
  color: var(--muted);
  display: flex;
  flex-wrap: wrap;
  gap: 0.25rem 0.65rem;
  margin-top: 0.55rem;
}
.sec-note {
  font: 14.5px/1.55 var(--font-body);
  color: var(--muted);
  margin: 0.25rem 0 1rem;
}

/* Doors and panels: hairline separated, no heavy tinted card fills */
.doors {
  display: grid;
  grid-template-columns: repeat(auto-fit, minmax(15.5rem, 1fr));
  gap: 1.25rem 1.8rem;
  margin: 1.2rem 0 2rem;
}
.doors-five { grid-template-columns: 1fr; }
@media (min-width: 46rem) {
  .doors-five { grid-template-columns: repeat(6, minmax(0, 1fr)); }
  .doors-five > .door:nth-child(-n+3) { grid-column: span 2; }
  .doors-five > .door:nth-child(n+4) { grid-column: span 3; }
}
.door {
  display: flex;
  flex-direction: column;
  background: transparent;
  border-top: 1px solid var(--line);
  border-left: 3px solid var(--line);
  padding: 0.75rem 0 0.6rem 0.95rem;
}
.door h2 {
  font: 700 1.08rem/1.3 var(--font-head);
  margin: 0 0 0.35rem;
}
.door p { margin: 0 0 0.65rem; font-size: 0.95rem; }
.door .links {
  margin-top: auto;
  font: 13px/1.5 var(--font-ui);
  display: flex;
  flex-wrap: wrap;
  gap: 0.35rem 0.75rem;
}
.panel {
  background: transparent;
  border-top: 1px solid var(--line);
  border-bottom: 1px solid var(--line);
  padding: 0.85rem 0;
  margin: 1rem 0;
}

/* Summary figures band (replaces KPI tiles visually across all 3 themes) */
.kpis {
  display: grid;
  grid-template-columns: repeat(auto-fit, minmax(10.5rem, 1fr));
  gap: 0.85rem 1.4rem;
  border-top: 1px solid var(--line);
  border-bottom: 1px solid var(--line);
  padding: 0.75rem 0;
  margin: 1rem 0 1.6rem;
}
.kpi {
  background: transparent;
  border: 0;
  border-radius: 0;
  padding: 0;
}
.kpi .label {
  font: 600 11px/1.3 var(--font-caps);
  text-transform: uppercase;
  letter-spacing: 0.06em;
  color: var(--muted);
}
.kpi .val {
  font: 700 1.45rem/1.25 var(--font-head);
  font-variant-numeric: tabular-nums;
  margin: 0.2rem 0 0.1rem;
}
.kpi .sub {
  font: 12.5px/1.4 var(--font-ui);
  color: var(--muted);
}

/* Badges and statuses: meaning colour without pill fills */
.badge, .status {
  display: inline-flex;
  align-items: center;
  gap: 0.38rem;
  font: 600 12px/1.25 var(--font-ui);
  padding: 0;
  border: 0;
  border-radius: 0;
  background: transparent;
  color: var(--muted);
  white-space: nowrap;
}
.badge::before, .status::before {
  content: '';
  width: 6.5px;
  height: 6.5px;
  border-radius: 50%;
  background: currentColor;
  flex: none;
}
.badge-ok, .s-proven { color: var(--ok); }
.badge-warn, .s-open, .s-failed, .s-withdrawn { color: var(--warn); }
.badge-lean { color: var(--lean); }
.s-computed { color: var(--comp); }
.s-put-in, .s-adopted { color: var(--put); }

/* Booktabs-inspired data tables */
table.data, table.idx {
  width: 100%;
  border-collapse: collapse;
  margin: 0.9rem 0 1.5rem;
  border-top: 1.5px solid var(--rule-heavy);
  border-bottom: 1.5px solid var(--rule-heavy);
  font: 14.5px/1.45 var(--font-ui);
}
table.data th, table.data td, table.idx td {
  text-align: left;
  padding: 0.44rem 0.65rem;
  border-bottom: 1px solid var(--line);
  vertical-align: top;
}
table.data tbody tr:last-child td, table.idx tr:last-child td { border-bottom: none; }
table.data thead th {
  font: 600 12px/1.35 var(--font-caps);
  text-transform: uppercase;
  letter-spacing: 0.04em;
  color: var(--muted);
  border-bottom: 1px solid var(--rule-mid);
}
table.data td.num, table.data th.num {
  text-align: right;
  font-variant-numeric: tabular-nums;
}
table.idx td.id { white-space: nowrap; width: 6.5rem; font-variant-numeric: tabular-nums; }
table.idx td.st { white-space: nowrap; width: 8.5rem; }

/* Charts and sheets */
.chart-box {
  background: transparent;
  border-top: 1px solid var(--line);
  border-bottom: 1px solid var(--line);
  padding: 0.9rem 0;
  margin: 1.1rem 0 1.5rem;
  overflow-x: auto;
}
.chart-box svg, .chart-box canvas { max-width: 100%; display: block; }
.tooltip {
  font: 13px/1.45 var(--font-ui);
  margin-top: 0.5rem;
  min-height: 1.4em;
  color: var(--muted);
}
.sheet-scroll {
  overflow-x: auto;
  border: 1px solid var(--line);
  background: var(--bg);
}
table.sheet {
  border-collapse: collapse;
  font-size: 13px;
  line-height: 1.38;
  min-width: 100%;
}
table.sheet th, table.sheet td {
  border: 1px solid var(--line);
  padding: 0.35rem 0.48rem;
  vertical-align: top;
  min-width: 8.5rem;
}
table.sheet th.rowhead, table.sheet td.rowhead {
  font-weight: 600;
  background: var(--panel);
  min-width: 9rem;
  position: sticky;
  left: 0;
  z-index: 1;
}
table.sheet tr.band th {
  background: var(--panel);
  color: var(--muted);
  font: italic 600 12px/1.3 var(--font-ui);
  text-align: left;
}
table.sheet td.open { background: color-mix(in srgb, var(--line) 42%, transparent); }
table.sheet td.na { color: var(--muted); text-align: center; }
table.sheet .consts { display: block; margin-top: 0.25rem; color: var(--link); font-size: 12px; }
table.sheet .src { display: block; margin-top: 0.25rem; color: var(--muted); font: 11px/1.3 var(--font-ui); }
.anchor-alias { display: block; position: relative; top: -1rem; visibility: hidden; height: 0; }

/* Homepage entries */
.cards {
  display: grid;
  grid-template-columns: repeat(auto-fill, minmax(22rem, 1fr));
  gap: 1.25rem 2rem;
  margin: 0.9rem 0 2.2rem;
}
.card {
  display: flex;
  flex-direction: column;
  gap: 0.38rem;
  background: transparent;
  border: 0;
  border-top: 1px solid var(--line);
  border-left: 3px solid var(--line);
  border-radius: 0;
  padding: 0.75rem 0 0.35rem 0.9rem;
  min-width: 0;
  max-width: 100%;
  overflow: hidden;
}
.card:has(.badge-lean) { border-left-color: var(--lean); }
.card:has(.badge-ok) { border-left-color: var(--ok); }
.card-miss { border-left-color: var(--warn); }
.card-head {
  display: flex;
  flex-wrap: wrap;
  align-items: center;
  gap: 0.3rem 0.65rem;
}
.card-id {
  font: 600 12px/1.2 var(--font-ui);
  color: var(--muted);
  font-variant-numeric: tabular-nums;
}
.card-claim {
  font: 700 1.04rem/1.36 var(--font-head);
  margin: 0;
}
.card-formula {
  font-size: 0.95rem;
  min-width: 0;
  max-width: 100%;
  overflow-x: auto;
  overflow-y: hidden;
  padding: 0.1rem 0;
}
.card-formula mjx-container {
  max-width: 100%;
  overflow-x: auto;
  overflow-y: hidden;
  vertical-align: middle;
}
.card-metric {
  font: 600 13.5px/1.45 var(--font-ui);
  color: var(--fg);
  margin: 0;
  font-variant-numeric: tabular-nums;
}
.card-doc {
  font: 13.5px/1.5 var(--font-body);
  color: var(--muted);
  margin: 0;
}
.card-links {
  margin-top: auto;
  padding-top: 0.35rem;
  font: 12.5px/1.5 var(--font-ui);
  display: flex;
  flex-wrap: wrap;
  gap: 0.25rem 0.75rem;
  color: var(--muted);
}
.method-strip {
  display: grid;
  grid-template-columns: repeat(auto-fit, minmax(15rem, 1fr));
  gap: 1rem 1.6rem;
  margin: 0.9rem 0 1.1rem;
}
.method-item {
  background: transparent;
  border-top: 1px solid var(--line);
  border-left: 3px solid var(--line);
  padding: 0.65rem 0 0.3rem 0.85rem;
  font: 14px/1.5 var(--font-ui);
  min-width: 0;
}
.method-item h3 {
  font: 700 14.5px/1.3 var(--font-head);
  margin: 0 0 0.25rem;
}
.method-item p { margin: 0; color: var(--muted); font-size: 13.5px; }
.counts-foot {
  margin-top: 2.2rem;
  padding: 0.8rem 0 0.8rem 1rem;
  background: transparent;
  border-top: 1px solid var(--line);
  border-bottom: 1px solid var(--line);
  border-left: 3px solid var(--line);
  font: 13.5px/1.55 var(--font-ui);
  color: var(--muted);
  overflow-wrap: anywhere;
}
.counts-foot strong { color: var(--fg); }
.card-claim, .card-metric, .card-doc, .card-links, .card-links a, .card-links code, .home-lead {
  overflow-wrap: anywhere;
}

/* PDG status page */
.devbar {
  display: inline-block;
  width: 7rem;
  height: 3px;
  background: var(--line);
  vertical-align: middle;
  margin-right: 0.45rem;
  overflow: hidden;
}
.devbar > span { display: block; height: 100%; background: var(--acc); }
.devbar-none { opacity: 0.35; }
.ov { display: grid; gap: 0.1rem; margin: 0.7rem 0 1.6rem; }
.ov-row {
  display: grid;
  grid-template-columns: minmax(10rem, 1fr) 7.5rem 7rem;
  align-items: center;
  gap: 0.6rem;
  padding: 0.26rem 0.45rem;
  border-bottom: 1px solid color-mix(in srgb, var(--line) 55%, transparent);
  text-decoration: none;
  color: inherit;
  font: 14.5px/1.4 var(--font-body);
}
.ov-row:hover { background: var(--surface-hover); text-decoration: none; }
.ov-off .devbar > span { background: var(--warn); }
.ov-val { font-variant-numeric: tabular-nums; text-align: right; font-family: var(--font-ui); font-size: 13.5px; }
.pdg-rows { display: grid; gap: 0.9rem; margin-bottom: 1.8rem; }
.pdg-row {
  border-top: 1px solid var(--line);
  border-left: 3px solid var(--ok);
  padding: 0.8rem 0 0.4rem 1rem;
}
.pdg-row-off { border-left-color: var(--warn); }
.pdg-head { display: flex; justify-content: space-between; gap: 1rem; align-items: baseline; flex-wrap: wrap; }
.pdg-name { font: 700 1.05rem/1.35 var(--font-head); }
.pdg-nums {
  display: grid;
  grid-template-columns: repeat(auto-fit, minmax(12rem, 1fr));
  gap: 0.45rem 1.2rem;
  margin: 0.5rem 0;
  font-variant-numeric: tabular-nums;
  font-family: var(--font-ui);
  font-size: 14px;
}
.pdg-row .lbl {
  display: block;
  font: 600 11px/1.3 var(--font-caps);
  text-transform: uppercase;
  letter-spacing: 0.05em;
  color: var(--muted);
}
.pdg-law { overflow-x: auto; padding: 0.2rem 0; }
.pdg-off { font: 14px/1.5 var(--font-body); margin: 0.35rem 0; color: var(--warn); }
.pdg-test { font: 13px/1.5 var(--font-ui); color: var(--muted); }
.pdg-test .lbl { display: inline; margin-right: 0.5rem; }

/* Claim pages */
main h1 { font-size: 1.55rem; line-height: 1.3; margin: 1.4rem 0 0.6rem; font-weight: 700; }
main h1 .id { font: 600 0.95rem var(--font-ui); display: block; color: var(--muted); margin-bottom: 0.2rem; letter-spacing: 0.03em; }
main h2 { font: 700 1.15rem/1.3 var(--font-head); margin: 2rem 0 0.55rem; padding-bottom: 0.25rem; border-bottom: 1px solid var(--line); }
main h3 { font: 700 1rem/1.3 var(--font-head); margin: 1.5rem 0 0.4rem; color: var(--muted); }
dl.facts { display: grid; grid-template-columns: 9.5rem 1fr; gap: 0.3rem 1rem; margin: 1rem 0; font: 14px/1.5 var(--font-ui); }
dl.facts dt { color: var(--muted); font-family: var(--font-caps); }
dl.facts dd { margin: 0; }
p.notshown { border-left: 3px solid var(--line); padding-left: 0.85rem; color: var(--fg); }
.warn { background: var(--warnbg); border-left: 3px solid var(--warn); padding: 0.45rem 0.85rem; margin: 1rem 0; }
.cite-box { background: transparent; border-left: 3px solid var(--link); padding: 0.45rem 0.85rem; margin: 1rem 0; }
ul.plain { padding-left: 1.15rem; }
ul.plain li { margin: 0.28rem 0; }
.mute { color: var(--muted); }
.flag { color: var(--warn); font: 600 13px var(--font-ui); }

/* Theme B sticky navigation */
header.sitebar { position: sticky; top: 0; backdrop-filter: blur(8px); }
header.sitebar.fixed { position: fixed; }

/* Theme A ("paper") overrides */
:root[data-theme^="paper-"] .site-wrap,
:root[data-theme^="paper-"] main {
  max-width: 52rem;
}
:root[data-theme^="paper-"] header.sitebar {
  position: relative;
  backdrop-filter: none;
}
:root[data-theme^="paper-"] .site-wrap,
:root[data-theme^="paper-"] main,
:root[data-theme^="paper-"] article.wb {
  counter-reset: sec;
}
:root[data-theme^="paper-"] .site-wrap h2:not(.part):not(.chapter):not(:has(> .num)),
:root[data-theme^="paper-"] main h2:not(:has(> .num)),
:root[data-theme^="paper-"] article.wb h2:not(.part):not(.chapter):not(:has(> .num)) {
  counter-increment: sec;
  counter-reset: subsec;
}
:root[data-theme^="paper-"] .site-wrap > section > h2:not(:has(> .num))::before,
:root[data-theme^="paper-"] .site-wrap > h2:not(:has(> .num))::before,
:root[data-theme^="paper-"] main > h2:not(:has(> .num))::before,
:root[data-theme^="paper-"] article.wb h2:not(.part):not(.chapter):not(:has(> .num))::before {
  content: counter(sec) ".\\00a0\\00a0";
  color: var(--muted);
  font-weight: 400;
}
:root[data-theme^="paper-"] .site-wrap > section > h3:not(:has(> .num)),
:root[data-theme^="paper-"] .site-wrap > h3:not(:has(> .num)),
:root[data-theme^="paper-"] main > h3:not(:has(> .num)),
:root[data-theme^="paper-"] article.wb h3:not(:has(> .num)) {
  counter-increment: subsec;
}
:root[data-theme^="paper-"] .site-wrap > section > h3:not(:has(> .num))::before,
:root[data-theme^="paper-"] .site-wrap > h3:not(:has(> .num))::before,
:root[data-theme^="paper-"] main > h3:not(:has(> .num))::before,
:root[data-theme^="paper-"] article.wb h3:not(:has(> .num))::before {
  content: counter(sec) "." counter(subsec) "\\00a0\\00a0";
  color: var(--muted);
  font-weight: 400;
}
:root[data-theme^="paper-"] .door,
:root[data-theme^="paper-"] .method-item,
:root[data-theme^="paper-"] .counts-foot,
:root[data-theme^="paper-"] .card,
:root[data-theme^="paper-"] .pdg-row,
:root[data-theme^="paper-"] pre,
:root[data-theme^="paper-"] code {
  border-radius: 0;
  background: transparent;
}
:root[data-theme^="paper-"] code { padding: 0; }
:root[data-theme^="paper-"] .cards {
  display: flex;
  flex-direction: column;
  gap: 0;
  border-top: 1px solid var(--line);
}
:root[data-theme^="paper-"] .card {
  border-top: 0;
  border-left: 0;
  border-bottom: 1px solid var(--line);
  padding: 0.75rem 0;
}
:root[data-theme^="paper-"] .card-miss,
:root[data-theme^="paper-"] .pdg-row-off {
  border-left: 2px solid var(--warn);
  padding-left: 0.85rem;
}
:root[data-theme^="paper-"] .pdg-row {
  border-left: 0;
  border-top: 0;
  border-bottom: 1px solid var(--line);
  padding: 0.75rem 0;
}
:root[data-theme^="paper-"] .pdg-row.pdg-row-off {
  border-left: 2px solid var(--warn);
  padding-left: 0.85rem;
}
:root[data-theme^="paper-"] .door {
  border-left: 0;
  border-top: 1px solid var(--rule-mid);
  padding: 0.75rem 0;
}
:root[data-theme^="paper-"] .badge,
:root[data-theme^="paper-"] .status {
  font-family: var(--font-caps);
  font-variant-caps: small-caps;
  font-weight: 400;
  letter-spacing: 0.04em;
  border-bottom: 1px solid currentColor;
  padding-bottom: 1px;
}
:root[data-theme^="paper-"] .badge::before,
:root[data-theme^="paper-"] .status::before {
  display: none;
}
:root[data-theme^="paper-"] .kpi .label,
:root[data-theme^="paper-"] .pdg-row .lbl,
:root[data-theme^="paper-"] dl.facts dt,
:root[data-theme^="paper-"] table.data thead th,
:root[data-theme^="paper-"] .card-id {
  font-family: var(--font-caps);
  font-variant-caps: small-caps;
  text-transform: none;
  font-weight: 400;
  font-size: 13px;
  letter-spacing: 0.03em;
}
:root[data-theme^="paper-"] .kpis {
  border-top: 1.5px solid var(--rule-heavy);
  border-bottom: 1.5px solid var(--rule-heavy);
}
:root[data-theme^="paper-"] .devbar { height: 1.5px; border-radius: 0; }
:root[data-theme^="paper-"] .devbar > span { background: var(--fg); }
:root[data-theme^="paper-"] .ov-off .devbar > span { background: var(--warn); }
:root[data-theme^="paper-"] .sitenav .wbtheme {
  border-radius: 0;
  background: transparent;
  font-family: var(--font-caps);
  font-variant-caps: small-caps;
}

/* Theme C ("refined") overrides: warm parchment minus tiles and pills */
:root[data-theme^="refined-"] header.sitebar {
  position: relative;
  backdrop-filter: none;
}
:root[data-theme^="refined-"] .badge,
:root[data-theme^="refined-"] .status {
  border-bottom: 1.5px solid currentColor;
  padding-bottom: 1px;
}
:root[data-theme^="refined-"] .badge::before,
:root[data-theme^="refined-"] .status::before {
  display: none;
}
:root[data-theme^="refined-"] .card {
  border-left: 0;
  padding: 0.75rem 0;
}
:root[data-theme^="refined-"] .card-miss {
  border-left: 3px solid var(--warn);
  padding-left: 0.85rem;
}
:root[data-theme^="refined-"] .pdg-row {
  border-left: 0;
  padding: 0.75rem 0;
}
:root[data-theme^="refined-"] .pdg-row-off {
  border-left: 3px solid var(--warn);
  padding-left: 0.85rem;
}

@media (max-width: 640px) {
  .site-wrap, main { padding: 0 0.85rem 3.5rem; }
  .hero h1 { font-size: 1.55rem; }
  .cards { grid-template-columns: minmax(0, 1fr); gap: 0.85rem; }
  .method-strip { grid-template-columns: minmax(0, 1fr); }
  .card { padding: 0.7rem 0 0.4rem 0.75rem; }
  .badge { white-space: normal; }
  dl.facts { grid-template-columns: 1fr; gap: 0.15rem; }
  .ov-row { grid-template-columns: 1fr 5rem; }
  .ov-row .ov-val { grid-column: 1 / 3; text-align: left; color: var(--muted); }
}
footer.site-foot, main footer {
  margin-top: 2.5rem;
  padding-top: 0.9rem;
  border-top: 1px solid var(--line);
  font: 13px/1.45 var(--font-ui);
  color: var(--muted);
}
"""


# The one site menu (14 Dec: "the menu kind of jumps all over the place"): every page of the site carries this bar,
# made by site_nav(), with the same items in the same order, at the top of the page, full width, one fixed height
# (it never wraps: on a narrow screen it scrolls sideways). Its colours are its own (--sn-*), following the site's
# theme (data-theme on <html>, else the system's), so it looks the same on pages whose own palettes differ.
# A page's own sub-links go in a line of class "subnav" under the page's title, never in a second bar.
SITE_NAV_HEIGHT_PX = 44
SITE_NAV_CSS = """\
:root {
  --sn-bg: #fdfcfa; --sn-fg: #18181b; --sn-muted: #5c5e66; --sn-line: #e4e2dc; --sn-panel: #f7f5f0; --sn-acc: #1e4b82;
  --sn-link: #1e4b82; --sn-h: %(h)dpx;
}
@media (prefers-color-scheme: dark) {
  :root:not([data-theme]) {
    --sn-bg: #141518; --sn-fg: #e7e7e4; --sn-muted: #989ba3; --sn-line: #2b2d34; --sn-panel: #1b1d22; --sn-acc: #7db0f2;
    --sn-link: #7db0f2;
  }
}
:root[data-theme="dark"], :root[data-theme="journal-dark"] {
  --sn-bg: #141518; --sn-fg: #e7e7e4; --sn-muted: #989ba3; --sn-line: #2b2d34; --sn-panel: #1b1d22; --sn-acc: #7db0f2;
  --sn-link: #7db0f2;
}
:root[data-theme="paper-light"] {
  --sn-bg: #ffffff; --sn-fg: #111111; --sn-muted: #555555; --sn-line: #d4d4d4; --sn-panel: transparent; --sn-acc: #1a3b7a;
  --sn-link: #1a3b7a;
}
:root[data-theme="paper-dark"] {
  --sn-bg: #121316; --sn-fg: #e6e6e3; --sn-muted: #9b9b96; --sn-line: #34363c; --sn-panel: transparent; --sn-acc: #8bb4f8;
  --sn-link: #8bb4f8;
}
:root[data-theme="refined-light"] {
  --sn-bg: #fbfaf7; --sn-fg: #1c1b19; --sn-muted: #6b675f; --sn-line: #dcd8cf; --sn-panel: #f3f0e9; --sn-acc: #7a4b1f;
  --sn-link: #8f4f12;
}
:root[data-theme="refined-dark"] {
  --sn-bg: #16161a; --sn-fg: #e8e6e1; --sn-muted: #9a968d; --sn-line: #33333b; --sn-panel: #1e1e24; --sn-acc: #e0a66b;
  --sn-link: #e6ad72;
}
header.sitebar {
  box-sizing: border-box;
  display: block;
  position: relative;
  z-index: 40;
  margin: 0;
  padding: 0;
  height: var(--sn-h);
  background: var(--sn-bg);
  border-bottom: 1px solid var(--sn-line);
}
header.sitebar.fixed { position: fixed; top: 0; left: 0; right: 0; }
.sitenav {
  box-sizing: border-box;
  max-width: 1152px;   /* px, not rem: some pages set their own root size; = 72rem of the site pages */
  height: calc(var(--sn-h) - 1px);
  margin: 0 auto;
  padding: 0 19.2px;
  display: flex;
  flex-wrap: nowrap;
  align-items: center;
  gap: 0 16px;
  overflow-x: auto;
  overflow-y: hidden;
  white-space: nowrap;
  scrollbar-width: none;
  font: 13px/1.4 var(--font-ui, -apple-system, BlinkMacSystemFont, "Helvetica Neue", Arial, sans-serif);
  letter-spacing: normal;
  text-transform: none;
}
.sitenav::-webkit-scrollbar { display: none; }
.sitenav a, .sitenav a:visited {
  display: inline;
  flex: none;
  margin: 0;
  padding: 0;
  border: 0;
  color: var(--sn-acc);
  background: none;
  text-decoration: none;
  font: inherit;
}
.sitenav a:hover { text-decoration: underline; }
.sitenav a.home, .sitenav a.home:visited { color: var(--sn-fg); font-weight: 600; margin-right: 5px; }
.sitenav a[aria-current] {
  color: var(--sn-fg);
  text-decoration: underline;
  text-decoration-thickness: 2px;
  text-underline-offset: 5px;
  text-decoration-color: var(--sn-acc);
}
.sitenav a.home[aria-current] { text-decoration: none; }
.sitenav .sep { flex: none; color: var(--sn-line); }
.sitenav a.repo { display: inline-flex; align-items: center; gap: 4px; }
.sitenav a.repo .gh-ico { display: inline-block; width: 14px; height: 14px; flex: none; }
.sitenav a.repo .ext-mark { font-size: 0.9em; line-height: 1; }
.sitenav .wbtheme {
  flex: none;
  margin: 0 0 0 auto;
  min-width: 7.2em;
  font: 12px/1 var(--font-ui, -apple-system, BlinkMacSystemFont, "Helvetica Neue", Arial, sans-serif);
  color: var(--sn-muted);
  background: var(--sn-panel);
  border: 1px solid var(--sn-line);
  border-radius: 6px;
  padding: 4px 9px;
  cursor: pointer;
}
.sitenav .wbtheme:hover { color: var(--sn-fg); border-color: var(--sn-muted); }
@media (max-width: 640px) {
  .sitenav { gap: 0 10px; padding: 0 12px; }
  .sitenav a.home { margin-right: 0; }
  .sitenav a.home .home-lbl { display: none; }
  .sitenav .sep { display: none; }
  .sitenav a.repo { display: inline-flex; align-items: center; }
  .sitenav a.repo .gh-ico { display: inline-block; }
  .sitenav a.repo .gh-lbl { display: none; }
  .sitenav .wbtheme { min-width: 0; padding: 4px 7px; }
  .sitenav .wbtheme .wbt { display: none; }
}
@media (max-width: 480px) {
  .sitenav { font-size: 12px; gap: 0 6px; padding: 0 8px; }
  .sitenav .wbtheme { padding: 3px 6px; }
}
@media print { header.sitebar { display: none; } }
.subnav, .breadcrumb {
  font: 13px/1.5 var(--font-ui, -apple-system, BlinkMacSystemFont, "Helvetica Neue", Arial, sans-serif);
  color: var(--sn-muted);
  margin: 0.3rem 0 1.2rem;
}
.subnav a, .subnav a:visited, .breadcrumb a, .breadcrumb a:visited { color: var(--sn-link); text-decoration: none; }
.subnav a:hover, .breadcrumb a:hover { text-decoration: underline; }
.subnav a[aria-current] { color: var(--sn-fg); font-weight: 600; }
.breadcrumb span { color: var(--sn-fg); font-weight: 600; }
.title-row {
  display: flex;
  align-items: baseline;
  justify-content: space-between;
  gap: 0.45rem 1.2rem;
  flex-wrap: wrap;
}
.title-row h1 { margin-bottom: 0.15rem; }
.page-action {
  margin-left: auto;
  font: 13px/1.4 var(--font-ui, -apple-system, BlinkMacSystemFont, "Helvetica Neue", Arial, sans-serif);
  color: var(--sn-link);
  white-space: nowrap;
}
a[href^="http"]:not([href^="https://physics.misera.org"]):not([href^="https://modemuser.github.io/physics"]):not(.external)::after {
  content: "\\00a0\\2197";
  font-size: 0.78em;
  opacity: 0.75;
}
""" % {"h": SITE_NAV_HEIGHT_PX}


def site_css(font_prefix: str = "fonts/") -> str:
    return SITE_NAV_CSS + "\n" + SITE_CSS_BODY.replace("__FONT_PREFIX__", font_prefix)


SITE_CSS = site_css("fonts/")

# The one table of sections and pages (docs/SITE-NAV.md): bar and section lines are generated from it.
SITE_HOME = ("home", "physics", "index.html")
SITE_SECTIONS = (
    ("read", "Read", "note.html", (
        ("note", "Note", "note.html"),
        ("letter", "Letter", "letter.html"),
        ("article", "Article", "article.html"),
        ("book", "Book", "book.html"),
        ("questions", "Questions", "questions.html"),
    )),
    ("method", "Method", "method.html", (
        ("method", "Method", "method.html"),
        ("code", "Code", "method.html#code"),
        ("feynman", "Feynman diagrams", "feynman.html"),
        ("made", "How it was made", "how-it-was-made.html"),
    )),
    ("see", "See", "holodeck/index.html", (
        ("holodeck", "Holodeck", "holodeck/index.html"),
        ("two-stars", "Two stars", "two_stars.html"),
    )),
    ("sheets", "Sheets", "sheets/index.html", (
        ("sheets-index", "Overview", "sheets/index.html"),
        ("cheatsheet", "A3 sheets", "sheets/cheatsheet.html"),
        ("cheatsheet-big", "Big sheet", "sheets/cheatsheet-big.html"),
        ("hypercube", "Hypercube", "sheets/hypercube.html"),
        ("pdg-sheet", "PDG sheet", "sheets/pdg.html"),
    )),
    ("status", "Status", "status/index.html", (
        ("status-index", "Overview", "status/index.html"),
        ("pdg", "PDG", "status/pdg.html"),
        ("nist", "NIST", "status/nist.html"),
        ("iaea", "IAEA", "status/iaea.html"),
        ("nist-sheet", "Periodic sheet", "sheets/nist.html"),
    )),
    ("map", "Map", "one-map.html", (
        ("map", "Map", "one-map.html"),
        ("crystal", "Crystal", "crystal.html"),
        ("crystal-old", "Old crystal", "crystal-old.html"),
    )),
    ("claims", "Claims", "claims/index.html", ()),
)

# The menu's items, in order: (key, label, address from the site's root). Derived from SITE_HOME and SITE_SECTIONS.
SITE_NAV_ITEMS = (SITE_HOME,) + tuple((k, lab, href) for k, lab, href, _pages in SITE_SECTIONS)
SITE_NAV_EXTERNAL = (("repo", "GitHub", REPO_URL),)

# Which menu item a page belongs to, by its address in site/ (first match wins).
_SECTION_RULES = (
    ("claims/", "claims"), ("sheets/nist.html", "status"), ("sheets/", "sheets"), ("status/", "status"),
    ("holodeck/", "see"), ("sims/", "see"),
    ("paper/", "read"), ("s/", "read"),
    ("index.html", "home"),
    ("note.html", "read"), ("letter.html", "read"), ("article.html", "read"), ("article-illustrated.html", "read"),
    ("book.html", "read"), ("questions.html", "read"),
    ("method.html", "method"), ("how-it-was-made.html", "method"), ("feynman.html", "method"),
    ("two_stars.html", "see"),
    ("one-map.html", "map"), ("crystal.html", "map"), ("crystal-old.html", "map"),
)


def nav_section_for(rel_path: str) -> str:
    """The menu item a page marks as its own, from its address relative to site/ ('' when none)."""
    rel = rel_path.replace(os.sep, "/").lstrip("./")
    for pat, key in _SECTION_RULES:
        if pat.endswith("/") and rel.startswith(pat):
            return key
        if rel == pat:
            return key
    return ""


def nav_prefix_for(rel_path: str) -> str:
    """'../' once per folder between the page and site/'s root."""
    return "../" * rel_path.replace(os.sep, "/").strip("/").count("/")


def site_nav_style() -> str:
    """The menu's stylesheet, for a page that does not link site.css."""
    return "<style id='sitenav-css'>\n" + SITE_NAV_CSS + "</style>"


def site_version(root: str) -> str:
    vf = os.path.join(root, "paper", "version.tex")
    if os.path.isfile(vf):
        try:
            txt = open(vf, encoding="utf-8").read()
            m = re.search(r"\\paperversion\}\{([^}]*)\}", txt)
            if m and m.group(1).strip():
                return m.group(1).strip()
        except OSError:
            pass
    try:
        out = subprocess.run(
            ["git", "-C", root, "describe", "--tags", "--always"],
            capture_output=True, text=True, check=True,
        ).stdout.strip()
        if out:
            return out
    except Exception:
        pass
    return "draft"


def theme_init_script() -> str:
    return (
        "<script>try { var q = new URLSearchParams(location.search).get('theme'), "
        "v = ['paper-light','paper-dark','journal-light','journal-dark','refined-light','refined-dark','light','dark']; "
        "var t = v.indexOf(q) >= 0 ? q : localStorage.getItem('eu-theme'); "
        "if (t) document.documentElement.setAttribute('data-theme', t); } catch (e) {}</script>"
    )


def theme_toggle_script() -> str:
    """The menu's theme button: cycles through the 3 themes (journal, paper, refined) in light and dark, sets
    data-theme on <html>, keeps it in localStorage ('eu-theme') and tells the page by an 'eu-theme' event on
    document (pages with their own colours, the map and the crystal, listen for 'light'/'dark')."""
    return (
        "<script>(function () { var b = document.getElementById('wbtheme'), r = document.documentElement;\n"
        "  if (!b) return;\n"
        "  var order = ['journal-light', 'journal-dark', 'paper-light', 'paper-dark', 'refined-light', 'refined-dark'];\n"
        "  var labels = { 'journal-light': 'B \\u00b7 journal', 'journal-dark': 'B \\u00b7 journal', "
        "'paper-light': 'A \\u00b7 paper', 'paper-dark': 'A \\u00b7 paper', "
        "'refined-light': 'C \\u00b7 refined', 'refined-dark': 'C \\u00b7 refined' };\n"
        "  function now() {\n"
        "    var t = r.getAttribute('data-theme');\n"
        "    if (t === 'light') return 'journal-light';\n"
        "    if (t === 'dark') return 'journal-dark';\n"
        "    if (order.indexOf(t) >= 0) return t;\n"
        "    return matchMedia('(prefers-color-scheme: dark)').matches ? 'journal-dark' : 'journal-light';\n"
        "  }\n"
        "  function say() {\n"
        "    var cur = now(), isDark = cur.indexOf('dark') >= 0;\n"
        "    b.innerHTML = (isDark ? '\\u263E' : '\\u2600') + '<span class=\"wbt\"> ' + labels[cur] + '</span>';\n"
        "  }\n"
        "  b.onclick = function () {\n"
        "    var cur = now(), idx = order.indexOf(cur);\n"
        "    var t = order[(idx + 1) % order.length];\n"
        "    r.setAttribute('data-theme', t); try { localStorage.setItem('eu-theme', t); } catch (e) {} say();\n"
        "    try { document.dispatchEvent(new CustomEvent('eu-theme', { detail: t.indexOf('dark') >= 0 ? 'dark' : 'light' })); } catch (e) {} };\n"
        "  say(); })();</script>"
    )


GH_ICON_SVG = (
    "<svg class='gh-ico' viewBox='0 0 16 16' width='14' height='14' aria-hidden='true' fill='currentColor'>"
    "<path d='M8 0C3.58 0 0 3.58 0 8c0 3.54 2.29 6.53 5.47 7.59.4.07.55-.17.55-.38 "
    "0-.19-.01-.82-.01-1.49-2.01.37-2.53-.49-2.69-.94-.09-.23-.48-.94-.82-1.13-.28-.15-.68-.52-.01-.53"
    ".63-.01 1.08.58 1.23.82.72 1.21 1.87.87 2.33.66.07-.52.28-.87.51-1.07-1.78-.2-3.64-.89-3.64-3.95 "
    "0-.87.31-1.59.82-2.15-.08-.2-.36-1.02.08-2.12 0 0 .67-.21 2.2.82.64-.18 1.32-.27 2-.27.68 0 "
    "1.36.09 2 .27 1.53-1.04 2.2-.82 2.2-.82.44 1.1.16 1.92.08 2.12.51.56.82 1.27.82 2.15 0 3.07-1.87 "
    "3.75-3.65 3.95.29.25.54.73.54 1.48 0 1.07-.01 1.93-.01 2.2 0 .21.15.46.55.38A8.013 8.013 0 0 0 "
    "16 8c0-4.42-3.58-8-8-8Z'/></svg>"
)


def site_nav(active: str = "", prefix: str = "") -> str:
    """The one site menu: a full-width bar with SITE_NAV_ITEMS in their order, the item of the page's section marked
    with aria-current (still a link), GitHub, and the theme button. prefix is '../' once per folder below site/."""
    parts = []
    for key, label, href in SITE_NAV_ITEMS:
        cls = " class='home'" if key == "home" else ""
        cur = " aria-current='page'" if key == active else ""
        if key == "home":
            text = f"&#8962;<span class='home-lbl'> {html.escape(label)}</span>"
        else:
            text = html.escape(label)
        aria = " aria-label='Home'" if key == "home" else ""
        parts.append(f"<a{cls} href='{html.escape(prefix + href)}'{cur}{aria}>{text}</a>")
    for _key, label, href in SITE_NAV_EXTERNAL:
        parts.append(
            f"<span class='sep'>·</span><a class='repo external' rel='noopener' href='{html.escape(href)}' "
            f"aria-label='{html.escape(label)} (external)' title='{html.escape(label)} (external)'>"
            f"{GH_ICON_SVG}<span class='gh-lbl'>{html.escape(label)}</span>"
            f"<span class='ext-mark' aria-hidden='true'> &#8599;</span></a>"
        )
    parts.append(
        "<button class='wbtheme' id='wbtheme' type='button' "
        "aria-label='switch between the light and the dark theme' "
        "title='switch between the light and the dark theme'></button>"
    )
    return ("<header class='sitebar'><nav class='sitenav' aria-label='Site'>" + "".join(parts) + "</nav></header>")


def section_by_key(key: str):
    """Return the SITE_SECTIONS row for key, or None."""
    for sec in SITE_SECTIONS:
        if sec[0] == key:
            return sec
    return None


def section_page_for(rel_path: str) -> tuple[str, str] | None:
    """Return (section_key, page_key) if rel_path is listed in SITE_SECTIONS, else None."""
    rel = rel_path.replace(os.sep, "/").lstrip("./")
    for sec_key, _sec_label, _idx_href, pages in SITE_SECTIONS:
        for page_key, _page_label, href in pages:
            if "#" in href:
                continue
            if rel == href:
                return sec_key, page_key
    return None


def section_line(section_key: str, current_key: str = "", prefix: str = "") -> str:
    """Level 2 navigation: identical section line on every page of a section, from SITE_SECTIONS."""
    sec = section_by_key(section_key)
    if not sec or not sec[3]:
        return ""
    links = []
    for page_key, label, href in sec[3]:
        cur = " aria-current='page'" if page_key == current_key else ""
        links.append(f"<a href='{html.escape(prefix + href)}'{cur}>{html.escape(label)}</a>")
    return "<p class='subnav'>" + " · ".join(links) + "</p>"


def breadcrumb(trail: list[tuple[str, str]], current: str) -> str:
    """Breadcrumb for item pages: Section › [Index ›] This page, every part except the last a link."""
    parts = [f"<a href='{html.escape(href)}'>{html.escape(label)}</a>" for label, href in trail]
    parts.append(f"<span>{html.escape(current)}</span>")
    return "<p class='breadcrumb' aria-label='Breadcrumb'>" + " &#8250; ".join(parts) + "</p>"


def subnav(links: list[tuple[str, str]], current: str = "") -> str:
    """A page's own sub-links, as one secondary line (under the page's title): [(label, href)], the current one marked."""
    out = []
    for label, href in links:
        cur = " aria-current='page'" if label == current else ""
        out.append(f"<a href='{html.escape(href)}'{cur}>{html.escape(label)}</a>")
    return "<p class='subnav'>" + " · ".join(out) + "</p>"


def insert_site_nav(raw: str, active: str, prefix: str, fixed: bool = False, extra_css: str = "") -> str:
    """Put the site's menu into a page made elsewhere (self-contained, its own styles): the theme script and the menu's
    stylesheet into <head>, the menu right after <body>, the theme button's script before </body>. With fixed, the
    bar is fixed at the top (for full-window pages that do not scroll); extra_css moves the page's own fixed parts."""
    head = theme_init_script() + "\n" + site_nav_style() + ("\n<style>" + extra_css + "</style>" if extra_css else "")
    if "</head>" in raw:
        raw = raw.replace("</head>", head + "\n</head>", 1)
    elif "<body" in raw:
        k = raw.index("<body")
        raw = raw[:k] + head + "\n" + raw[k:]
    else:
        raw = head + "\n" + raw
    nav = site_nav(active=active, prefix=prefix)
    if fixed:
        nav = nav.replace("<header class='sitebar'>", "<header class='sitebar fixed'>", 1)
    m = re.search(r"<body[^>]*>", raw)
    if m:
        raw = raw[:m.end()] + "\n" + nav + raw[m.end():]
    else:
        raw = raw.replace("</style>", "</style>\n<body>\n" + nav, 1) if "</style>" in raw else nav + raw
    if "</body>" in raw:
        raw = raw.replace("</body>", theme_toggle_script() + "\n</body>", 1)
    else:
        raw = raw + "\n" + theme_toggle_script() + "\n"
    return raw


def redirect_stub_html(target_rel: str, canonical_url: str, title: str, label: str) -> str:
    """Minimal redirect page preserving #anchor when present."""
    t_esc = html.escape(target_rel, quote=True)
    c_esc = html.escape(canonical_url, quote=True)
    # Split off any default fragment on target_rel so window.location.hash overrides if given
    if "#" in target_rel:
        base, frag = target_rel.split("#", 1)
        js_target = f"{json.dumps(base)} + (location.hash || {json.dumps('#' + frag)})"
    else:
        js_target = f"{json.dumps(target_rel)} + (location.hash || '')"
    return (
        "<!DOCTYPE html>\n"
        "<html lang='en'>\n"
        "<head>\n"
        "<meta charset='utf-8'>\n"
        f"<title>{html.escape(title)}</title>\n"
        f"<link rel='canonical' href='{c_esc}'>\n"
        f"<meta http-equiv='refresh' content='0; url={t_esc}'>\n"
        f"<script>location.replace({js_target});</script>\n"
        "</head>\n"
        "<body>\n"
        f"<p>Moved to <a href='{t_esc}'>{html.escape(label)}</a>.</p>\n"
        "</body>\n"
        "</html>\n"
    )
