#!/usr/bin/env python3
"""Bring the repository's GitHub issues in step with the registry: one issue per record.

    python tools/issues_sync.py --dry-run                 # what would change; no network
    python tools/issues_sync.py --dry-run --print-body CRY-1583
    python tools/issues_sync.py                           # in the Action: GITHUB_TOKEN and GITHUB_REPOSITORY
    python tools/issues_sync.py --token "$(gh auth token)" --repo modemuser/physics   # by hand

One way only, registry -> issues. The registry (`registry/results/*.jsonl`) is the source; an issue is a view
people can comment on. For each record the sync
  - opens an issue if it has none, titled `<ID>: <title>`, its body the record as on its claim page
    (tools/claim_pages.py: one data function, two layouts), with the hidden marker `<!-- claim:<ID> -->` on the
    first line and `<!-- sync:<hash> -->` (the hash of the body) on the last;
  - sets title, body, labels and open or closed from the record, overwriting edits made on GitHub;
  - writes one comment, and only one kind: when a record's issue that was open before this run closes, a line saying
    what the record's status now is and what settled it (`settled_by`); a rewritten body gets none;
  - never touches anyone's comments, and never touches an issue without its marker (issues opened by readers).
It keeps `registry/issue-numbers.json` (id -> issue number), the file the papers' marks link through.

Resumable and idempotent: existing issues are found by their marker (and checked against the numbers file),
so a run that stops anywhere is continued by the next. On a rate limit (403 or 429 with retry-after, an
exhausted quota or a secondary-limit message) it waits if the wait is short, otherwise it stops, writes the
numbers file and exits 0. Writes are paced (--pace, default one a second). --max-writes and
--deadline-minutes stop a run cleanly before a budget runs out.

Open or closed: see `issue_state`. Labels: see `labels_for`.

Options: --root DIR (the repository; default: the folder above this script), --repo OWNER/NAME (default
$GITHUB_REPOSITORY, else modemuser/physics), --token TOKEN (default $GITHUB_TOKEN, else $GH_TOKEN), --api URL
(default https://api.github.com), --numbers FILE (default <root>/registry/issue-numbers.json), --pace SECONDS,
--max-writes N (0: no limit), --deadline-minutes M (0: none), --max-wait SECONDS (longest wait on a rate limit
before stopping; default 180), --only ID ..., --dry-run, --print-body ID, --tex FILE (write the numbers as
`\\issuenum{ID}{n}` lines for the PDFs' marks, and stop; no network), --pages-url URL, --claim-dir DIR,
--lean-dir DIR, --heavy-log FILE, --verbose.

Exit status: 0 when done or stopped cleanly (rate limit or budget; the backlog is left for the next run),
1 when a record failed or the API answered with an error that is not a rate limit, 2 on a usage error.
Standard library only; Python 3.10 or later.
"""
from __future__ import annotations

import argparse
import collections
import hashlib
import json
import os
import re
import sys
import time
import urllib.error
import urllib.parse
import urllib.request

sys.dont_write_bytecode = True

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
import claim_pages as CP  # noqa: E402

DEFAULT_REPO = "modemuser/physics"
API = "https://api.github.com"
BODY_LIMIT = 60000          # GitHub allows 65536 characters; keep a margin
TITLE_LIMIT = 240           # GitHub allows 256
MARKER_RE = re.compile(r"\A\s*<!--\s*claim:([A-Z]{2,4}-\d+)\s*-->")
HASH_RE = re.compile(r"<!--\s*sync:([0-9a-f]{8,64})\s*-->\s*\Z")
TRUSTED = ("OWNER", "MEMBER", "COLLABORATOR")  # author associations whose marker issues are taken as ours

# ---- open or closed -------------------------------------------------------------------------------
OPEN_CLASSES = {"lead", "question", "assumption", "by-hand"}
OPEN_KINDS = {"question", "lead", "debt", "inconsistency"}
NOT_PLANNED = {"withdrawn", "failed", "parked"}
SETTLED = {"settled", "withdrawn", "failed"}


def issue_state(r):
    """('open', None) or ('closed', 'completed' | 'not_planned').

    Decided 10 Dec (coordinator): an open issue is open work. settled, withdrawn and failed records are closed
    (withdrawn and failed as not planned, settled as completed). A record is open if its status is open or
    put-in (a put-in is a debt to be derived), or it is a question, lead, debt or inconsistency. A proven or
    computed result is closed even when its `open` note names a lead or an assumption; that note shows as the
    label `open note: <class>`, and the work it names is open under its own record where one counts it."""
    st = r.get("status")
    if st in SETTLED:
        return "closed", ("completed" if st == "settled" else "not_planned")
    if st in ("open", "put-in") or r.get("kind") in OPEN_KINDS:
        return "open", None
    return "closed", ("not_planned" if st in NOT_PLANNED else "completed")


# ---- labels ---------------------------------------------------------------------------------------
COLORS = {
    "status": {"proven": "1a7f37", "computed": "0969da", "by-hand": "bf8700", "adopted": "8250df",
               "put-in": "a475f9", "open": "d1242f", "parked": "8c959f", "failed": "953800",
               "withdrawn": "57606a", "settled": "2da44e"},
    "direction": {"bottom-up": "0e8a16", "top-down": "fbca04", "mixed": "c5def5"},
    "kind": {"result": "bfd4f2", "lead": "d4c5f9", "question": "f9d0c4", "premise": "fef2c0", "debt": "e99695",
             "inconsistency": "b60205"},
    "importance": {"major": "e4e669"},
    "open note": {},
    "section": {},
}
DEFAULT_COLOR = {"section": "ededed", "open note": "f5d0a9"}


def labels_for(r):
    """status: ..., kind: ..., direction: ..., section: <key> (and its other sections), importance: major."""
    out = [f"status: {r.get('status')}", f"kind: {r.get('kind')}"]
    if r.get("direction"):
        out.append(f"direction: {r['direction']}")
    sec = r.get("section")
    for k in ([sec] if sec and sec != "none" else []) + list(r.get("also_in_sections") or []):
        lab = f"section: {k}"
        if lab not in out:
            out.append(lab)
    if r.get("importance") == "major":
        out.append("importance: major")
    if r.get("open_class") and issue_state(r)[0] == "closed" and r.get("status") not in SETTLED:
        out.append(f"open note: {r['open_class']}")
    return [x[:50] for x in out]


def label_spec(name, C, reg):
    group, _, value = name.partition(": ")
    color = COLORS.get(group, {}).get(value) or DEFAULT_COLOR.get(group, "cccccc")
    desc = {"status": C.STATUS_MEANING.get(value, ""), "direction": C.DIRECTION_MEANING.get(value, ""),
            "kind": f"a record of kind {value}", "importance": "a major result",
            "section": ((reg.by_key.get(value) or {}).get("short") or value)}.get(group, "")
    return {"name": name, "color": color, "description": desc[:100]}


def closing_comment(r):
    """The one comment of the sync: said once, when the registry closes an issue."""
    st = r.get("status")
    by = (r.get("settled_by") or "").strip()
    first = {"settled": "Settled", "failed": "Answered no", "withdrawn": "Withdrawn"}.get(st, f"Closed: the record is now `{st}`")
    return (f"{first} in the registry" + (f" by {by}." if by else ".")
            + " The text above is the record as it stands; its earlier versions are in this issue's edit history.")


def title_for(r):
    rid = r["id"]
    return f"{rid}: {CP.shorten(r.get('title', ''), TITLE_LIMIT - len(rid) - 2)}"


def digest(s):
    return hashlib.sha256(s.encode("utf-8")).hexdigest()[:16]


def body_for(P, d, numbers):
    """(body with its sync line, hash, level). Long bodies are shortened step by step to stay under the limit;
    level 0 is the full body, 1 to 3 shortened lists and texts, 4 cut."""
    for level, kw in enumerate( ({}, {"list_cap": 40}, {"list_cap": 15, "title_len": 80},
               {"list_cap": 5, "title_len": 60, "text_cap": 6000})):
        b = P.markdown_body(d, numbers, **kw)
        if len(b) <= BODY_LIMIT - 40:
            break
    else:
        level = 4
        b = b[:BODY_LIMIT - 300].rsplit("\n", 1)[0] + f"\n\n... (cut to fit: see the [claim page]({d['claim_page']}))\n"
    h = digest(b)
    return b + f"<!-- sync:{h} -->\n", h, level


# ---- the numbers file -----------------------------------------------------------------------------
def save_numbers(path, numbers):
    """Write id -> number, ordered by id, one per line; only when the content changes."""
    text = "{\n" + ",\n".join(f"  {json.dumps(k)}: {numbers[k]}" for k in sorted(numbers, key=CP.id_key)) + "\n}\n"
    try:
        with open(path, encoding="utf-8") as f:
            if f.read() == text:
                return False
    except OSError:
        pass
    os.makedirs(os.path.dirname(os.path.abspath(path)), exist_ok=True)
    tmp = path + ".tmp"
    with open(tmp, "w", encoding="utf-8") as f:
        f.write(text)
    os.replace(tmp, path)
    return True


# ---- the API --------------------------------------------------------------------------------------
class RateLimited(Exception):
    pass


class Budget(Exception):
    pass


class ApiError(Exception):
    def __init__(self, status, message):
        super().__init__(f"HTTP {status}: {message}")
        self.status = status


class GitHub:
    """A small client for the few endpoints the sync uses. `sleep` and `clock` can be replaced in tests."""

    def __init__(self, token, repo, api=API, pace=1.0, max_wait=180.0, max_writes=0, deadline=None,
                 sleep=time.sleep, clock=time.time, log=print):
        self.token, self.repo, self.api = token, repo, api.rstrip("/")
        self.pace, self.max_wait, self.max_writes, self.deadline = pace, max_wait, max_writes, deadline
        self.sleep, self.clock, self.log = sleep, clock, log
        self.writes = 0
        self.reads = 0
        self.waited = 0.0
        self._last_write = None

    def _url(self, path):
        return path if path.startswith("http") else f"{self.api}/repos/{self.repo}{path}"

    def _rate_wait(self, status, headers, text):
        """Seconds to wait if this answer is a rate limit, else None."""
        if status not in (403, 429):
            return None
        ra = headers.get("retry-after")
        if ra and ra.strip().isdigit():
            return float(ra)
        if headers.get("x-ratelimit-remaining") == "0":
            reset = headers.get("x-ratelimit-reset")
            return max(1.0, float(reset) - self.clock()) if reset and reset.isdigit() else 3600.0
        low = text.lower()
        if status == 429 or "rate limit" in low or "abuse" in low:
            return 60.0  # GitHub: wait at least a minute after a secondary limit with no retry-after
        return None

    def request(self, method, path, data=None, retry_unsafe=True):
        write = method != "GET"
        if write:
            if self.max_writes and self.writes >= self.max_writes:
                raise Budget(f"write budget of {self.max_writes} used")
            if self.deadline and self.clock() >= self.deadline:
                raise Budget("time budget used")
            if self._last_write is not None:
                gap = self.pace - (self.clock() - self._last_write)
                if gap > 0:
                    self.sleep(gap)
        body = json.dumps(data).encode() if data is not None else None
        errors = 0
        while True:
            req = urllib.request.Request(self._url(path), data=body, method=method)
            req.add_header("Accept", "application/vnd.github+json")
            req.add_header("X-GitHub-Api-Version", "2022-11-28")
            req.add_header("User-Agent", "registry-issues-sync")
            if self.token:
                req.add_header("Authorization", f"Bearer {self.token}")
            if body is not None:
                req.add_header("Content-Type", "application/json")
            try:
                with urllib.request.urlopen(req, timeout=60) as resp:
                    status, headers, text = resp.status, resp.headers, resp.read().decode("utf-8", "replace")
            except urllib.error.HTTPError as e:
                status, headers, text = e.code, e.headers, e.read().decode("utf-8", "replace")
            except (urllib.error.URLError, TimeoutError, ConnectionError) as e:
                status, headers, text = 0, {}, str(e)
            if write:
                self._last_write = self.clock()
            else:
                self.reads += 1
            hdr = {k.lower(): v for k, v in (headers.items() if headers else [])}
            wait = self._rate_wait(status, hdr, text)
            if wait is not None:
                if self.waited + wait > self.max_wait or (self.deadline and self.clock() + wait >= self.deadline):
                    raise RateLimited(f"{method} {path}: HTTP {status}, wait {wait:.0f} s; {_message(text)}")
                self.log(f"rate limit (HTTP {status}): waiting {wait:.0f} s")
                self.sleep(wait)
                self.waited += wait
                continue
            if status == 0 or status >= 500:
                errors += 1
                if errors > 3 or not retry_unsafe:
                    raise ApiError(status, f"{method} {path}: {_message(text)}")
                self.sleep(2.0 ** errors)
                continue
            if write:
                self.writes += 1
            if status >= 400:
                raise ApiError(status, f"{method} {path}: {_message(text)}")
            return (json.loads(text) if text.strip() else None), hdr

    def paginate(self, path):
        url = path
        while url:
            items, hdr = self.request("GET", url)
            yield from items or []
            m = re.search(r'<([^>]+)>;\s*rel="next"', hdr.get("link", ""))
            url = m.group(1) if m else None

    def labels(self):
        return {x["name"].lower() for x in self.paginate("/labels?per_page=100")}

    def create_label(self, spec):
        self.request("POST", "/labels", spec)

    def issues(self):
        return self.paginate("/issues?state=all&per_page=100&sort=created&direction=asc")

    def create_issue(self, title, body, labels):
        out, _ = self.request("POST", "/issues", {"title": title, "body": body, "labels": labels}, retry_unsafe=False)
        return out

    def update_issue(self, number, fields):
        out, _ = self.request("PATCH", f"/issues/{number}", fields)
        return out

    def comment(self, number, body):
        out, _ = self.request("POST", f"/issues/{number}/comments", {"body": body}, retry_unsafe=False)
        return out


def _message(text):
    try:
        return json.loads(text).get("message", text)[:300]
    except (ValueError, AttributeError):
        return text[:300]


# ---- what GitHub holds ----------------------------------------------------------------------------
def read_issues(gh, numbers, log):
    """Our issues, by id: {id: {number, state, state_reason, title, labels, hash}}; duplicates and orphans reported.
    An issue is ours if its body starts with the marker and it was opened by a bot or by the owner, a member or a
    collaborator. Numbers in the numbers file that are not such an issue are dropped (the record gets a new one)."""
    by_id = collections.defaultdict(list)
    for it in gh.issues():
        if it.get("pull_request"):
            continue
        m = MARKER_RE.match(it.get("body") or "")
        if not m:
            continue
        if (it.get("user") or {}).get("type") != "Bot" and it.get("author_association") not in TRUSTED:
            log(f"ignored: #{it['number']} carries the marker of {m.group(1)} but was opened by "
                f"{(it.get('user') or {}).get('login')} ({it.get('author_association')})")
            continue
        h = HASH_RE.search(it.get("body") or "")
        by_id[m.group(1)].append({"number": it["number"], "state": it.get("state"),
                                  "state_reason": it.get("state_reason"), "title": it.get("title") or "",
                                  "labels": sorted(x["name"].lower() for x in it.get("labels") or []),
                                  "hash": h.group(1) if h else None})
    have, dup = {}, []
    for rid, xs in by_id.items():
        want = numbers.get(rid)
        pick = next((x for x in xs if x["number"] == want), None) or min(xs, key=lambda x: x["number"])
        have[rid] = pick
        dup += [(rid, x["number"]) for x in xs if x is not pick]
    for rid, n in list(numbers.items()):
        if rid not in have:
            log(f"numbers file: #{n} for {rid} is not an issue of this sync (no marker, or gone); a new one will be opened")
            del numbers[rid]
        elif have[rid]["number"] != n:
            log(f"numbers file: {rid} was #{n}, its issue is #{have[rid]['number']}")
    for rid, x in have.items():
        numbers[rid] = x["number"]
    for rid, n in dup:
        log(f"duplicate: #{n} also carries the marker of {rid} (kept #{have[rid]['number']}; #{n} left alone)")
    return have


# ---- the sync -------------------------------------------------------------------------------------
def main(argv=None):
    ap = argparse.ArgumentParser(description=__doc__.split("\n")[0])
    ap.add_argument("--root", default=os.path.dirname(HERE))
    ap.add_argument("--repo", default=os.environ.get("GITHUB_REPOSITORY") or DEFAULT_REPO)
    ap.add_argument("--token", default=os.environ.get("GITHUB_TOKEN") or os.environ.get("GH_TOKEN"))
    ap.add_argument("--api", default=API)
    ap.add_argument("--numbers")
    ap.add_argument("--pace", type=float, default=1.0)
    ap.add_argument("--max-writes", type=int, default=0)
    ap.add_argument("--deadline-minutes", type=float, default=0)
    ap.add_argument("--max-wait", type=float, default=180)
    ap.add_argument("--only", nargs="+")
    ap.add_argument("--dry-run", action="store_true")
    ap.add_argument("--print-body")
    ap.add_argument("--tex")
    ap.add_argument("--pages-url", default=CP.PAGES_URL)
    ap.add_argument("--claim-dir")
    ap.add_argument("--lean-dir", action="append")
    ap.add_argument("--heavy-log")
    ap.add_argument("--verbose", action="store_true")
    a = ap.parse_args(argv)
    t0 = time.time()
    root = os.path.abspath(a.root)
    if not os.path.isdir(os.path.join(root, "registry", "results")):
        ap.error(f"no registry/results under {root}; give --root")
    numbers_path = a.numbers or os.path.join(root, "registry", "issue-numbers.json")
    numbers = CP.load_numbers(numbers_path)
    only = {x.upper() for x in a.only} if a.only else None
    log = lambda *x: print(*x, flush=True)  # noqa: E731
    if a.tex:  # for the PDFs: \issuenum{ID}{n} lines, read by the papers' \mk; no network
        with open(a.tex, "w", encoding="utf-8") as f:
            f.write("% written by tools/issues_sync.py --tex from registry/issue-numbers.json; do not edit\n")
            f.writelines(f"\\issuenum{{{k}}}{{{numbers[k]}}}\n" for k in sorted(numbers, key=CP.id_key))
        log(f"{a.tex}: {len(numbers)} issue numbers")
        return 0

    C, reg = CP.build_registry(root, a.lean_dir, a.heavy_log, a.claim_dir)
    base = f"https://github.com/{a.repo}/blob/main"
    P = CP.Pages(C, reg, None, base, CP.premise_tags(root), numbers, a.pages_url)

    if a.print_body:
        rid = a.print_body.upper()
        r = next(CP.latest_records(root, {rid}), None)
        if r is None:
            ap.error(f"no record {rid}")
        body, _, _ = body_for(P, P.claim_data(r, count=False), numbers)
        print(f"title:  {title_for(r)}\nlabels: {', '.join(labels_for(r))}\nstate:  {issue_state(r)}\n"
              f"length: {len(body)}\n\n{body}")
        return 0

    # what the records want, without bodies (bodies are built one at a time)
    want = {}
    for r in reg.recs.values():
        if only is None or r["id"] in only:
            want[r["id"]] = {"state": issue_state(r), "labels": labels_for(r), "title": title_for(r)}
    needed = sorted({lab for w in want.values() for lab in w["labels"]})
    states = collections.Counter(w["state"] for w in want.values())

    if a.dry_run:
        return dry_run(a, root, P, want, needed, states, numbers, only, log)

    if not a.token:
        ap.error("no token: give --token, or set GITHUB_TOKEN (use --dry-run to look without one)")
    gh = GitHub(a.token, a.repo, a.api, a.pace, a.max_wait, a.max_writes,
                t0 + a.deadline_minutes * 60 if a.deadline_minutes else None, log=log)
    n = collections.Counter()
    failed = []
    stop = None
    try:
        have = read_issues(gh, numbers, log)
        save_numbers(numbers_path, numbers)
        log(f"read {len(have)} issues of this sync ({gh.reads} requests)")
        existing = gh.labels()
        for lab in needed:
            if lab.lower() not in existing:
                gh.create_label(label_spec(lab, C, reg))
                n["labels created"] += 1
        # pass 1: open the missing issues (bodies link to the issues known so far)
        for r in CP.latest_records(root, only):
            rid = r["id"]
            if rid in have:
                continue
            w = want[rid]
            body, h, _ = body_for(P, P.claim_data(r, count=False), numbers)
            try:
                it = gh.create_issue(w["title"], body, w["labels"])
            except ApiError as e:
                if e.status == 0 or e.status >= 500:
                    raise
                failed.append((rid, str(e)))
                continue
            numbers[rid] = it["number"]
            have[rid] = {"number": it["number"], "state": "open", "state_reason": None, "title": w["title"],
                         "labels": sorted(x.lower() for x in w["labels"]), "hash": h, "new": True}
            n["created"] += 1
            if a.verbose:
                log(f"created #{it['number']} {rid}")
            if n["created"] % 20 == 0:
                save_numbers(numbers_path, numbers)
        save_numbers(numbers_path, numbers)
        # pass 2: title, body, labels, open or closed
        for r in CP.latest_records(root, only):
            rid = r["id"]
            x = have.get(rid)
            if x is None:
                continue
            w = want[rid]
            body, h, _ = body_for(P, P.claim_data(r, count=False), numbers)
            patch = {}
            if x["title"] != w["title"]:
                patch["title"] = w["title"]
            if x["hash"] != h:
                patch["body"] = body
            if x["labels"] != sorted(lab.lower() for lab in w["labels"]):
                patch["labels"] = w["labels"]
            st, why = w["state"]
            if x["state"] != st:
                patch["state"] = st
                patch["state_reason"] = why or "reopened"
                n["closed" if st == "closed" else "reopened"] += 1
            elif st == "closed" and x["state_reason"] != why:
                patch["state_reason"] = why
            if not patch:
                continue
            try:
                gh.update_issue(x["number"], patch)
            except ApiError as e:
                if e.status == 0 or e.status >= 500:
                    raise
                failed.append((rid, str(e)))
                continue
            n["updated"] += 1
            if patch.get("state") == "closed" and not x.get("new"):
                try:                                   # after the close, so a failed write never says it twice
                    gh.comment(x["number"], closing_comment(r))
                    n["closing comments"] += 1
                except ApiError as e:
                    if e.status == 0 or e.status >= 500:
                        raise
                    failed.append((rid, f"closing comment: {e}"))
            if a.verbose:
                log(f"updated #{x['number']} {rid}: {', '.join(sorted(patch))}")
    except (RateLimited, Budget) as e:
        stop = f"stopped cleanly: {e}"
    except ApiError as e:
        stop = f"stopped on an API error: {e}"
        failed.append(("-", str(e)))
    finally:
        changed = save_numbers(numbers_path, numbers)

    log(f"issues: {states[('open', None)]} records open, {sum(v for k, v in states.items() if k[0] == 'closed')} closed")
    log(f"this run: {n['created']} created, {n['updated']} updated ({n['closed']} closed, {n['reopened']} reopened), "
        f"{n['labels created']} labels created, {n['closing comments']} closing comments; {gh.writes} writes, {gh.reads} reads, {time.time() - t0:.0f} s")
    log(f"numbers file: {len(numbers)} ids" + (" (written)" if changed else " (unchanged)"))
    missing = sum(1 for rid in want if rid not in numbers)
    if stop:
        log(stop)
        log(f"backlog: {missing} records still without an issue; the next run continues")
    for rid, msg in failed[:50]:
        log(f"FAILED {rid}: {msg}")
    return 1 if failed else 0


def dry_run(a, root, P, want, needed, states, numbers, only, log):
    """No network: what would be opened for records without a number; the rest needs GitHub to compare."""
    creates = closes = 0
    longest = (0, None)
    levels = collections.Counter()
    for r in CP.latest_records(root, only):
        rid = r["id"]
        body, _, level = body_for(P, P.claim_data(r, count=False), numbers)
        levels[level] += 1
        if len(body) > longest[0]:
            longest = (len(body), rid)
        if rid in numbers:
            continue
        st, why = want[rid]["state"]
        creates += 1
        closes += st == "closed"
        log(f"create  {rid:<9} {st + (' (' + why + ')' if why else ''):<22} {want[rid]['title'][:90]}"
            + (f"  [{', '.join(want[rid]['labels'])}]" if a.verbose else ""))
    nopen = states[("open", None)]
    log("")
    log(f"records: {len(want)}; issues open: {nopen}, closed: {len(want) - nopen} "
        f"(completed {states[('closed', 'completed')]}, not planned {states[('closed', 'not_planned')]})")
    log(f"labels needed: {len(needed)} ({sum(1 for x in needed if x.startswith('section: '))} of them sections)")
    log(f"would open {creates} issues and close {closes} of them right after (writes: {creates + closes} "
        f"+ up to {len(needed)} labels); {len(want) - creates} records already have a number and are compared "
        "against GitHub only in a real run")
    log(f"longest body: {longest[0]} characters ({longest[1]}); limit {BODY_LIMIT}; "
        f"bodies shortened to fit: {sum(v for k, v in levels.items() if k)} (by level: {dict(sorted(levels.items()))})")
    return 0


if __name__ == "__main__":
    sys.exit(main())
