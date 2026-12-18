#!/usr/bin/env python3
"""Test tools/issues_sync.py against a small fake GitHub API (a local stub server); no network.

    python tools/test_issues_sync.py [--root DIR]     # DIR: a tree with registry/results (default: the folder above)

A fake repository is built in a temporary folder from a dozen records of the real registry (the Lean folders,
PREMISES.md and the headlines are linked, not copied). The stub keeps issues, labels and pull requests in memory
and can answer with rate limits. Covered: create, close, reopen, update, labels, a rate-limit stop and the resume,
a short retry-after waited out, an exhausted quota, the write budget, a lost or wrong numbers file, a reader's
issue (with and without a copied marker) left alone, a no-op run, and a dry run that makes no request.
"""
from __future__ import annotations

import contextlib
import io
import json
import os
import re
import shutil
import sys
import tempfile
import threading
import urllib.parse
from http.server import BaseHTTPRequestHandler, ThreadingHTTPServer

sys.dont_write_bytecode = True
HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
import issues_sync as S  # noqa: E402

REPO = "owner/repo"


class Stub:
    def __init__(self):
        self.issues = {}
        self.labels = {}
        self.next = 1
        self.writes = []          # (method, number or None, fields)
        self.requests = 0
        self.fail = []            # queue of (status, headers, message) for the next writes
        self.limit_after = None   # writes allowed before a secondary limit with a long retry-after

    def add(self, **kw):
        n = self.next
        self.next += 1
        it = {"number": n, "title": "", "body": "", "labels": [], "state": "open", "state_reason": None,
              "user": {"login": "reader", "type": "User"}, "author_association": "NONE"}
        it.update(kw)
        it["number"] = n
        self.issues[n] = it
        return n


def make_handler(stub):
    class H(BaseHTTPRequestHandler):
        def log_message(self, *a):
            pass

        def send(self, status, obj=None, headers=None):
            data = json.dumps(obj).encode() if obj is not None else b""
            self.send_response(status)
            self.send_header("Content-Type", "application/json")
            for k, v in (headers or {}).items():
                self.send_header(k, v)
            self.send_header("Content-Length", str(len(data)))
            self.end_headers()
            self.wfile.write(data)

        def body(self):
            n = int(self.headers.get("Content-Length") or 0)
            return json.loads(self.rfile.read(n) or b"null")

        def route(self):
            u = urllib.parse.urlparse(self.path)
            q = dict(urllib.parse.parse_qsl(u.query))
            m = re.fullmatch(rf"/repos/{REPO}/(issues|labels)(?:/(\d+))?(/comments)?", u.path)
            if m and m.group(3):
                return "comments", int(m.group(2)), q
            return (m.group(1), int(m.group(2)) if m.group(2) else None, q) if m else (None, None, q)

        def do_GET(self):
            stub.requests += 1
            what, num, q = self.route()
            items = ([self.issue_json(i) for i in sorted(stub.issues)] if what == "issues"
                     else [{"name": k, **v} for k, v in stub.labels.items()] if what == "labels" else None)
            if items is None:
                return self.send(404, {"message": "Not Found"})
            per, page = int(q.get("per_page", 30)), int(q.get("page", 1))
            chunk = items[(page - 1) * per: page * per]
            hdr = {}
            if page * per < len(items):
                q["page"] = str(page + 1)
                hdr["Link"] = f'<http://{self.headers["Host"]}{urllib.parse.urlparse(self.path).path}?' \
                              f'{urllib.parse.urlencode(q)}>; rel="next"'
            self.send(200, chunk, hdr)

        def issue_json(self, n):
            it = dict(stub.issues[n])
            it["labels"] = [{"name": x} for x in it["labels"]]
            return it

        def gate(self):
            if stub.fail:
                status, hdr, msg = stub.fail.pop(0)
                self.send(status, {"message": msg}, hdr)
                return False
            if stub.limit_after is not None and len(stub.writes) >= stub.limit_after:
                self.send(403, {"message": "You have exceeded a secondary rate limit."}, {"Retry-After": "3600"})
                return False
            return True

        def do_POST(self):
            stub.requests += 1
            what, num, _ = self.route()
            data = self.body()
            if not self.gate():
                return
            if what == "labels":
                stub.labels[data["name"]] = {"color": data["color"], "description": data.get("description")}
                stub.writes.append(("POST label", None, data))
                return self.send(201, data)
            if what == "issues" and num is None:
                for lab in data.get("labels") or []:
                    stub.labels.setdefault(lab, {"color": "ededed", "description": "made by an issue"})
                n = stub.add(title=data["title"], body=data["body"], labels=list(data.get("labels") or []),
                             user={"login": "github-actions[bot]", "type": "Bot"}, author_association="NONE")
                stub.writes.append(("POST", n, data))
                return self.send(201, self.issue_json(n))
            if what == "comments" and num in stub.issues:
                stub.writes.append(("POST comment", num, data))
                return self.send(201, {"id": len(stub.writes), "body": data["body"]})
            self.send(404, {"message": "Not Found"})

        def do_PATCH(self):
            stub.requests += 1
            what, num, _ = self.route()
            data = self.body()
            if not self.gate():
                return
            if what != "issues" or num not in stub.issues:
                return self.send(404, {"message": "Not Found"})
            it = stub.issues[num]
            for k, v in data.items():
                it[k] = list(v) if k == "labels" else v
            if data.get("state") == "open":
                it["state_reason"] = "reopened"
            stub.writes.append(("PATCH", num, data))
            self.send(200, self.issue_json(num))
    return H


def pick_records(root):
    """A dozen records: CRY-1583 and two it sees (links between issues), and one of each kind of state."""
    want = {"CRY-1583", "CRY-1510", "CRY-1584"}
    seen = set()
    out = []
    for fp in sorted(os.listdir(os.path.join(root, "registry", "results"))):
        for line in open(os.path.join(root, "registry", "results", fp), encoding="utf-8"):
            if not line.strip():
                continue
            r = json.loads(line)
            key = (r.get("status"), r.get("open_class"), r.get("kind"))
            if r["id"] in want or (key not in seen and len(out) < 14 and r.get("status") in
                                   ("open", "computed", "withdrawn", "failed", "settled", "parked", "put-in")):
                seen.add(key)
                out.append(r)
    return out


def build_fake_root(src, tmp):
    root = os.path.join(tmp, "repo")
    os.makedirs(os.path.join(root, "registry", "results"))
    for name in os.listdir(src):
        if name in ("registry",) or name.startswith("."):
            continue
        os.symlink(os.path.join(src, name), os.path.join(root, name))
    for name in ("headlines.json", "established.json"):
        if os.path.exists(os.path.join(src, "registry", name)):
            shutil.copy(os.path.join(src, "registry", name), os.path.join(root, "registry", name))
    recs = pick_records(src)
    write_recs(root, recs)
    return root, recs


def write_recs(root, recs):
    with open(os.path.join(root, "registry", "results", "test.jsonl"), "w", encoding="utf-8") as f:
        for r in recs:
            f.write(json.dumps(r, ensure_ascii=False) + "\n")


def run(root, port, *extra):
    out = io.StringIO()
    with contextlib.redirect_stdout(out):
        code = S.main(["--root", root, "--repo", REPO, "--token", "x", "--api", f"http://127.0.0.1:{port}",
                       "--pace", "0", "--max-wait", "5", *extra])
    return code, out.getvalue()


def main():
    import argparse
    ap = argparse.ArgumentParser()
    ap.add_argument("--root", default=os.path.dirname(HERE))
    src = os.path.abspath(ap.parse_args().root)
    tmp = tempfile.mkdtemp(prefix="issues-sync-test-")
    ok = []

    def check(cond, what):
        ok.append(bool(cond))
        print(("ok   " if cond else "FAIL ") + what)

    try:
        root, recs = build_fake_root(src, tmp)
        ids = [r["id"] for r in recs]
        numbers_path = os.path.join(root, "registry", "issue-numbers.json")
        stub = Stub()
        srv = ThreadingHTTPServer(("127.0.0.1", 0), make_handler(stub))
        port = srv.server_address[1]
        threading.Thread(target=srv.serve_forever, daemon=True).start()
        print(f"fake repository: {len(recs)} records ({', '.join(ids)})")

        reader = stub.add(title="A question from a reader", body="Why E8?")
        stub.add(title="A pull request", body="<!-- claim:CRY-1583 -->", pull_request={"url": "x"},
                 user={"login": "someone", "type": "User"})
        copied = stub.add(title="Copied", body=f"<!-- claim:{ids[0]} -->\nI copied the body", author_association="NONE")
        reader_before = (dict(stub.issues[reader]), dict(stub.issues[copied]))

        # 1. dry run: no request at all
        out = io.StringIO()
        with contextlib.redirect_stdout(out):
            code = S.main(["--root", root, "--repo", REPO, "--dry-run", "--api", f"http://127.0.0.1:{port}"])
        check(code == 0 and stub.requests == 0 and f"would open {len(recs)} issues" in out.getvalue(),
              "dry run: exit 0, no request, every record would be opened")

        # 2. a rate limit after the labels and 5 issues: stops cleanly, exit 0, the numbers so far written
        stub.limit_after = len({lab for r in recs for lab in S.labels_for(r)}) + 5
        code, out = run(root, port)
        nums = S.CP.load_numbers(numbers_path)
        check(code == 0 and "stopped cleanly" in out and 0 < len(nums) < len(recs),
              f"rate limit: stopped cleanly with exit 0, numbers file holds {len(nums)} of {len(recs)}")

        # 3. resume: everything opened once, the rest closed as the records say
        stub.limit_after = None
        code, out = run(root, port)
        nums = S.CP.load_numbers(numbers_path)
        ours = [it for it in stub.issues.values() if it["user"]["type"] == "Bot"]
        check(code == 0 and len(nums) == len(recs) and len(ours) == len(recs),
              f"resume: {len(ours)} issues, one per record, numbers file complete")
        bad = [rid for rid, r in zip(ids, recs)
               if (stub.issues[nums[rid]]["state"], stub.issues[nums[rid]]["state_reason"] if stub.issues[nums[rid]]["state"] == "closed" else None)
               != S.issue_state(r)]
        check(not bad, "open or closed as the records say" + (f" (wrong: {bad})" if bad else ""))
        check(all(stub.issues[nums[r["id"]]]["title"] == S.title_for(r) for r in recs), "titles `<ID>: <title>`")
        check(all(stub.issues[nums[r["id"]]]["body"].startswith(f"<!-- claim:{r['id']} -->") for r in recs), "marker first")
        check(all(sorted(stub.issues[nums[r["id"]]]["labels"]) == sorted(S.labels_for(r)) for r in recs), "labels as the records say")
        check(all(v["color"] != "ededed" or k.startswith("section: ") for k, v in stub.labels.items()), "labels created with their colours")
        b = stub.issues[nums["CRY-1583"]]["body"]
        check(f"/issues/{nums['CRY-1510']})" in b and f"/issues/{nums['CRY-1584']})" in b,
              "related records link to their issues")
        check((stub.issues[reader], stub.issues[copied]) == reader_before and
              not any(n in (reader, copied) for _, n, _ in stub.writes), "readers' issues untouched (also one with a copied marker)")
        with open(numbers_path) as f:
            txt = f.read()
        check(json.loads(txt) == nums and txt.count("\n") == len(nums) + 2, "numbers file: JSON, one id a line")

        # 4. nothing changed: no write
        w = len(stub.writes)
        code, out = run(root, port)
        check(code == 0 and len(stub.writes) == w, "no-op when nothing changed")

        # 5. edits made on GitHub are overwritten: a closed open issue, a title, an added label
        op = next(r["id"] for r in recs if S.issue_state(r)[0] == "open")
        cl = next(r["id"] for r in recs if S.issue_state(r)[0] == "closed")
        stub.issues[nums[op]].update(state="closed", state_reason="completed")
        stub.issues[nums[cl]]["title"] = "renamed by hand"
        stub.issues[nums[ids[0]]]["labels"].append("good first issue")
        w = len(stub.writes)
        code, out = run(root, port)
        new = stub.writes[w:]
        check(code == 0 and len(new) == len({nums[op], nums[cl], nums[ids[0]]}) and stub.issues[nums[op]]["state"] == "open"
              and stub.issues[nums[op]]["state_reason"] == "reopened" and stub.issues[nums[cl]]["title"] == S.title_for(
                  next(r for r in recs if r["id"] == cl)) and "good first issue" not in stub.issues[nums[ids[0]]]["labels"],
              f"manual edits overwritten in {len(new)} writes (reopened {op}, title of {cl}, labels of {ids[0]})")
        check(all(x[0] != "POST comment" for x in new), "no comment for a title, a label or a reopening")

        # 6. a record changes in the registry: open -> settled, new title
        recs2 = [dict(r) for r in recs]
        tgt = next(r for r in recs2 if r["id"] == op)
        tgt["status"], tgt["title"], tgt["open_class"], tgt["kind"] = "settled", tgt["title"] + " (settled)", None, "result"
        tgt["settled_by"] = "CRY-1510; physics.tests.test_something::test_it (ok)"
        write_recs(root, recs2)
        w = len(stub.writes)
        code, out = run(root, port)
        new = stub.writes[w:]
        it = stub.issues[nums[op]]
        patches = [x for x in new if x[0] == "PATCH"]
        check(code == 0 and len(patches) == 1 and set(patches[0][2]) >= {"title", "body", "labels", "state"}
              and it["state"] == "closed" and it["state_reason"] == "completed" and "status: settled" in it["labels"],
              "a changed record: one write with title, body, labels and state")
        # Target (the owner, 18 Dec): an issue that the registry closes says so once, in one comment naming what
        # settled it; a rewritten body gets no comment, and the comment is not repeated.
        notes = [x for x in new if x[0] == "POST comment"]
        check(len(new) == 2 and len(notes) == 1 and notes[0][1] == nums[op] and notes[0][2]["body"].startswith("Settled in the registry by")
              and "CRY-1510" in notes[0][2]["body"] and "test_something::test_it" in notes[0][2]["body"]
              and new.index(notes[0]) > new.index(patches[0]),
              "a record that closes: one comment after the close, naming what settled it")
        w = len(stub.writes)
        code, out = run(root, port)
        check(code == 0 and len(stub.writes) == w, "the closing comment is not repeated")

        # 7. a lost entry and a wrong entry in the numbers file: found again by the marker, no new issue
        nums2 = dict(nums)
        del nums2[ids[1]]
        nums2[ids[2]] = reader
        S.save_numbers(numbers_path, nums2)
        w, n_issues = len(stub.writes), len(stub.issues)
        code, out = run(root, port)
        check(code == 0 and len(stub.writes) == w and len(stub.issues) == n_issues and S.CP.load_numbers(numbers_path) == nums,
              "numbers file repaired from the markers, nothing opened twice, the reader's issue not taken")

        # 8. a short retry-after is waited out; the run goes on
        tgt["title"] += " again"
        write_recs(root, recs2)
        stub.fail = [(403, {"Retry-After": "1"}, "You have exceeded a secondary rate limit.")]
        w = len(stub.writes)
        code, out = run(root, port)
        check(code == 0 and "waiting 1 s" in out and len(stub.writes) == w + 1 and "stopped" not in out,
              "short retry-after: waited, then done")

        # 9. an exhausted quota (x-ratelimit-remaining 0, reset in an hour): stops cleanly
        tgt["title"] += " and again"
        write_recs(root, recs2)
        import time as _t
        stub.fail = [(403, {"x-ratelimit-remaining": "0", "x-ratelimit-reset": str(int(_t.time()) + 3600)}, "API rate limit exceeded")]
        code, out = run(root, port)
        check(code == 0 and "stopped cleanly" in out, "exhausted quota: stopped cleanly, exit 0")
        code, out = run(root, port)
        check(code == 0 and "stopped" not in out and stub.issues[nums[op]]["title"] == S.title_for(tgt), "and the next run finishes it")

        # 10. a write budget: stops cleanly after N writes; a fresh repository resumes over several runs
        stub2 = Stub()
        srv2 = ThreadingHTTPServer(("127.0.0.1", 0), make_handler(stub2))
        threading.Thread(target=srv2.serve_forever, daemon=True).start()
        os.remove(numbers_path)
        runs = 0
        while True:
            runs += 1
            code, out = run(root, srv2.server_address[1], "--max-writes", "7")
            if code != 0 or "stopped" not in out or runs > 20:
                break
        nums3 = S.CP.load_numbers(numbers_path)
        check(code == 0 and runs > 2 and len(nums3) == len(recs) and len(stub2.issues) == len(recs),
              f"write budget of 7: stopped cleanly each time, done in {runs} runs, no duplicate")
        srv.shutdown()
        srv2.shutdown()
    finally:
        shutil.rmtree(tmp, ignore_errors=True)
    print(f"\n{sum(ok)} of {len(ok)} checks passed")
    return 0 if all(ok) else 1


if __name__ == "__main__":
    sys.exit(main())
