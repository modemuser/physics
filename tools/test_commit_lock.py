"""One commit's touched tests at a time on the machine (tools/commit.py machine_test_lock); a hung test module is
stopped (MODULE_TIMEOUT), so no commit holds the lock for ever; the waiting commit is told who holds it.

    python tools/test_commit_lock.py
"""
from __future__ import annotations

import fcntl
import pathlib
import subprocess
import sys
import tempfile
import time

sys.path.insert(0, str(pathlib.Path(__file__).resolve().parent))
import commit  # noqa: E402


def test_a_lock_dies_with_its_commit_not_with_its_children() -> None:
    # a commit takes the lock, forks a test that hangs, and dies: the lock must be free at once
    with tempfile.TemporaryDirectory() as d:
        lock = pathlib.Path(d) / "lock"
        code = (f"import sys, os, time, pathlib; sys.path.insert(0, {str(pathlib.Path(__file__).resolve().parent)!r}); import commit\n"
                f"with commit.machine_test_lock(pathlib.Path({str(lock)!r}), wait_note=False):\n"
                "    if os.fork() == 0:\n        time.sleep(30); os._exit(0)\n"
                "    print('held', flush=True); time.sleep(0.5)\n")
        p = subprocess.Popen([sys.executable, "-c", code], stdout=subprocess.PIPE, text=True)
        assert p.stdout.readline().strip() == "held"
        p.wait()
        t0 = time.perf_counter()
        with commit.machine_test_lock(lock, wait_note=False):
            waited = time.perf_counter() - t0
        assert waited < 2.0, f"the lock outlived its commit by {waited:.1f} s (held by the hung child)"

def test_a_hung_test_module_is_stopped_and_fails() -> None:
    with tempfile.TemporaryDirectory() as d:
        pkg = pathlib.Path(d, "src"); pkg.mkdir()
        pathlib.Path(pkg, "hangs.py").write_text("import time\ntime.sleep(60)\n")
        t0 = time.perf_counter()
        mod, rc, dt, out = commit._run_one_test(("hangs", d, str(pkg)), timeout=2)
        assert rc != 0 and time.perf_counter() - t0 < 10, (rc, out)

def test_an_unknown_option_is_refused_not_read_as_a_message() -> None:
    import contextlib, io
    buf = io.StringIO()
    with contextlib.redirect_stdout(buf):
        rc = commit.main(["--help"])
    assert rc == 2 and "unknown option" in buf.getvalue(), buf.getvalue()[:200]

def test_the_waiting_commit_is_told_who_holds_the_lock() -> None:
    import contextlib, io
    with tempfile.TemporaryDirectory() as d:
        lock = pathlib.Path(d) / "lock"
        code = (f"import sys, time, pathlib; sys.path.insert(0, {str(pathlib.Path(__file__).resolve().parent)!r}); import commit\n"
                f"with commit.machine_test_lock(pathlib.Path({str(lock)!r}), wait_note=False, holder='the merge'):\n"
                "    print('held', flush=True); time.sleep(1.5)\n")
        p = subprocess.Popen([sys.executable, "-c", code], stdout=subprocess.PIPE, text=True)
        assert p.stdout.readline().strip() == "held"
        buf = io.StringIO()
        with contextlib.redirect_stdout(buf):
            with commit.machine_test_lock(lock, wait_note=True):
                pass
        p.wait()
        assert "the merge" in buf.getvalue() and str(p.pid) in buf.getvalue(), buf.getvalue()



def test_a_second_commit_waits_its_turn() -> None:
    with tempfile.TemporaryDirectory() as d:
        lock = pathlib.Path(d) / "lock"
        holder = subprocess.Popen([sys.executable, "-c", (
            "import sys, time, pathlib; sys.path.insert(0, %r); import commit\n"
            "with commit.machine_test_lock(pathlib.Path(%r), wait_note=False):\n"
            "    print('held', flush=True); time.sleep(1.5)") % (str(pathlib.Path(__file__).resolve().parent), str(lock))],
            stdout=subprocess.PIPE, text=True)
        assert holder.stdout.readline().strip() == "held"
        with open(lock, "a+") as fh:
            try:
                fcntl.flock(fh, fcntl.LOCK_EX | fcntl.LOCK_NB)
                raise AssertionError("the lock was free while another commit held it")
            except BlockingIOError:
                pass
        t0 = time.perf_counter()
        with commit.machine_test_lock(lock, wait_note=False):
            waited = time.perf_counter() - t0
        holder.wait()
        assert waited > 0.5


def test_a_commit_started_by_the_holders_own_tests_does_not_wait_for_it() -> None:
    """The train holds the lock while its tests run; a test that itself runs a commit (test_touched) is the holder's
    child and must not wait for its own parent (it hung 1200 s on 16 Dec)."""
    with tempfile.TemporaryDirectory() as d:
        lock = pathlib.Path(d) / "lock"
        child = ("import sys, pathlib; sys.path.insert(0, %r); import commit\n"
                 "with commit.machine_test_lock(pathlib.Path(%r), wait_note=False):\n"
                 "    print('inner', flush=True)") % (str(pathlib.Path(__file__).resolve().parent), str(lock))
        with commit.machine_test_lock(lock, wait_note=False):
            out = subprocess.run([sys.executable, "-c", child], capture_output=True, text=True, timeout=20)
        assert out.stdout.strip() == "inner", out.stderr


def test_a_slow_module_declares_its_own_time_limit() -> None:
    """A module that is slow, not hung (the NIST sweep: every atom H to Kr), says TIME_LIMIT = <seconds> at its top; the
    runner gives it that, every other module the default."""
    with tempfile.TemporaryDirectory() as d:
        pkg = pathlib.Path(d)
        (pkg / "slowmod.py").write_text("TIME_LIMIT = 7200  # seconds: the sweep of every atom\nimport time\n")
        (pkg / "plainmod.py").write_text("x = 1\n")
        assert commit.module_time_limit("slowmod", pkg) == 7200
        assert commit.module_time_limit("plainmod", pkg) == commit.MODULE_TIMEOUT


def test_a_merge_tests_only_what_differs_from_the_tested_branch() -> None:
    with tempfile.TemporaryDirectory() as d:
        g = lambda *a: subprocess.run(["git", "-c", "user.name=t", "-c", "user.email=t@t", *a], cwd=d, check=True, capture_output=True)
        g("init", "-q")
        pathlib.Path(d, "a.py").write_text("1\n"); pathlib.Path(d, "b.py").write_text("1\n")
        g("add", "."); g("commit", "-qm", "base"); g("branch", "tested")
        g("checkout", "-q", "tested"); pathlib.Path(d, "a.py").write_text("2\n"); g("commit", "-qam", "tested work")
        g("checkout", "-q", "-"); g("merge", "-q", "--no-commit", "--no-ff", "tested")
        pathlib.Path(d, "b.py").write_text("3\n"); g("add", "b.py")   # the merge resolves b by hand
        staged = subprocess.run(["git", "diff", "--cached", "--name-only", "HEAD"], cwd=d, capture_output=True, text=True).stdout.split()
        assert sorted(staged) == ["a.py", "b.py"], staged
        assert commit.untested_since("tested", staged, cwd=pathlib.Path(d)) == ["b.py"]
        # with both parents: a.py equals the tested side, b.py is the merge's own; c.py would equal HEAD's
        assert commit.untested_since("HEAD,tested", staged, cwd=pathlib.Path(d)) == ["b.py"]


def main() -> int:
    for name, fn in sorted(globals().items()):
        if name.startswith("test_") and name not in ("test_a_second_commit_waits_its_turn", "test_a_merge_tests_only_what_differs_from_the_tested_branch"):
            fn()
            print("ok", name)
    test_a_second_commit_waits_its_turn()
    print("ok test_a_second_commit_waits_its_turn")
    test_a_merge_tests_only_what_differs_from_the_tested_branch()
    print("ok test_a_merge_tests_only_what_differs_from_the_tested_branch")
    return 0


if __name__ == "__main__":
    sys.exit(main())
