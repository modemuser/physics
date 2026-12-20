"""One targets watch per checkout: a new watch ends the one before it (16 Dec).

Every commit that touches the package starts a watch with as many workers as the machine has cores. With many runs
committing at once, four watches ran side by side, the load passed 260 and swap 21 GB. A later watch checks a later
tree, so it covers what an earlier one would have found: the earlier one, with its workers, is ended.

    python tools/test_targets_watch.py
"""
from __future__ import annotations

import os
import pathlib
import subprocess
import sys
import tempfile
import time

sys.path.insert(0, str(pathlib.Path(__file__).resolve().parent))

import targets_watch  # noqa: E402


def _alive(pid: int) -> bool:
    try:
        os.kill(pid, 0)
    except ProcessLookupError:
        return False
    return True


def test_a_new_watch_ends_the_one_before_it_with_its_workers() -> None:
    with tempfile.TemporaryDirectory() as tmp:
        pidfile = pathlib.Path(tmp) / "watch.pid"
        # an earlier 'watch': a group leader with one worker in its group
        old = subprocess.Popen([sys.executable, "-c", "import subprocess, sys, time; targets_watch = 1; "
                                "subprocess.Popen([sys.executable, '-c', 'import time; time.sleep(60)']); time.sleep(60)"],
                               start_new_session=True)
        time.sleep(0.5)
        pidfile.write_text(f"{old.pid}\n")
        ended = targets_watch.take_the_watch(pidfile, me=os.getpid())
        assert ended == old.pid
        old.wait(timeout=10)
        time.sleep(0.3)
        group = subprocess.run(["pgrep", "-g", str(old.pid)], capture_output=True, text=True).stdout.split()
        assert not group, group
        assert pidfile.read_text().strip() == str(os.getpid())


def test_a_stale_pidfile_ends_nothing() -> None:
    with tempfile.TemporaryDirectory() as tmp:
        pidfile = pathlib.Path(tmp) / "watch.pid"
        dead = subprocess.Popen([sys.executable, "-c", "pass"])
        dead.wait()
        pidfile.write_text(f"{dead.pid}\n")
        assert targets_watch.take_the_watch(pidfile, me=os.getpid()) is None
        assert pidfile.read_text().strip() == str(os.getpid())


def test_a_pid_worn_by_another_program_is_never_touched() -> None:
    with tempfile.TemporaryDirectory() as tmp:
        pidfile = pathlib.Path(tmp) / "watch.pid"
        other = subprocess.Popen([sys.executable, "-c", "import time; time.sleep(30)"], start_new_session=True)
        try:
            pidfile.write_text(f"{other.pid}\n")
            assert targets_watch.take_the_watch(pidfile, me=os.getpid()) is None
            time.sleep(0.2)
            assert other.poll() is None
        finally:
            other.kill()
            other.wait()


def test_the_watch_never_ends_itself() -> None:
    with tempfile.TemporaryDirectory() as tmp:
        pidfile = pathlib.Path(tmp) / "watch.pid"
        pidfile.write_text(f"{os.getpid()}\n")
        assert targets_watch.take_the_watch(pidfile, me=os.getpid()) is None
        assert _alive(os.getpid())


def test_commit_takes_a_superseded_watch_as_done() -> None:
    """commit.py reads a watch ended by a later one (SIGTERM) as superseded, not as a failure."""
    src = (pathlib.Path(__file__).resolve().parent / "commit.py").read_text(encoding="utf-8")
    assert "watch.returncode == -signal.SIGTERM" in src


def main() -> int:
    for k, t in list(globals().items()):
        if k.startswith("test_"):
            t()
            print("ok", k, flush=True)
    return 0


if __name__ == "__main__":
    sys.exit(main())
