"""One commit's touched tests at a time on the machine (tools/commit.py machine_test_lock).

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


def main() -> int:
    test_a_second_commit_waits_its_turn()
    print("ok test_a_second_commit_waits_its_turn")
    return 0


if __name__ == "__main__":
    sys.exit(main())
