"""The full run says by itself where it stalls, and stops (18 Dec, after a full run sat silent for eight hours).

Targets, each stated on throwaway modules written to a temporary folder and run by physics.tests.run_all in a process of
its own (so the limits here are a second or two):
  a. before a test starts, its `start <label> <test>` line is in the output, flushed: a log read at any moment ends with
     the test that is running;
  b. a test that loops for ever in Python is stopped at its limit: every thread's stack and a
     `STALL <label> <test> after <s> s` line are in the output and the exit code is not 0;
  c. the same for a loop that never comes back to the interpreter (sum(range(10**12)) holds the interpreter's lock, so
     no Python thread and no Python signal handler can run);
  d. a level-2 module (`LEVEL = 2`, as tools/commit.py's module_level reads it) is not run by default, is listed in one
     line at the end, and is run with `--level 2` (the flag of tools/levels.py);
  e. a knock sweep's child (tools/knock_sweeps.py's run_child) that outlives its timeout is stopped and reported as a
     failure naming it.
  f. a test that leaves the ledger changed (a setting set and not put back) is a FAIL naming the setting, and the run
     puts the ledger back, so the next test starts from the settings the run started with (the stall of 18 Dec: one
     override that did not give back what it took switched the disk cache off for every test after it).
A module's own TIME_LIMIT is its tests' limit (b states it once with --limit and once with TIME_LIMIT).

Run:  PYTHONPATH=src/python python -m physics.tests.test_run_all
"""
from __future__ import annotations

import os
import pathlib
import subprocess
import sys
import tempfile
import time

from physics.tests.targets import run_module

SRC = str(pathlib.Path(__file__).resolve().parents[2])
SOON = 30  # number: seconds; a stopped throwaway run is back well inside this (importing run_all takes about five)
DRIVER = ("import importlib, sys\n"
          "sys.path.insert(0, sys.argv[1])\n"
          "from physics.tests import run_all\n"
          "mods = tuple((n, importlib.import_module(n)) for n in sys.argv[2].split(','))\n"
          "sys.exit(run_all.main(sys.argv[3:], modules=mods))\n")


def _start(sources: dict[str, str], *flags: str) -> tuple[subprocess.Popen[str], tempfile.TemporaryDirectory[str]]:
    """run_all on throwaway modules {name: source}, in a process of its own; stdout and stderr in one pipe."""
    tmp = tempfile.TemporaryDirectory()
    for name, src in sources.items():
        (pathlib.Path(tmp.name) / f"{name}.py").write_text(src, encoding="utf-8")
    env = dict(os.environ, PYTHONPATH=SRC)
    env.pop("PYTHONUNBUFFERED", None)
    proc = subprocess.Popen([sys.executable, "-c", DRIVER, tmp.name, ",".join(sources), *flags], env=env, text=True,
                            stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
    return proc, tmp


def _run(sources: dict[str, str], *flags: str) -> tuple[int, str, float]:
    """(exit code, output, seconds); a run that is not back after SOON seconds is killed and fails the test."""
    proc, tmp = _start(sources, *flags)
    t0 = time.monotonic()
    try:
        out, _ = proc.communicate(timeout=SOON)
    except subprocess.TimeoutExpired:
        proc.kill()
        out, _ = proc.communicate()
        raise AssertionError(f"run_all did not stop within {SOON} s:\n{out[-2000:]}") from None
    finally:
        tmp.cleanup()
    return proc.returncode, out, time.monotonic() - t0


def test_the_start_line_is_out_before_the_test_ends() -> None:
    """a. The line `start <label> <test>` is read from the pipe while the test still runs: the test waits for a file
    that this test writes only after it has read the line."""
    with tempfile.TemporaryDirectory() as gate:
        go = pathlib.Path(gate) / "go"
        src = ("import pathlib, time\n"
               "def test_waits() -> None:\n"
               f"    while not pathlib.Path({str(go)!r}).exists():\n"
               "        time.sleep(0.05)\n")
        proc, tmp = _start({"throwaway_waits": src})
        try:
            assert proc.stdout is not None
            seen = []
            for line in proc.stdout:                    # blocks until run_all's lines arrive; SOON bounds the test below
                seen.append(line.rstrip("\n"))
                if line.startswith("start "):
                    break
            assert seen and seen[-1] == "start throwaway_waits test_waits", seen
            assert proc.poll() is None and not any(s.startswith("ok") for s in seen)
            go.write_text("go")
            rest, _ = proc.communicate(timeout=SOON)
            assert proc.returncode == 0 and "ok    paper     test_waits" in rest, rest
        finally:
            proc.kill()
            tmp.cleanup()


def _stopped(body: str, name: str, *flags: str, head: str = "") -> None:
    rc, out, dt = _run({"throwaway_stall": f"{head}def {name}() -> None:\n{body}"}, *flags)
    assert rc != 0, (rc, out)
    lines = out.splitlines()
    assert "start throwaway_stall " + name in lines, out
    stall = [s for s in lines if s.startswith("STALL ")]
    assert stall == [f"STALL throwaway_stall {name} after 1 s"], out
    assert "most recent call first" in out and f"in {name}" in out and "throwaway_stall.py" in out, out   # the stack
    assert not any(s.startswith("ok") for s in lines) and "passed" not in out, out                        # it ended there
    assert dt < SOON


def test_a_python_loop_is_stopped_at_its_limit_and_named_with_its_stack() -> None:
    """b. `while True: pass` under --limit 1, and under the module's own TIME_LIMIT = 1 with no flag."""
    _stopped("    while True:\n        pass\n", "test_loops_in_python", "--limit", "1")
    _stopped("    while True:\n        pass\n", "test_loops_under_its_own_limit", head="TIME_LIMIT = 1\n")


def test_a_loop_that_never_returns_to_the_interpreter_is_stopped_and_named() -> None:
    """c. sum(range(10**12)) never gives the interpreter's lock back (hours of one C call); it is stopped all the same,
    with its stack and its STALL line."""
    _stopped("    sum(range(10**12))\n", "test_loops_in_c", "--limit", "1")


def test_a_level_two_module_is_left_out_by_default_listed_and_run_when_asked() -> None:
    """d. Two modules, one stating LEVEL = 2: by default only the level-1 module runs and the last lines name the other;
    with --level 2 both run and nothing is listed."""
    mods = {"throwaway_one": "def test_one() -> None:\n    pass\n",
            "throwaway_two": "LEVEL = 2  # a throwaway\ndef test_two() -> None:\n    pass\n"}
    rc, out, _ = _run(mods)
    assert rc == 0 and "test_one" in out and "test_two" not in out, out
    listed = [s for s in out.splitlines() if s.startswith("level 2 not run")]
    assert listed == ["level 2 not run (1): throwaway_two   (ask with --level 2)"], out
    rc, out, _ = _run(mods, "--level", "2")
    assert rc == 0 and "start throwaway_two test_two" in out and "not run" not in out, out


def test_a_knock_child_past_its_timeout_is_stopped_and_reported_by_name() -> None:
    """e. A child that sleeps a minute under a timeout of one second: run_child is back at once, its marks hold one FAIL
    whose name says the module, the knock-out and the timeout, and both sweeps' checks refuse a table holding it."""
    import importlib.util
    import pathlib

    tool_path = pathlib.Path(__file__).resolve().parents[4] / "tools" / "knock_sweeps.py"
    spec = importlib.util.spec_from_file_location("tools_knock_sweeps", tool_path)
    assert spec is not None and spec.loader is not None
    KS = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(KS)

    assert KS.CHILD_TIMEOUT == 600
    t0 = time.monotonic()
    got = KS.run_child([sys.executable, "-c", "import time; time.sleep(60)"], dict(os.environ), "throwaway.sleeps",
                       "raster", timeout=1)
    assert time.monotonic() - t0 < 10
    assert got == {"<timeout:throwaway.sleeps:raster:1s>": "FAIL"}, got
    ok = KS.run_child([sys.executable, "-c", "print('ok test_x')"], dict(os.environ), "throwaway.ok", "none", timeout=20)
    assert ok == {"test_x": "ok"}, ok
    table = {"all": {"a": ["test_y: ok -> FAIL"], "b": []}, "raster": {"a": [f"{k}: None -> FAIL" for k in got], "b": []}}
    for check, t in ((KS.check_knock_out_table, table),
                     (KS.check_sweep, {"a": {"reached": [], "red": [f"{k}: None -> FAIL" for k in got], "stopped": [],
                                             "other": []}, "b": {"reached": [], "red": [], "stopped": [], "other": []}})):
        try:
            check(t)                                    # type: ignore[arg-type]
        except AssertionError as e:
            assert "throwaway.sleeps" in str(e), e
        else:
            raise AssertionError(f"{check.__name__} passed a table with a timed-out child")


def test_a_test_that_leaves_a_setting_changed_fails_and_the_ledger_is_put_back() -> None:
    """f. The first test sets a switch and does not put it back: FAIL, the setting named. The second, run after it,
    reads the default again and passes; the run's exit code is not 0."""
    src = ("from physics import config\n"
           "def test_a_leaves_a_setting_changed() -> None:\n"
           "    config.set('meeting_weights', 'wave')\n"
           "def test_b_reads_the_default() -> None:\n"
           "    assert config.get('meeting_weights') == config.DEFAULTS['meeting_weights'].value\n")
    rc, out, _ = _run({"throwaway_leak": src})
    lines = out.splitlines()
    bad = [s for s in lines if s.startswith("FAIL") and "test_a_leaves_a_setting_changed" in s]
    assert len(bad) == 1 and "left the ledger changed: meeting_weights" in bad[0], out
    assert any(s.startswith("ok") and "test_b_reads_the_default" in s for s in lines), out
    assert rc != 0, (rc, out)


def test_importing_run_all_does_not_eagerly_import_test_modules() -> None:
    """g. Importing physics.tests.run_all does not eagerly import test modules (e.g. test_scoreboard); accessing
    run_all.MODULES loads and returns the full module tuple including test_scoreboard."""
    code = (
        "import sys\n"
        "from physics.tests import run_all\n"
        "assert 'physics.tests.observer.test_scoreboard' not in sys.modules, 'test_scoreboard imported eagerly'\n"
        "mods = run_all.MODULES\n"
        "assert any(m.__name__ == 'physics.tests.observer.test_scoreboard' for _, m in mods)\n"
    )
    env = dict(os.environ, PYTHONPATH=SRC)
    proc = subprocess.run([sys.executable, "-c", code], env=env, text=True, capture_output=True, timeout=SOON)
    assert proc.returncode == 0, proc.stdout + proc.stderr


def main() -> int:
    return run_module(globals())


if __name__ == "__main__":
    sys.exit(main())
