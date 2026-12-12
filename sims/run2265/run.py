"""Run 2265: Small-m fine structure limit and sign of a full turn."""

from __future__ import annotations

from pathlib import Path
import sys

ROOT = Path(__file__).resolve().parents[2]
SRC = ROOT / "src" / "python"
if str(SRC) not in sys.path:
    sys.path.insert(0, str(SRC))

from physics import spin  # noqa: E402


def main() -> int:
    data = spin.run_2265_experiments(verbose=True)
    report = spin.save_run_2265_outputs(Path(__file__).resolve().parent, data)
    print("\n" + report, end="", flush=True)
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
