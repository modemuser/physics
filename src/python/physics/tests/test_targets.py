"""Test-driven physics (procedure, rule 14, 15 Dec): a target the package does not reach is an expected failure that
states the target (tests/targets.py), never a passing test that asserts the miss.

The guard reads every test module: a test_ function whose docstring speaks of a published or measured target AND of a
miss must carry @expected_failure. Tests written before the rule are listed in OLDER with what they owe; the list only
shrinks (an entry that no longer trips the guard must be removed)."""
from __future__ import annotations

import ast
import pathlib
import re
import sys

from physics.tests.targets import expected_failure, run_module

HERE = pathlib.Path(__file__).resolve().parent
MISS = re.compile(r"\bFAILS\b|\bdoes not reach\b|\bdisagree|\bnot the hierarchy\b|\bnothing to match\b|\bnot reached\b"
                  r"|\bmisses\b|\bdoes not match\b|\bis not the measured\b", re.I)
TARGET = re.compile(r"measured|published|target|PDG|CODATA|NIST|IAEA|Planck", re.I)

# written before rule 14; each owes a split into a passing fact and an expected-failure target (or a 'hit within' wording)
OLDER = {
    ("atoms/test_valence.py", "test_the_spin_rule_holds_by_induction_and_reads_the_whole_table"),
    ("particles/test_pmns_guesses.py", "test_theta13_from_the_smallest_turn"),
    ("particles/test_quark_angle.py", "test_hits_and_misses"),
    ("modem/test_angular_momentum.py", "test_the_family_turn_is_a_third_of_a_turn_and_the_smallest_turn_guides_to_cabibbo"),
    ("nuclei/test_force.py", "test_the_swap_on_clusters_of_nucleon_roots"),
    ("nuclei/test_deformation.py", "test_owed_c_misses_where_a_layer_is_small_or_nearly_closed"),
}


def misses_written_as_passes(source: str) -> list[str]:
    """names of test_ functions in `source` that speak of a target and a miss but carry no expected-failure mark"""
    out = []
    for n in ast.parse(source).body:
        if isinstance(n, ast.FunctionDef) and n.name.startswith("test_"):
            doc = ast.get_docstring(n) or ""
            marked = any("expected_failure" in ast.unparse(d) for d in n.decorator_list)
            if MISS.search(doc) and TARGET.search(doc) and not marked:
                out.append(n.name)
    return out


def test_the_guard_sees_a_miss_written_as_a_pass() -> None:
    bad = 'def test_x():\n    """The measured masses: the split is not the hierarchy."""\n'
    good = ('@expected_failure("two and one only")\ndef test_x():\n    """Target (PDG): the measured masses come out."""\n'
            'def test_y():\n    """The package\'s split is (9 phi + 8)/5 (a fact)."""\n')
    assert misses_written_as_passes(bad) == ["test_x"]
    assert misses_written_as_passes(good) == []


def test_no_target_miss_is_written_as_a_pass() -> None:
    found = set()
    for f in sorted(HERE.rglob("test_*.py")):
        if f.name == "test_targets.py":
            continue
        found |= {(str(f.relative_to(HERE)), name) for name in misses_written_as_passes(f.read_text())}
    new = sorted(found - OLDER)
    assert new == [], f"a target miss written as a passing test (rule 14: make it @expected_failure): {new}"
    stale = sorted(OLDER - found)
    assert stale == [], f"remove from OLDER, no longer a miss written as a pass: {stale}"


def test_the_method_is_named_everywhere() -> None:
    """The method's name stands in every document of the method: METHOD, CONTRIBUTING, README, AGENTS."""
    root = HERE.parents[3]
    for name in ("METHOD.md", "CONTRIBUTING.md", "README.md", "AGENTS.md"):
        text = (root / name).read_text()
        assert "test-driven physics" in text.lower(), name
        assert "expected failure" in text.lower(), name


@expected_failure("six tests written before rule 14 still owe their split into fact and target (OLDER)")
def test_every_older_miss_is_split_into_a_fact_and_a_target() -> None:
    """Target: OLDER is empty."""
    assert not OLDER, sorted(OLDER)


def main() -> int:
    return run_module(globals())


if __name__ == "__main__":
    sys.exit(main())
