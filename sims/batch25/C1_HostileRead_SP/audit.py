"""Mechanical audit of all Batch 25 deliverables (Lean, axioms, sims, notes).
Mixed sides (verification harness).
"""
import sys, os, glob, re, json
sys.dont_write_bytecode = True

ROOT = "<local-path>"
LEAN_DIR = os.path.join(ROOT, "Physics/Attach/Batch25")
LEAN_BUILD_DIR = os.path.join(ROOT, ".lake/build/lib/lean/Physics/Attach/Batch25")
SIMS_DIR = os.path.join(ROOT, "sims/batch25")
NOTES_DIR = os.path.join(ROOT, "notes/batch25")
ALLOWED_AXIOMS = {"propext", "Classical.choice", "Quot.sound"}

# Map each Lean-backed note prefix to its Lean file:
LEAN_MAP = {
    "S1_TheSquareOfTheCopies": "TheSquareOfTheCopies",
    "S2_TheLadderOfFour": "TheLadderOfFour",
    "S3_TheJoint": "TheJoint",
    "S4_WhichTurnOfFour": "WhichTurnOfFour",
    "S5_TheTickIsTheSquareTimesTheRest": "TheTickIsTheSquareTimesTheRest",
    "S6_TheOrderOfTheNine": "TheOrderOfTheNine",
    "S7_BitsRoundTheSquare": "BitsRoundTheSquare",
    "S8_TheFrameIsALoop": "TheFrameIsALoop",
    "S9_TheSquareOnTheStack": "TheSquareOnTheStack",
    "P1_ProductsAndRemainder": "ProductsAndRemainder",
    "P2_TheGenerationIsTheDaySum": "TheGenerationIsTheDaySum",
    "P3_TheLadderDiesAtSix": "TheLadderDiesAtSix",
    "P4_KindAndCopy": "KindAndCopy",
    "P5_ReadingA": "ReadingA",
    "P6_TheRemainderAsTime": "TheRemainderAsTime",
    "T1_OnePlusOne": "OnePlusOne",
    "T2_TwoPlusOne": "TwoPlusOne",
    "T3_ThreePlusOne": "ThreePlusOne",
    "T4_FourToEight": "FourToEight",
    "T5_FourSubframesAtNine": "FourSubframesAtNine",
    "B1_BothSquaresCommute": "BothSquaresCommute",
    "B2_TriangleAndJoint": "TriangleAndJoint",
    "B3_TheFourHundredAndEighty": "TheFourHundredAndEighty",
}

PYTHON_ITEMS = [
    "S1_TheSquareOfTheCopies", "S2_TheLadderOfFour", "S3_TheJoint", "S4_WhichTurnOfFour",
    "S5_TheTickIsTheSquareTimesTheRest", "S6_TheOrderOfTheNine", "S7_BitsRoundTheSquare",
    "S8_TheFrameIsALoop", "S9_TheSquareOnTheStack",
    "P1_ProductsAndRemainder", "P2_TheGenerationIsTheDaySum", "P5_ReadingA",
    "P6_TheRemainderAsTime", "P7_WhatDiffersBetweenTheCopies",
    "T1_OnePlusOne", "T2_TwoPlusOne", "T3_ThreePlusOne", "T4_FourToEight", "T5_FourSubframesAtNine",
    "B1_BothSquaresCommute", "B2_TriangleAndJoint", "B3_TheFourHundredAndEighty", "B4_TheOtherFourNodes",
    "R1_RowOfSevenAndThreeAndFourth", "R2_LongArmsRing", "R3_RingOfFiveVsSquareOfFour",
    "O1_TheSquareAsNullDirections", "O2_BothSquaresTogether", "O3_PositionAndChargeOneCount",
    "O4_WhatTheObserverAdds", "O5_ThreeEighthsThroughTheHinge", "O6_TheLadderAmplified",
    "C3_HostileRead_OAndProposal",
]

NOTE_PREFIXES = {
    "S": "Machine side", "P": "Machine side", "T": "Machine side", "B": "Machine side", "R": "Machine side",
    "O": "Observer side (a reading).",
    "A": "Mixed sides", "C": "Mixed sides",
}

def main():
    failures = []
    # 1. Lean files & .olean & axioms.txt:
    lean_files = sorted(glob.glob(os.path.join(LEAN_DIR, "*.lean")))
    print(f"Found {len(lean_files)} Lean files in Batch25.")
    for item, mod in sorted(LEAN_MAP.items()):
        lp = os.path.join(LEAN_DIR, mod + ".lean")
        if not os.path.exists(lp):
            failures.append(f"MISSING LEAN: {lp}")
            continue
        txt = open(lp).read()
        if "/-! **Rests on:** TOWER, MATH. (Names: `PREMISES.md`.) -/" not in txt:
            failures.append(f"BAD HEADER: {mod}.lean")
        # strip comments when searching sorry/axiom/native_decide? Check whole file lines outside /- -/ or regex word boundaries:
        code_no_block = re.sub(r"/-.*?-/", "", txt, flags=re.S)
        code_lines = [l.split("--")[0] for l in code_no_block.splitlines()]
        code = "\n".join(code_lines)
        if re.search(r"\bsorry\b", code):
            failures.append(f"SORRY FOUND: {mod}.lean")
        if re.search(r"^\s*axiom\b", code, re.M):
            failures.append(f"CUSTOM AXIOM FOUND: {mod}.lean")
        if re.search(r"\bnative_decide\b", code):
            failures.append(f"NATIVE_DECIDE FOUND: {mod}.lean")
        olean = os.path.join(LEAN_BUILD_DIR, mod + ".olean")
        if not os.path.exists(olean):
            failures.append(f"NOT BUILT (.olean missing): {mod}.olean")
        axp = os.path.join(SIMS_DIR, item, "axioms.txt")
        if not os.path.exists(axp) or not open(axp).read().strip():
            failures.append(f"AXIOMS MISSING: {item}/axioms.txt")
        else:
            ax_txt = open(axp).read()
            # Check all axioms used:
            for m in re.finditer(r"depends on axioms: \[(.*?)\]", ax_txt, re.S):
                axs = {x.strip() for x in m.group(1).split(",") if x.strip()}
                extra = axs - ALLOWED_AXIOMS
                if extra:
                    failures.append(f"NON-STANDARD AXIOM in {item}: {extra}")
            # Verify every cited theorem name from matching note exists in axioms.txt:
            thms = set(re.findall(r"^theorem\s+([A-Za-z0-9_]+)", txt, re.M))
            note_p = os.path.join(NOTES_DIR, item + ".md")
            if os.path.exists(note_p):
                note_txt = open(note_p).read()
                cited = set(re.findall(r"`([A-Za-z0-9_]+)`", note_txt)) & thms
                for t in sorted(cited):
                    if f".{t}'" not in ax_txt and f"'{t}'" not in ax_txt:
                        failures.append(f"UNCERTIFIED CITED THEOREM in {item}: {t}")

    # 2. Python sims checks:
    for item in PYTHON_ITEMS:
        rp = os.path.join(SIMS_DIR, item, "run.py")
        jp = os.path.join(SIMS_DIR, item, "results.json")
        ln = os.path.join(SIMS_DIR, item, "lab_notes.md")
        for p, kind in [(rp, "run.py"), (jp, "results.json"), (ln, "lab_notes.md")]:
            if not os.path.exists(p):
                failures.append(f"MISSING SIM FILE: {item}/{kind}")
        if os.path.exists(rp) and "dont_write_bytecode" not in open(rp).read():
            failures.append(f"NO dont_write_bytecode in {item}/run.py")

    # 3. Notes checks (exclude prompt docs the reviewer-PROMPT.md, QUEUE.md, SEEDS.md):
    skip_docs = {"the reviewer-PROMPT.md", "QUEUE.md", "SEEDS.md"}
    note_files = sorted(p for p in glob.glob(os.path.join(NOTES_DIR, "*.md")) if os.path.basename(p) not in skip_docs)
    print(f"Found {len(note_files)} deliverable notes in notes/batch25/.")
    for np in note_files:
        bn = os.path.basename(np)
        txt = open(np).read()
        lines = txt.splitlines()
        head4 = "\n".join(lines[:5])
        if "—" in txt:
            failures.append(f"EM-DASH FOUND in {bn}")
        if "only a reading" in txt.lower():
            failures.append(f"'only a reading' FOUND in {bn}")
        for l in lines:
            if l.startswith("#") and "(a reading)" in l:
                failures.append(f"HEADING HAS (a reading) in {bn}: {l}")
        if bn not in ("REGISTER.md", "SUMMARY.md"):
            expected_side = NOTE_PREFIXES.get(bn[0], "")
            if expected_side and expected_side not in head4:
                failures.append(f"WRONG/MISSING SIDE LABEL in {bn} (expected '{expected_side}')")
            if "Bourbaki 1..8" not in head4:
                failures.append(f"MISSING INDEXING LINE in {bn}")
            if "reproduced:" not in txt[:800] or "new:" not in txt[:800]:
                failures.append(f"MISSING reproduced:/new: in {bn}")
            if "As a hostile reader would put it:" not in txt[-900:]:
                failures.append(f"MISSING hostile-reader ending in {bn}")
        elif bn == "REGISTER.md":
            if "Mixed sides" not in head4:
                failures.append("MISSING Mixed sides in REGISTER.md")
        elif bn == "SUMMARY.md":
            if "Mixed sides" not in head4:
                failures.append("MISSING Mixed sides in SUMMARY.md")

    print(f"Total audit failures: {len(failures)}")
    for f in failures:
        print("  FAIL:", f)
    sys.exit(1 if failures else 0)

if __name__ == "__main__":
    main()
