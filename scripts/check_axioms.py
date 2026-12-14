"""Check the declarations listed in Audit.lean against Lean's axiom report."""
import re
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
ALLOWED = {"propext", "Classical.choice", "Quot.sound"}
REQUIRED = {"LaneEmden.Plane." + name for name in (
    "laneEmdenComplete", "thetaClassification", "centralGerm_unique",
    "thetaComparison", "thetaElementaryIff",
)}


def check(report):
    audit = (ROOT / "Audit.lean").read_text(encoding="utf-8")
    names = re.findall(r"(?m)^#print axioms ([^\s]+)[ \t]*$", audit)
    expected = set(names)
    if len(names) != len(expected) or not REQUIRED <= expected:
        raise SystemExit("Duplicate entry or missing main result in Audit.lean")
    seen = set()
    for name, deps in re.findall(
        r"'([^'\n]+)' (?:depends on axioms:\s*\[([^\]]*)\]|does not depend on any axioms)", report
    ):
        if name in seen:
            raise SystemExit(f"Duplicate report for {name}")
        seen.add(name)
        extra = {d.strip() for d in deps.split(",") if d.strip()} - ALLOWED
        if extra:
            raise SystemExit(f"{name} depends on unexpected axioms: {sorted(extra)}")
    if seen != expected:
        raise SystemExit(f"Report and audit disagree: {sorted(expected ^ seen)}")
    print(f"Checked axiom dependencies of {len(seen)} declarations.")


if __name__ == "__main__":
    if len(sys.argv) != 2:
        raise SystemExit("Usage: python3 scripts/check_axioms.py axioms.log")
    check(Path(sys.argv[1]).read_text(encoding="utf-8-sig"))
