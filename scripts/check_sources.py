"""Check for omitted modules and audit the dependencies printed by Lean."""
import pathlib
import re
import sys

allowed = {"propext", "Classical.choice", "Quot.sound"}
root = pathlib.Path("TernaryQuartics.lean")
audit = pathlib.Path("Audit.lean")
sources = set(pathlib.Path("TernaryQuartics").rglob("*.lean")) | {root}

if "--audit" in sys.argv:
    report = sys.stdin.read()
    print(report, end="")
    checks = re.findall(r"^#print axioms (\S+)", audit.read_text(), flags=re.M)
    if "TernaryQuartics.maximum_rank_seven" not in checks:
        raise SystemExit("Missing check of the main theorem")
    for ident in checks:
        name = re.escape(ident)
        found = re.search(rf"'{name}' depends on axioms:\s*\[([^\]]*)\]", report)
        if not found:
            if f"'{ident}' does not depend on any axioms" in report:
                continue
            raise SystemExit(f"No dependency report for {ident}")
        used = {x.strip() for x in found.group(1).split(",") if x.strip()}
        if used - allowed:
            raise SystemExit(f"Unexpected axioms for {ident} {sorted(used - allowed)}")
    print(f"Audited {len(checks)} declarations")
else:
    reachable = set()

    def visit(path):
        if path in reachable:
            return
        reachable.add(path)
        for module in re.findall(r"^import (TernaryQuartics\.\w+)", path.read_text(), flags=re.M):
            visit(pathlib.Path(module.replace(".", "/") + ".lean"))

    visit(root)
    if sources - reachable:
        raise SystemExit(f"Modules missing from the library {sorted(sources - reachable)}")
    forbidden = re.compile(r"\b(sorry|admit|axiom|sorryAx|native_decide|implemented_by|unsafe|opaque)\b")
    for path in sorted(sources | {audit}):
        for i, line in enumerate(path.read_text(encoding="utf-8").splitlines(), 1):
            if forbidden.search(line):
                raise SystemExit(f"{path}:{i} contains a forbidden declaration or proof shortcut")
    print(f"Checked {len(sources) + 1} Lean source files")
