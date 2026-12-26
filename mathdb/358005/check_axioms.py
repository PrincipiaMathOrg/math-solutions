"""Check the declared axiom footprints of Problem358005 in the pinned Lake project.

Run from mathdb with python 358005/check_axioms.py after building the module.
The temporary copy includes the queries in the same file to cover private names.
"""
from pathlib import Path
import re
import subprocess
from tempfile import TemporaryDirectory

ROOT = Path(__file__).resolve().parents[1]
SOURCE = ROOT / "Principia" / "MathDB" / "Problem358005.lean"
NS = "Principia.MathDB.P358005"
ALLOWED = {"propext", "Classical.choice", "Quot.sound"}


def main():
    text = SOURCE.read_text(encoding="utf-8")
    # Declaration forms used in this module, including private auxiliaries.
    names = re.findall(
        r"^(?:@\[simp\] )?(?:private )?(?:noncomputable )?(?:def|theorem) ([\w.]+)",
        text, re.MULTILINE)
    if len(names) != 45 or len(set(names)) != len(names):
        raise RuntimeError("Review the declaration inventory before auditing this revision.")
    queries = "\n".join("#print axioms " + name for name in names)
    with TemporaryDirectory(dir=ROOT) as tmp:
        copy = Path(tmp) / "Audit358005.lean"
        copy.write_text(
            text + f"\nnamespace {NS}\n{queries}\nend {NS}\n", encoding="utf-8")
        result = subprocess.run(
            ["lake", "env", "lean", str(copy)], cwd=ROOT, encoding="utf-8",
            stdout=subprocess.PIPE, stderr=subprocess.STDOUT, check=False)
    if result.returncode:
        raise RuntimeError(result.stdout)
    seen = set()
    # Lean wraps longer private names across several lines.
    for line in re.sub(r",\s+", ", ", result.stdout).splitlines():
        m = re.fullmatch(r"'([^']+)' (?:depends on axioms: \[(.*)\]|does not depend on any axioms)", line)
        if not m:
            continue
        name = m[1].split(NS + ".")[-1]
        axioms = set(m[2].split(", ")) if m[2] else set()
        if name in seen or not axioms <= ALLOWED:
            raise RuntimeError(line)
        seen.add(name)
    if seen != set(names):
        raise RuntimeError(f"Unmatched names: {seen ^ set(names)}\n{result.stdout}")
    print(f"All {len(seen)} declarations use only the allowed standard axioms.")


if __name__ == "__main__":
    main()
