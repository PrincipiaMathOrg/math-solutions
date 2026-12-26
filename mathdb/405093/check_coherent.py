"""Audit the coherent path development with Lake in the pinned mathdb project.

Run from mathdb via python 405093/check_coherent.py. A copy allows access to
private lemmas. The checks restate the input rows and both output inequalities.
"""
import re
import subprocess
from pathlib import Path
from tempfile import TemporaryDirectory

ROOT = Path(__file__).resolve().parents[1]
SOURCE = ROOT / "Principia" / "MathDB" / "Problem405093Coherent.lean"
NS = "Principia.MathDB.P405093.Coherent"
ALLOWED = {"propext", "Classical.choice", "Quot.sound"}
CHECK = """
namespace Principia.MathDB.P405093.Coherent
open Polynomial

example : row 0 = ⟨X^4 + 2*X^3, X^4, 2*X^4 + 2*X^3⟩ := rfl
example (m : ℕ) : row (m + 1) =
    ⟨X*(row m).T + (1+X)*(row m).Q + (1+X)*(row m).C,
     (1+X)*(row m).Q + X*(row m).C,
     (X+X^2)*(row m).T + (1+X)*(row m).C⟩ := rfl
example (m : ℕ) : total m = (row m).T + (row m).Q + (row m).C := rfl
example (m k : ℕ) :
    (total m).coeff k * (total m).coeff (k+2) ≤ (total m).coeff (k+1)^2 :=
  poullot m k
example (d l : ℕ) (hd : 4 ≤ d) (h1 : 3 ≤ l) (h2 : l ≤ (3*(d-1))/2) :
    (total (d-4)).coeff (l-1) * (total (d-4)).coeff (l+1) <
      (total (d-4)).coeff l ^ 2 := by
  have hc := poullot_strict (d-4) (l-1) (by omega) (by omega)
  rw [show l-1+2 = l+1 by omega, show l-1+1 = l by omega] at hc
  exact hc

end Principia.MathDB.P405093.Coherent
"""


def inventory(text):
    namespaces = []
    for line in text.splitlines():
        if line.startswith("namespace "):
            namespaces.append(line.split()[1])
        if line.startswith("end ") and namespaces and line.split()[1] == namespaces[-1]:
            namespaces.pop()
        match = re.match(r"^(?:private )?(?:lemma|theorem|def|abbrev|structure|inductive) ([\w.]+)", line)
        if match:
            yield ".".join(namespaces + [match[1]])


def main():
    text = SOURCE.read_text(encoding="utf8")
    names = list(inventory(text))
    if len(names) != 159 or len(set(names)) != len(names):
        raise RuntimeError("Review the declaration inventory.")
    if re.search(r"\b(sorry|admit|native_decide|axiom|unsafe)\b", text):
        raise RuntimeError("Review the proof source.")
    queries = "\n".join("#print axioms "+name for name in names)
    with TemporaryDirectory(dir=ROOT) as tmp:
        copy = Path(tmp)/"AuditCoherent.lean"
        copy.write_text(text+"\n"+CHECK+"\n"+queries+"\n", encoding="utf8")
        result = subprocess.run(["lake", "env", "lean", "-j", "3", str(copy)],
                                cwd=ROOT, encoding="utf8", stdout=subprocess.PIPE,
                                stderr=subprocess.STDOUT, check=False)
        if result.returncode:
            raise RuntimeError(result.stdout[:2500])
    seen = set()
    pattern = r"'([^']+)' (?:depends on axioms:\s*\[([^]]*)\]|does not depend on any axioms)"
    for raw_name, axioms in re.findall(pattern, result.stdout):
        name = NS+"."+raw_name.split(NS+".")[-1]
        used = {a.strip() for a in axioms.split(",") if a.strip()}
        if name in seen or not used <= ALLOWED:
            raise RuntimeError(f"Unexpected result for {raw_name}: {sorted(used)}")
        if name in {NS+".poullot", NS+".poullot_strict"}:
            print(name, sorted(used))
        seen.add(name)
    if seen != set(names):
        raise RuntimeError(f"Unmatched names: {seen ^ set(names)}")
    print(f"All {len(seen)} named declarations use only the allowed standard axioms.")
    print("Original rows, output and two coefficient statements checked.")


if __name__ == "__main__":
    main()
