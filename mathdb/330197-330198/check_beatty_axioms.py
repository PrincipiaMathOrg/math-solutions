"""Check the named results of Problem330197Sharp in Principia's pinned Lake project.

Run from mathdb after building Principia.MathDB.Problem330197Sharp.
Lean checks the queries in a temporary copy to make private names accessible.
"""
from pathlib import Path
import re
import subprocess
from tempfile import TemporaryDirectory

ROOT = Path(__file__).resolve().parents[1]
SOURCE = ROOT / "Principia" / "MathDB" / "Problem330197Sharp.lean"
NS = "Principia.MathDB.P330197"
ALLOWED = {"propext", "Classical.choice", "Quot.sound"}
CONTRACT = """
namespace Principia.MathDB.P330197
example : Identity := beatty_identity
example : Conjecture1 := polanco_conjecture1
example (a b : ℝ) (ia : Irrational a) (ib : Irrational b) (ha : 1 < a) (hb : 1 < b) :
    |E a b| < 2 * Real.log 2 := beatty_strict_bound a b ia ib ha hb
example (c : ℝ) (hc : c < 2 * Real.log 2) :
    ∃ a b : ℝ, Irrational a ∧ Irrational b ∧ 1 < a ∧ 1 < b ∧
      1 / a + 1 / b = 1 ∧ c < E a b := beatty_approach c hc
example :
    sSup {v | ∃ a b : ℝ, Irrational a ∧ Irrational b ∧ 1 < a ∧ 1 < b ∧ v = |E a b|} =
      2 * Real.log 2 := beatty_optimal.1
example :
    sSup {v | ∃ a b : ℝ, Irrational a ∧ Irrational b ∧ 1 < a ∧ 1 < b ∧
      1 / a + 1 / b = 1 ∧ v = |E a b|} = 2 * Real.log 2 := beatty_optimal.2.2.1
example :
    let a := 2 - Real.sqrt 2 / 100
    let b := a / (a - 1)
    Irrational a ∧ Irrational b ∧ 1 < a ∧ 1 < b ∧ 1 / a + 1 / b = 1 ∧
      50579 / 49000 < E a b := beatty_explicit_counterexample
end Principia.MathDB.P330197
"""


def inventory(text):
    namespace = None
    for line in text.splitlines():
        if line.startswith("namespace "):
            namespace = line.split()[1]
        if line.startswith("end "):
            namespace = None
        match = re.match(
            r"^(?:private )?(?:noncomputable )?(?:def|theorem|lemma) ([\w.]+)", line)
        if match:
            if namespace not in (NS, NS + ".Sharp"):
                raise RuntimeError(f"Unexpected namespace for {line}")
            yield namespace + "." + match[1]


def main():
    text = SOURCE.read_text(encoding="utf-8")
    names = list(inventory(text))
    if len(names) != 63 or len(set(names)) != len(names):
        raise RuntimeError("Review the declaration inventory before auditing this revision.")
    queries = "\n".join("#print axioms " + name for name in names)
    with TemporaryDirectory(dir=ROOT) as tmp:
        copy = Path(tmp) / "Audit330197Sharp.lean"
        copy.write_text(text + "\n" + CONTRACT + "\n" + queries + "\n", encoding="utf-8")
        result = subprocess.run(
            ["lake", "env", "lean", str(copy)], cwd=ROOT, encoding="utf-8",
            stdout=subprocess.PIPE, stderr=subprocess.STDOUT, check=False)
    if result.returncode:
        raise RuntimeError(result.stdout)
    seen = set()
    # Lean can wrap long axiom lists and private names across several lines.
    pattern = r"'([^']+)' (?:depends on axioms:\s*\[([^]]*)\]|does not depend on any axioms)"
    for raw_name, axioms in re.findall(pattern, result.stdout):
        name = NS + "." + raw_name.split(NS + ".")[-1]
        used = {a.strip() for a in axioms.split(",") if a.strip()}
        if name in seen or not used <= ALLOWED:
            raise RuntimeError(f"Unexpected result for {raw_name}: {sorted(used)}")
        seen.add(name)
    if seen != set(names):
        raise RuntimeError(f"Unmatched names: {seen ^ set(names)}\n{result.stdout}")
    print(f"All {len(seen)} declarations use only the allowed standard axioms.")
    print("All seven statement checks passed.")


if __name__ == "__main__":
    main()
