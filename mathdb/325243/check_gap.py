"""Replay the finite counterexample with the Python standard library and Lean.

Run from mathdb with python 325243/check_gap.py. The switch --integers-only
omits Lean. Verification does not require the software that found the lists.
"""
from pathlib import Path
from tempfile import TemporaryDirectory
import re
import subprocess
import sys

ROOT = Path(__file__).resolve().parents[1]
SOURCE = ROOT / 'Principia' / 'MathDB' / 'Problem325243Gap.lean'
NS = 'Principia.MathDB.Problem325243'
ALLOWED = {'propext', 'Classical.choice', 'Quot.sound'}

CHECK = """
open Polynomial
namespace Principia.MathDB.Problem325243
example : quad = 174 - 107*X + 174*X^2 := by
  unfold quad
  simp only [map_neg, C_ofNat]
  ring

example : (∀ n, (∃ F : ℝ[X], F ≠ 0 ∧ quad^155 ∣ F ∧
    F.natDegree ≤ n ∧ (∀ i, 0 ≤ F.coeff i)) ↔ 389 ≤ n) ∧
    ∃ F : ℝ[X], quad ^ 155 ∣ F ∧ F.natDegree = 389 ∧ ∀ i ≤ 389, 0 < F.coeff i :=
  exact_degree

example : ∃ θ : ℝ, 0 < θ ∧ θ < Real.pi / 2 ∧ 348 * Real.cos θ = 107 ∧
      ⌈155 * Real.pi / θ⌉₊ = 387 ∧
      (∀ F : ℝ[X], F ≠ 0 → (X^2 - C (2 * Real.cos θ) * X + 1)^155 ∣ F →
        (∀ i, 0 ≤ F.coeff i) → ⌈155 * Real.pi / θ⌉₊ + 1 < F.natDegree) ∧
      ∃ G : ℝ[X], (X^2 - C (2 * Real.cos θ) * X + 1)^155 ∣ G ∧
        G.natDegree = 389 ∧ ∀ i ≤ 389, 0 < G.coeff i :=
  additive_counterexample
end Principia.MathDB.Problem325243
"""


def read_integers(text, name):
    data = text.split('private def '+name+' : List Int := [', 1)[1].split(']', 1)[0]
    return [int(t.strip()) for t in data.split(',')]


def product(a, b):
    c = [0] * (len(a) + len(b) - 1)
    for j, x in enumerate(a):
        for h, y in enumerate(b):
            c[j+h] += x*y
    return c


def integer_test(text):
    # The power is computed first, unlike the 155 one-step passes in Lean.
    h = read_integers(text, 'lowerHalf')
    q = read_integers(text, 'upperHalf')
    w = h[::-1] + h[1:]
    q = q + q[::-1]
    p = [1]
    for _ in range(155):
        p = product(p, [174, -107, 174])
    if len(w) != 389 or min(w) <= 0 or len(p) != 311:
        raise RuntimeError('Bad separator or polynomial length.')
    for r in range(79):
        if sum(p[i]*w[r+i] for i in range(311)):
            raise RuntimeError(f'Nonzero dual sum at shift {r}.')
    f = product(p, q)
    if len(f) != 390 or min(f) <= 0:
        raise RuntimeError('Bad upper witness.')
    print('389 positive weights, 79 zero scalar products, 390 positive coefficients.')

    # S_j = 174^(j-1) sin(j theta) / sin(theta).
    prev, cur, changes = 0, 1, 0
    for j in range(2, 388):
        prev, cur = cur, 107*cur - 174**2*prev
        if cur == 0:
            raise RuntimeError(f'Unexpected angular equality at {j}.')
        changes += int(prev*cur < 0)
        if j in (386, 387) and changes != j-232:
            raise RuntimeError('Angle check failed.')
    print('The sine changes sign 154 times through 386 and 155 times through 387.')
    print('The proposed bound is 388. The weak and strict minima are both 389.', flush=True)


def audit(text):
    symbols = re.findall(r'^(?:private )?(?:noncomputable )?(?:lemma|theorem|def) ([\w.]+)',
                         text, re.M)
    if len(symbols) != 56 or len(set(symbols)) != len(symbols):
        raise RuntimeError('Check the source inventory.')
    if re.search(r'\b(sorry|admit|native_decide|axiom|unsafe)\b', text):
        raise RuntimeError('Review the proof source.')
    queries = '\n'.join('#print axioms '+NS+'.'+nm for nm in symbols)
    with TemporaryDirectory(dir=ROOT) as tmp:
        copy = Path(tmp) / 'AuditGap.lean'
        copy.write_text(text+'\n'+CHECK+'\n'+queries+'\n', encoding='utf8')
        result = subprocess.run(['lake', 'env', 'lean', '-j', '3', str(copy)],
                                cwd=ROOT, encoding='utf8', stdout=subprocess.PIPE,
                                stderr=subprocess.STDOUT, check=False)
        if result.returncode or 'warning:' in result.stdout:
            raise RuntimeError(result.stdout[:2500])
    found = set()
    pattern = r"'([^']+)' (?:depends on axioms:\s*\[([^]]*)\]|does not depend on any axioms)"
    for raw, axioms in re.findall(pattern, result.stdout):
        if NS+'.' not in raw:
            raise RuntimeError('Unexpected declaration: '+raw)
        name = raw.split(NS+'.')[-1]
        used = {s.strip() for s in axioms.split(',') if s.strip()}
        if name in found or not used <= ALLOWED:
            raise RuntimeError(f'Unexpected result for {raw}: {sorted(used)}')
        if name in ('exact_degree', 'additive_counterexample'):
            print(name, sorted(used))
        found.add(name)
    if found != set(symbols):
        raise RuntimeError(f'Unmatched declarations: {found ^ set(symbols)}')
    print(f'{len(found)} declarations checked. Quadratic and public conclusions checked.')


if __name__ == '__main__':
    source = SOURCE.read_text(encoding='utf8')
    integer_test(source)
    if sys.argv[1:] != ['--integers-only']:
        audit(source)
