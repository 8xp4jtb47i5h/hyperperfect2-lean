module

public import Mathlib.NumberTheory.Divisors

@[expose] public section

/-!
# Not every 2-hyperperfect number has the form $3^m(3^{m+1} - 2)$

The definition and statement below are copied from Formal Conjectures
(`FormalConjectures/Wikipedia/HyperperfectNumber.lean` at commit
`f606af160664c5a10952e9a957b100a1cd45bbeb`) under the Apache License 2.0.
-/

namespace HyperperfectNumber

/-- Predicate asserting that $n > 1$ is $k$-hyperperfect ($k \ge 1$):
$n = 1 + k \cdot (s(n) - 1)$ where $s(n)$ sums the proper divisors of $n$. -/
def IsHyperperfect (k n : ℕ) : Prop :=
  0 < k ∧ 1 < n ∧ n = 1 + k * ((∑ d ∈ n.properDivisors, d) - 1)

instance instDecidableRelIsHyperperfect : DecidableRel IsHyperperfect := fun k n ↦ by
  unfold IsHyperperfect
  infer_instance

/--
Not every $2$-hyperperfect integer has the form $3^m(3^{m+1} - 2)$ with $m \ge 1$ and $3^{m+1} - 2$
prime: Alexander Violette (June 2026, [OEIS A007593](https://oeis.org/A007593)) found the
four-prime-factor $2$-hyperperfect counterexample
$n = 3^{16} \cdot 129140227 \cdot 256572153302107 \cdot 225205396855537107298933866373$.
-/
theorem two_hyperperfect_characterization :
    ¬ ∀ n : ℕ, IsHyperperfect 2 n →
      ∃ m ≥ 1, (3 ^ (m + 1) - 2).Prime ∧ n = 3 ^ m * (3 ^ (m + 1) - 2) := by
  sorry

end HyperperfectNumber
