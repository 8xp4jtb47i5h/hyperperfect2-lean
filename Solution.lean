module

public import HP2

public section

/-!
# Proved solution

The statement of `Challenge.lean`, proved with Violette's number `HP2Proof.N`.
-/

namespace HyperperfectNumber

/-- Violette's number is 2-hyperperfect and not of the form `3^m (3^(m+1) - 2)`. -/
theorem two_hyperperfect_characterization :
    ¬ ∀ n : ℕ, IsHyperperfect 2 n →
      ∃ m ≥ 1, (3 ^ (m + 1) - 2).Prime ∧ n = 3 ^ m * (3 ^ (m + 1) - 2) :=
  fun H => HP2Proof.disproof fun n hn => H n hn

end HyperperfectNumber
