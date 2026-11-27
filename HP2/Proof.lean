module

public import Mathlib.NumberTheory.LucasPrimality
public import Mathlib.NumberTheory.ArithmeticFunction.Misc
public import Mathlib.Tactic.NormNum.Prime

@[expose] public section

/-!
# A 2-hyperperfect number not of the form `3^m (3^(m+1) - 2)`

Violette's number `N = 3^16 · 129140227 · 256572153302107 · 225205396855537107298933866373`.
The three large factors are proved prime by Lucas certificates evaluated with a verified
modular exponentiation; the divisor sum follows from multiplicativity of `σ`.
-/

namespace HP2Proof

open ArithmeticFunction

/-- Modular exponentiation by repeated squaring, with fuel bounding the number of bits of `e`. -/
def powModF : ℕ → ℕ → ℕ → ℕ → ℕ
  | 0, _, _, m => 1 % m
  | f + 1, b, e, m =>
    let r := powModF f (b * b % m) (e / 2) m
    if e % 2 = 1 then r * b % m else r

theorem powModF_eq (f : ℕ) : ∀ b e m : ℕ, e < 2 ^ f → powModF f b e m = b ^ e % m := by
  induction f with
  | zero =>
    intro b e m he
    have : e = 0 := by simpa using he
    subst this; simp [powModF]
  | succ f ih =>
    intro b e m he
    have he2 : e / 2 < 2 ^ f := by
      rw [pow_succ] at he; omega
    simp only [powModF]
    rw [ih _ _ _ he2]
    have hsq : (b * b % m) ^ (e / 2) % m = b ^ (2 * (e / 2)) % m := by
      rw [← Nat.pow_mod, pow_mul, sq]
    split_ifs with h
    · rw [hsq, Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod, ← pow_succ]
      congr 2; omega
    · rw [hsq]; congr 2; omega

lemma mem_of_prime_dvd_prod (L : List (ℕ × ℕ)) (hL : ∀ x ∈ L, x.1.Prime) {q : ℕ} (hq : q.Prime)
    (hd : q ∣ (L.map fun x => x.1 ^ x.2).prod) : ∃ x ∈ L, x.1 = q := by
  induction L with
  | nil => simp at hd; exact absurd hd hq.ne_one
  | cons y L ih =>
    simp only [List.map_cons, List.prod_cons] at hd
    rcases (Nat.Prime.dvd_mul hq).mp hd with h | h
    · have := (Nat.prime_dvd_prime_iff_eq hq (hL y (by simp))).mp (hq.dvd_of_dvd_pow h)
      exact ⟨y, by simp, this.symm⟩
    · obtain ⟨x, hx, hxq⟩ := ih (fun x hx => hL x (by simp [hx])) h
      exact ⟨x, by simp [hx], hxq⟩

/-- Lucas's primality test, with all modular powers computed by `powModF`. -/
theorem prime_of_cert (f p a : ℕ) (L : List (ℕ × ℕ)) (hp1 : 1 < p)
    (hprod : (L.map fun x => x.1 ^ x.2).prod = p - 1) (hL : ∀ x ∈ L, x.1.Prime)
    (hb : p - 1 < 2 ^ f)
    (ha : powModF f a (p - 1) p = 1)
    (hd : ∀ x ∈ L, powModF f a ((p - 1) / x.1) p ≠ 1) : p.Prime := by
  refine lucas_primality p (a : ZMod p) ?_ ?_
  · rw [powModF_eq _ _ _ _ hb] at ha
    rw [← Nat.cast_pow, ← ZMod.natCast_mod, ha, Nat.cast_one]
  · intro q hq hqd h
    obtain ⟨x, hx, rfl⟩ := mem_of_prime_dvd_prod L hL hq (hprod ▸ hqd)
    have hle : (p - 1) / x.1 < 2 ^ f := lt_of_le_of_lt (Nat.div_le_self _ _) hb
    have := hd x hx
    rw [powModF_eq _ _ _ _ hle] at this
    have h' : ((a ^ ((p - 1) / x.1) : ℕ) : ZMod p) = ((1 : ℕ) : ZMod p) := by
      rw [Nat.cast_pow, Nat.cast_one]; exact h
    rw [ZMod.natCast_eq_natCast_iff'] at h'
    exact this (by rw [h']; exact Nat.mod_eq_of_lt hp1)

theorem prime_14029501 : Nat.Prime 14029501 := by norm_num
theorem prime_22346131 : Nat.Prime 22346131 := by norm_num
theorem prime_894301 : Nat.Prime 894301 := by norm_num

set_option maxRecDepth 100000 in
theorem prime_137002507849_fermat : powModF 37 29 (137002507849 - 1) 137002507849 = 1 := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem prime_137002507849_d0 : powModF 37 29 ((137002507849 - 1) / (2, 3).1) 137002507849 ≠ 1 := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem prime_137002507849_d1 : powModF 37 29 ((137002507849 - 1) / (3, 2).1) 137002507849 ≠ 1 := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem prime_137002507849_d2 : powModF 37 29 ((137002507849 - 1) / (23, 1).1) 137002507849 ≠ 1 := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem prime_137002507849_d3 : powModF 37 29 ((137002507849 - 1) / (7489, 1).1) 137002507849 ≠ 1 := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem prime_137002507849_d4 : powModF 37 29 ((137002507849 - 1) / (11047, 1).1) 137002507849 ≠ 1 := by
  decide +kernel

theorem prime_137002507849_q0 : Nat.Prime (2, 3).1 := Nat.prime_two

theorem prime_137002507849_q1 : Nat.Prime (3, 2).1 := Nat.prime_three

theorem prime_137002507849_q2 : Nat.Prime (23, 1).1 := (by norm_num)

theorem prime_137002507849_q3 : Nat.Prime (7489, 1).1 := (by norm_num)

theorem prime_137002507849_q4 : Nat.Prime (11047, 1).1 := (by norm_num)

theorem prime_137002507849_prod : (List.map (fun x : ℕ × ℕ => x.1 ^ x.2) [(2, 3), (3, 2), (23, 1), (7489, 1), (11047, 1)]).prod = 137002507849 - 1 := by
  decide +kernel

theorem prime_137002507849_bound : 137002507849 - 1 < 2 ^ 37 := by decide +kernel

set_option maxRecDepth 100000 in
theorem prime_137002507849 : Nat.Prime 137002507849 :=
  prime_of_cert 37 137002507849 29 [(2, 3), (3, 2), (23, 1), (7489, 1), (11047, 1)] (by decide) prime_137002507849_prod
    (List.forall_mem_cons.2 ⟨prime_137002507849_q0, List.forall_mem_cons.2 ⟨prime_137002507849_q1, List.forall_mem_cons.2 ⟨prime_137002507849_q2, List.forall_mem_cons.2 ⟨prime_137002507849_q3, List.forall_mem_cons.2 ⟨prime_137002507849_q4, List.forall_mem_nil _⟩⟩⟩⟩⟩)
    prime_137002507849_bound prime_137002507849_fermat
    (List.forall_mem_cons.2 ⟨prime_137002507849_d0, List.forall_mem_cons.2 ⟨prime_137002507849_d1, List.forall_mem_cons.2 ⟨prime_137002507849_d2, List.forall_mem_cons.2 ⟨prime_137002507849_d3, List.forall_mem_cons.2 ⟨prime_137002507849_d4, List.forall_mem_nil _⟩⟩⟩⟩⟩)

set_option maxRecDepth 100000 in
theorem prime_153174091919_fermat : powModF 38 7 (153174091919 - 1) 153174091919 = 1 := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem prime_153174091919_d0 : powModF 38 7 ((153174091919 - 1) / (2, 1).1) 153174091919 ≠ 1 := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem prime_153174091919_d1 : powModF 38 7 ((153174091919 - 1) / (53, 1).1) 153174091919 ≠ 1 := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem prime_153174091919_d2 : powModF 38 7 ((153174091919 - 1) / (103, 1).1) 153174091919 ≠ 1 := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem prime_153174091919_d3 : powModF 38 7 ((153174091919 - 1) / (14029501, 1).1) 153174091919 ≠ 1 := by
  decide +kernel

theorem prime_153174091919_q0 : Nat.Prime (2, 1).1 := Nat.prime_two

theorem prime_153174091919_q1 : Nat.Prime (53, 1).1 := (by norm_num)

theorem prime_153174091919_q2 : Nat.Prime (103, 1).1 := (by norm_num)

theorem prime_153174091919_q3 : Nat.Prime (14029501, 1).1 := prime_14029501

theorem prime_153174091919_prod : (List.map (fun x : ℕ × ℕ => x.1 ^ x.2) [(2, 1), (53, 1), (103, 1), (14029501, 1)]).prod = 153174091919 - 1 := by
  decide +kernel

theorem prime_153174091919_bound : 153174091919 - 1 < 2 ^ 38 := by decide +kernel

set_option maxRecDepth 100000 in
theorem prime_153174091919 : Nat.Prime 153174091919 :=
  prime_of_cert 38 153174091919 7 [(2, 1), (53, 1), (103, 1), (14029501, 1)] (by decide) prime_153174091919_prod
    (List.forall_mem_cons.2 ⟨prime_153174091919_q0, List.forall_mem_cons.2 ⟨prime_153174091919_q1, List.forall_mem_cons.2 ⟨prime_153174091919_q2, List.forall_mem_cons.2 ⟨prime_153174091919_q3, List.forall_mem_nil _⟩⟩⟩⟩)
    prime_153174091919_bound prime_153174091919_fermat
    (List.forall_mem_cons.2 ⟨prime_153174091919_d0, List.forall_mem_cons.2 ⟨prime_153174091919_d1, List.forall_mem_cons.2 ⟨prime_153174091919_d2, List.forall_mem_cons.2 ⟨prime_153174091919_d3, List.forall_mem_nil _⟩⟩⟩⟩)

set_option maxRecDepth 100000 in
theorem prime_P_fermat : powModF 27 5 (129140227 - 1) 129140227 = 1 := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem prime_P_d0 : powModF 27 5 ((129140227 - 1) / (2, 1).1) 129140227 ≠ 1 := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem prime_P_d1 : powModF 27 5 ((129140227 - 1) / (3, 2).1) 129140227 ≠ 1 := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem prime_P_d2 : powModF 27 5 ((129140227 - 1) / (19, 1).1) 129140227 ≠ 1 := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem prime_P_d3 : powModF 27 5 ((129140227 - 1) / (107, 1).1) 129140227 ≠ 1 := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem prime_P_d4 : powModF 27 5 ((129140227 - 1) / (3529, 1).1) 129140227 ≠ 1 := by
  decide +kernel

theorem prime_P_q0 : Nat.Prime (2, 1).1 := Nat.prime_two

theorem prime_P_q1 : Nat.Prime (3, 2).1 := Nat.prime_three

theorem prime_P_q2 : Nat.Prime (19, 1).1 := (by norm_num)

theorem prime_P_q3 : Nat.Prime (107, 1).1 := (by norm_num)

theorem prime_P_q4 : Nat.Prime (3529, 1).1 := (by norm_num)

theorem prime_P_prod : (List.map (fun x : ℕ × ℕ => x.1 ^ x.2) [(2, 1), (3, 2), (19, 1), (107, 1), (3529, 1)]).prod = 129140227 - 1 := by
  decide +kernel

theorem prime_P_bound : 129140227 - 1 < 2 ^ 27 := by decide +kernel

set_option maxRecDepth 100000 in
theorem prime_P : Nat.Prime 129140227 :=
  prime_of_cert 27 129140227 5 [(2, 1), (3, 2), (19, 1), (107, 1), (3529, 1)] (by decide) prime_P_prod
    (List.forall_mem_cons.2 ⟨prime_P_q0, List.forall_mem_cons.2 ⟨prime_P_q1, List.forall_mem_cons.2 ⟨prime_P_q2, List.forall_mem_cons.2 ⟨prime_P_q3, List.forall_mem_cons.2 ⟨prime_P_q4, List.forall_mem_nil _⟩⟩⟩⟩⟩)
    prime_P_bound prime_P_fermat
    (List.forall_mem_cons.2 ⟨prime_P_d0, List.forall_mem_cons.2 ⟨prime_P_d1, List.forall_mem_cons.2 ⟨prime_P_d2, List.forall_mem_cons.2 ⟨prime_P_d3, List.forall_mem_cons.2 ⟨prime_P_d4, List.forall_mem_nil _⟩⟩⟩⟩⟩)

set_option maxRecDepth 100000 in
theorem prime_Q_fermat : powModF 48 2 (256572153302107 - 1) 256572153302107 = 1 := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem prime_Q_d0 : powModF 48 2 ((256572153302107 - 1) / (2, 1).1) 256572153302107 ≠ 1 := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem prime_Q_d1 : powModF 48 2 ((256572153302107 - 1) / (3, 1).1) 256572153302107 ≠ 1 := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem prime_Q_d2 : powModF 48 2 ((256572153302107 - 1) / (991, 1).1) 256572153302107 ≠ 1 := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem prime_Q_d3 : powModF 48 2 ((256572153302107 - 1) / (1931, 1).1) 256572153302107 ≠ 1 := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem prime_Q_d4 : powModF 48 2 ((256572153302107 - 1) / (22346131, 1).1) 256572153302107 ≠ 1 := by
  decide +kernel

theorem prime_Q_q0 : Nat.Prime (2, 1).1 := Nat.prime_two

theorem prime_Q_q1 : Nat.Prime (3, 1).1 := Nat.prime_three

theorem prime_Q_q2 : Nat.Prime (991, 1).1 := (by norm_num)

theorem prime_Q_q3 : Nat.Prime (1931, 1).1 := (by norm_num)

theorem prime_Q_q4 : Nat.Prime (22346131, 1).1 := prime_22346131

theorem prime_Q_prod : (List.map (fun x : ℕ × ℕ => x.1 ^ x.2) [(2, 1), (3, 1), (991, 1), (1931, 1), (22346131, 1)]).prod = 256572153302107 - 1 := by
  decide +kernel

theorem prime_Q_bound : 256572153302107 - 1 < 2 ^ 48 := by decide +kernel

set_option maxRecDepth 100000 in
theorem prime_Q : Nat.Prime 256572153302107 :=
  prime_of_cert 48 256572153302107 2 [(2, 1), (3, 1), (991, 1), (1931, 1), (22346131, 1)] (by decide) prime_Q_prod
    (List.forall_mem_cons.2 ⟨prime_Q_q0, List.forall_mem_cons.2 ⟨prime_Q_q1, List.forall_mem_cons.2 ⟨prime_Q_q2, List.forall_mem_cons.2 ⟨prime_Q_q3, List.forall_mem_cons.2 ⟨prime_Q_q4, List.forall_mem_nil _⟩⟩⟩⟩⟩)
    prime_Q_bound prime_Q_fermat
    (List.forall_mem_cons.2 ⟨prime_Q_d0, List.forall_mem_cons.2 ⟨prime_Q_d1, List.forall_mem_cons.2 ⟨prime_Q_d2, List.forall_mem_cons.2 ⟨prime_Q_d3, List.forall_mem_cons.2 ⟨prime_Q_d4, List.forall_mem_nil _⟩⟩⟩⟩⟩)

set_option maxRecDepth 100000 in
theorem prime_R_fermat : powModF 98 2 (225205396855537107298933866373 - 1) 225205396855537107298933866373 = 1 := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem prime_R_d0 : powModF 98 2 ((225205396855537107298933866373 - 1) / (2, 2).1) 225205396855537107298933866373 ≠ 1 := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem prime_R_d1 : powModF 98 2 ((225205396855537107298933866373 - 1) / (3, 1).1) 225205396855537107298933866373 ≠ 1 := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem prime_R_d2 : powModF 98 2 ((225205396855537107298933866373 - 1) / (894301, 1).1) 225205396855537107298933866373 ≠ 1 := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem prime_R_d3 : powModF 98 2 ((225205396855537107298933866373 - 1) / (137002507849, 1).1) 225205396855537107298933866373 ≠ 1 := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem prime_R_d4 : powModF 98 2 ((225205396855537107298933866373 - 1) / (153174091919, 1).1) 225205396855537107298933866373 ≠ 1 := by
  decide +kernel

theorem prime_R_q0 : Nat.Prime (2, 2).1 := Nat.prime_two

theorem prime_R_q1 : Nat.Prime (3, 1).1 := Nat.prime_three

theorem prime_R_q2 : Nat.Prime (894301, 1).1 := prime_894301

theorem prime_R_q3 : Nat.Prime (137002507849, 1).1 := prime_137002507849

theorem prime_R_q4 : Nat.Prime (153174091919, 1).1 := prime_153174091919

theorem prime_R_prod : (List.map (fun x : ℕ × ℕ => x.1 ^ x.2) [(2, 2), (3, 1), (894301, 1), (137002507849, 1), (153174091919, 1)]).prod = 225205396855537107298933866373 - 1 := by
  decide +kernel

theorem prime_R_bound : 225205396855537107298933866373 - 1 < 2 ^ 98 := by decide +kernel

set_option maxRecDepth 100000 in
theorem prime_R : Nat.Prime 225205396855537107298933866373 :=
  prime_of_cert 98 225205396855537107298933866373 2 [(2, 2), (3, 1), (894301, 1), (137002507849, 1), (153174091919, 1)] (by decide) prime_R_prod
    (List.forall_mem_cons.2 ⟨prime_R_q0, List.forall_mem_cons.2 ⟨prime_R_q1, List.forall_mem_cons.2 ⟨prime_R_q2, List.forall_mem_cons.2 ⟨prime_R_q3, List.forall_mem_cons.2 ⟨prime_R_q4, List.forall_mem_nil _⟩⟩⟩⟩⟩)
    prime_R_bound prime_R_fermat
    (List.forall_mem_cons.2 ⟨prime_R_d0, List.forall_mem_cons.2 ⟨prime_R_d1, List.forall_mem_cons.2 ⟨prime_R_d2, List.forall_mem_cons.2 ⟨prime_R_d3, List.forall_mem_cons.2 ⟨prime_R_d4, List.forall_mem_nil _⟩⟩⟩⟩⟩)

lemma sigma_prime (p : ℕ) (hp : p.Prime) : ArithmeticFunction.sigma 1 p = p + 1 := by
  have := sigma_one_apply_prime_pow hp (i := 1)
  simp only [pow_one] at this
  rw [this]; simp [Finset.sum_range_succ]; ring

/-- Divisor sum of `a * p * q * r` for pairwise coprime factors with `p, q, r` prime. -/
lemma sum_divisors_four {a p q r : ℕ} (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (h1 : Nat.Coprime a p) (h2 : Nat.Coprime (a * p) q) (h3 : Nat.Coprime (a * p * q) r) :
    ∑ d ∈ (a * p * q * r).divisors, d =
      ArithmeticFunction.sigma 1 a * (p + 1) * (q + 1) * (r + 1) := by
  rw [← sigma_one_apply]
  have hm := isMultiplicative_sigma (k := 1)
  rw [hm.map_mul_of_coprime h3, hm.map_mul_of_coprime h2, hm.map_mul_of_coprime h1,
    sigma_prime _ hp, sigma_prime _ hq, sigma_prime _ hr]

lemma sigma_three_pow : ArithmeticFunction.sigma 1 (3 ^ 16) = 64570081 := by
  rw [sigma_one_apply_prime_pow Nat.prime_three]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero]; norm_num

/-- Violette's 2-hyperperfect number. -/
def N : ℕ := 3 ^ 16 * 129140227 * 256572153302107 * 225205396855537107298933866373

lemma sum_divisors_N : ∑ d ∈ N.divisors, d =
    64570081 * (129140227 + 1) * (256572153302107 + 1) *
      (225205396855537107298933866373 + 1) := by
  have h := sum_divisors_four (a := 3 ^ 16) prime_P prime_Q prime_R
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  rw [sigma_three_pow] at h
  exact h

lemma N_val : N = 3 ^ 16 * 129140227 * 256572153302107 * 225205396855537107298933866373 := rfl

theorem isHyperperfect_N : 0 < 2 ∧ 1 < N ∧ N = 1 + 2 * ((∑ d ∈ N.properDivisors, d) - 1) := by
  have h1 := Nat.sum_divisors_eq_sum_properDivisors_add_self (n := N)
  have h2 := sum_divisors_N
  generalize ∑ d ∈ N.properDivisors, d = S at h1 ⊢
  generalize ∑ d ∈ N.divisors, d = D at h1 h2
  generalize hN : N = M at h1 ⊢
  rw [N_val] at hN
  subst hN h2
  refine ⟨by norm_num, by norm_num, ?_⟩
  norm_num at h1 ⊢
  omega

set_option maxRecDepth 100000 in
theorem not_form_N : ¬ ∃ m ≥ 1, (3 ^ (m + 1) - 2).Prime ∧ N = 3 ^ m * (3 ^ (m + 1) - 2) := by
  rintro ⟨m, hm1, -, hN⟩
  rw [N_val] at hN
  by_cases hm : m < 130
  · revert hN; revert m; decide +kernel
  · have h1 : 3 ^ 130 ≤ 3 ^ m := Nat.pow_le_pow_right (by norm_num) (by omega)
    have h2 : 1 ≤ 3 ^ (m + 1) - 2 := by
      have : 3 ≤ 3 ^ (m + 1) := Nat.le_self_pow (by omega) 3
      omega
    have h3 := le_trans h1 (Nat.le_mul_of_pos_right (3 ^ m) h2)
    rw [← hN] at h3
    revert h3; decide +kernel

theorem disproof :
    ¬ ∀ n : ℕ, (0 < 2 ∧ 1 < n ∧ n = 1 + 2 * ((∑ d ∈ n.properDivisors, d) - 1)) →
      ∃ m ≥ 1, (3 ^ (m + 1) - 2).Prime ∧ n = 3 ^ m * (3 ^ (m + 1) - 2) :=
  fun H => not_form_N (H N isHyperperfect_N)

end HP2Proof
