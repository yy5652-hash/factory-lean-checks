import Mathlib.NumberTheory.ArithmeticFunction.Misc
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Algebra.IsPrimePow
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.IntervalCases

/-!
# McCranie's conjecture for numbers with at most two prime factors or `Ω(n) ≤ 4`

`n` is `k`-hyperperfect iff `n > 1` and `n = 1 + k (σ(n) - n - 1)` (computed in `ℤ`).

McCranie's conjecture: for odd `k > 1`, every `k`-hyperperfect `n` has the form `p² q` with
`p = (3k+1)/2` and `q = 3k+4` prime.

* `mcCranie_two_prime`: for `k ≥ 1`, primes `p ≠ q`, `a, b ≥ 1`, `max a b ≥ 3`, the number
  `p^a q^b` is `k`-hyperperfect iff (up to swapping) `b = 1`, `k = p - 1`, `q = p^(a+1) - p + 1`.
* `both_exponents_ge_two`: if `p^a q^b` is hyperperfect with `a, b ≥ 2` then `a = b = 2`.
* `mcCranie_oddK` (main): for odd `k > 1`, if `n` is `k`-hyperperfect and `ω(n) ≤ 2` or
  `Ω(n) ≤ 4`, then `n = p² q` with `p ≠ q` primes, `2p = 3k + 1`, `q = 3k + 4`.
-/

open ArithmeticFunction Finset

namespace FactoryVerify.McCranieOddK

/-- `n` is `k`-hyperperfect: `n > 1` and `n = 1 + k (σ(n) - n - 1)`. -/
def IsHyperperfect (k n : ℕ) : Prop :=
  1 < n ∧ (n : ℤ) = 1 + (k : ℤ) * ((ArithmeticFunction.sigma 1 n : ℤ) - n - 1)

/-- geometric sum identity -/
lemma geom (x : ℤ) (n : ℕ) : (x - 1) * ∑ i ∈ range n, x ^ i = x ^ n - 1 := by
  induction n with
  | zero => simp
  | succ n ih => rw [sum_range_succ, mul_add, ih, pow_succ]; ring

lemma geom_ge (x : ℤ) (hx : 0 ≤ x) {m n : ℕ} (h : m ≤ n) :
    ∑ i ∈ range m, x ^ i ≤ ∑ i ∈ range n, x ^ i := by
  apply sum_le_sum_of_subset_of_nonneg
  · intro i hi; simp only [mem_range] at hi ⊢; omega
  · intro i _ _; exact pow_nonneg hx i

lemma geom_ge2 (x : ℤ) (hx : 0 ≤ x) {n : ℕ} (h : 2 ≤ n) : 1 + x ≤ ∑ i ∈ range n, x ^ i := by
  have := geom_ge x hx h
  simp [sum_range_succ] at this
  linarith

lemma geom_ge3 (x : ℤ) (hx : 0 ≤ x) {n : ℕ} (h : 3 ≤ n) :
    1 + x + x ^ 2 ≤ ∑ i ∈ range n, x ^ i := by
  have := geom_ge x hx h
  simp [sum_range_succ] at this
  nlinarith

lemma sigma_two {p q : ℕ} (a b : ℕ) (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q) :
    ((ArithmeticFunction.sigma 1 (p ^ a * q ^ b) : ℕ) : ℤ) =
      ((∑ i ∈ range a, (p : ℤ) ^ i) + (p : ℤ) ^ a) *
        ((∑ i ∈ range b, (q : ℤ) ^ i) + (q : ℤ) ^ b) := by
  have hcop : Nat.Coprime (p ^ a) (q ^ b) :=
    ((Nat.coprime_primes hp hq).mpr hpq).pow a b
  rw [isMultiplicative_sigma.map_mul_of_coprime hcop, sigma_one_apply_prime_pow hp,
    sigma_one_apply_prime_pow hq]
  push_cast
  rw [sum_range_succ, sum_range_succ]

set_option maxHeartbeats 2000000 in
/-- Case both exponents `≥ 2` (and one `≥ 3`), with `p < q`: impossible. -/
lemma caseA (p q k X Y S U : ℤ) (hp : 2 ≤ p) (hpq : p < q) (hk : 1 ≤ k)
    (hS : (p - 1) * S = X - 1) (hU : (q - 1) * U = Y - 1)
    (hS1 : 1 + p ≤ S) (hU1 : 1 + q ≤ U) (hY : q ^ 2 ≤ Y)
    (hcase : (S = 1 + p ∧ X = p ^ 2 ∧ 1 + q + q ^ 2 ≤ U) ∨ p ^ 3 ≤ X)
    (heq : X * Y = 1 + k * ((S + X) * (U + Y) - X * Y - 1)) : False := by
  have hX1 : 1 ≤ X := by
    have : 0 ≤ (p - 1) * S := mul_nonneg (by linarith) (by linarith)
    linarith
  have hY1 : 1 ≤ Y := by
    have : 0 ≤ (q - 1) * U := mul_nonneg (by linarith) (by linarith)
    linarith
  have hexp : (S + X) * (U + Y) - X * Y - 1 = S * U + S * Y + X * U - 1 := by ring
  -- k ≤ p - 1
  have hkp : k ≤ p - 1 := by
    by_contra h
    push Not at h
    have h1 : X ≤ p * S := by nlinarith
    have hpos : 0 ≤ S * U + S * Y + X * U - 1 := by nlinarith
    have h2 : p * (S * U + S * Y + X * U - 1) ≤ k * (S * U + S * Y + X * U - 1) :=
      mul_le_mul_of_nonneg_right (by linarith) hpos
    have h3 : X * Y ≤ p * S * Y := mul_le_mul_of_nonneg_right h1 (by linarith)
    have h4 : 1 ≤ S * U := by nlinarith
    have h6 : p ≤ p * (S * U) := by nlinarith
    have h7 : 0 ≤ p * (X * U) := mul_nonneg (by linarith) (by nlinarith)
    rw [hexp] at heq
    linarith
  -- the residue R is a multiple of U
  have hR : X - 1 - k * (S - 1) = U * (k * (S + X) * q - (k + 1) * X * (q - 1)) := by
    linear_combination heq + (X - k * S) * hU
  have hRp : X - 1 - k * (S - 1) - (p - 1) = (p - 1 - k) * (S - 1) := by
    linear_combination -hS
  have hRge : p - 1 ≤ X - 1 - k * (S - 1) := by
    have : 0 ≤ (p - 1 - k) * (S - 1) := mul_nonneg (by linarith) (by linarith)
    linarith
  have hUpos : 0 < U := by linarith
  have hW : 1 ≤ k * (S + X) * q - (k + 1) * X * (q - 1) := by
    by_contra h
    push Not at h
    have : U * (k * (S + X) * q - (k + 1) * X * (q - 1)) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos hUpos.le (by linarith)
    linarith
  have hUR : U ≤ X - 1 - k * (S - 1) := by
    rw [hR]; nlinarith
  -- k ≤ p - 2
  have hk2 : k ≤ p - 2 := by
    by_contra h
    push Not at h
    have hk' : k = p - 1 := by linarith
    have h0 : (p - 1 - k) * (S - 1) = 0 := by rw [hk']; ring
    linarith
  have hp3 : 3 ≤ p := by linarith
  rcases hcase with ⟨hS2, hX2, hU3⟩ | hX3
  · -- a = 2, b ≥ 3
    subst hS2 hX2
    have : p ^ 2 < q ^ 2 := by nlinarith
    have : 0 ≤ k * p := by nlinarith
    nlinarith
  · -- a ≥ 3
    have hC : (k * p * q - (k + 1) * (p - 1) * (q - 1)) * (X * Y) =
        k * p * X + k * q * Y + (k - 1) * (p - 1) * (q - 1) - k := by
      linear_combination (-(p - 1) * (q - 1)) * heq - k * (q - 1) * (U + Y) * hS
        - k * (p * X - 1) * hU
    have hXY : 0 < X * Y := mul_pos (by linarith) (by linarith)
    have hRHS : 0 < k * p * X + k * q * Y + (k - 1) * (p - 1) * (q - 1) - k := by
      have h1 : 0 ≤ (k - 1) * (p - 1) * (q - 1) :=
        mul_nonneg (mul_nonneg (by linarith) (by linarith)) (by linarith)
      have h2 : k ≤ k * p * X := by
        have : 1 ≤ p * X := by nlinarith
        nlinarith
      have h3 : 0 < k * q * Y := mul_pos (mul_pos (by linarith) (by linarith)) (by linarith)
      linarith
    have hC1 : 1 ≤ k * p * q - (k + 1) * (p - 1) * (q - 1) := by
      by_contra h
      push Not at h
      have : (k * p * q - (k + 1) * (p - 1) * (q - 1)) * (X * Y) ≤ 0 :=
        mul_nonpos_of_nonpos_of_nonneg (by linarith) hXY.le
      linarith
    have hCform : k * p * q - (k + 1) * (p - 1) * (q - 1) = (k + 1) * (p - 1) - (p - 1 - k) * q := by
      ring
    have hqp2 : q < p ^ 2 := by
      by_contra h
      push Not at h
      have h0 : 0 ≤ (p - 2 - k) * q := mul_nonneg (by linarith) (by linarith)
      have h1 : q ≤ (p - 1 - k) * q := by linarith
      have h2 : (k + 1) * (p - 1) ≤ (p - 1) * (p - 1) :=
        mul_le_mul_of_nonneg_right (by linarith) (by linarith)
      linarith
    have hle : X * Y ≤ k * p * X + k * q * Y + (k - 1) * (p - 1) * (q - 1) - k := by
      have := mul_le_mul_of_nonneg_right hC1 hXY.le
      linarith
    -- upper bound for the right-hand side
    have hup : k * p * X + k * q * Y + (k - 1) * (p - 1) * (q - 1) - k ≤
        (p - 2) * (p * X + q * Y + p * q) := by
      have h0a : 0 ≤ (p - 1) * (q - 1) := mul_nonneg (by linarith) (by linarith)
      have h0b : 0 ≤ k * (p + q) := mul_nonneg (by linarith) (by linarith)
      have h1 : (k - 1) * (p - 1) * (q - 1) - k ≤ k * (p * q) := by linarith
      have h0c : 0 ≤ p * X + q * Y + p * q := by
        have : 0 ≤ p * X := mul_nonneg (by linarith) (by linarith)
        have : 0 ≤ q * Y := mul_nonneg (by linarith) (by linarith)
        have : 0 ≤ p * q := mul_nonneg (by linarith) (by linarith)
        linarith
      have h2 : k * (p * X + q * Y + p * q) ≤ (p - 2) * (p * X + q * Y + p * q) :=
        mul_le_mul_of_nonneg_right hk2 h0c
      linarith
    -- the key polynomial inequality
    have hq2 : p ^ 2 < q ^ 2 := by nlinarith
    have h1 : 0 < Y - (p - 2) * p := by nlinarith
    have h2 : p ^ 3 * (Y - (p - 2) * p) ≤ X * (Y - (p - 2) * p) :=
      mul_le_mul_of_nonneg_right hX3 h1.le
    have h3 : 0 < p ^ 3 - (p - 2) * q := by
      have : (p - 2) * q < (p - 2) * p ^ 2 := mul_lt_mul_of_pos_left hqp2 (by linarith)
      nlinarith
    have h4 : q ^ 2 * (p ^ 3 - (p - 2) * q) ≤ Y * (p ^ 3 - (p - 2) * q) :=
      mul_le_mul_of_nonneg_right hY h3.le
    have h5 : 0 < (q - p) * (p ^ 2 - q) := mul_pos (by linarith) (by linarith)
    have hf : q ^ 2 * (p ^ 3 - (p - 2) * q) - (p - 2) * p ^ 4 - (p - 2) * p * q =
        (p - 2) * q * ((q - p) * (p ^ 2 - q)) + q * p * (q * p - (p - 2))
          + q ^ 2 * (2 * p) + (p - 2) * p ^ 3 * (q - p) := by ring
    have h6 : 0 < (p - 2) * q * ((q - p) * (p ^ 2 - q)) :=
      mul_pos (mul_pos (by linarith) (by linarith)) h5
    have h7 : 0 < q * p * (q * p - (p - 2)) :=
      mul_pos (mul_pos (by linarith) (by linarith)) (by nlinarith)
    have h8 : 0 < q ^ 2 * (2 * p) := mul_pos (pow_pos (by linarith) 2) (by linarith)
    have h9 : 0 ≤ (p - 2) * p ^ 3 * (q - p) :=
      mul_nonneg (mul_nonneg (by linarith) (pow_nonneg (by linarith) 3)) (by linarith)
    linarith

set_option maxHeartbeats 1000000 in
/-- Case one exponent equal to `1`: `n = p^a q` with `a ≥ 3`. -/
lemma caseB (p q k X S : ℤ) (hp : 2 ≤ p) (hq : 2 ≤ q) (hk : 1 ≤ k)
    (hS : (p - 1) * S = X - 1) (hS3 : 1 + p + p ^ 2 ≤ S)
    (heq : X * q = 1 + k * ((S + X) * (1 + q) - X * q - 1)) :
    k = p - 1 ∧ q = p * X - p + 1 := by
  have hS1 : 1 ≤ S := by nlinarith
  have hX : 1 ≤ X := by
    have : 0 ≤ (p - 1) * S := mul_nonneg (by linarith) (by linarith)
    linarith
  have h1 : k * (S * (p + q)) = X * q - 1 := by linear_combination -heq + k * hS
  have hkp : k ≤ p - 1 := by
    by_contra h
    push Not at h
    have h2 : X ≤ p * S := by nlinarith
    have h3 : p * (S * (p + q)) ≤ k * (S * (p + q)) :=
      mul_le_mul_of_nonneg_right (by linarith) (mul_nonneg (by linarith) (by linarith))
    have h4 : X * (p + q) ≤ p * S * (p + q) := mul_le_mul_of_nonneg_right h2 (by linarith)
    have h5 : 0 ≤ X * p := mul_nonneg (by linarith) (by linarith)
    linarith
  have h2 : q - 1 = S * (p * (p - 1) - (p - 1 - k) * (p + q)) := by
    linear_combination q * hS - h1
  have hh : 1 ≤ p * (p - 1) - (p - 1 - k) * (p + q) := by
    by_contra h
    push Not at h
    have : S * (p * (p - 1) - (p - 1 - k) * (p + q)) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (by linarith) (by linarith)
    linarith
  have hd0 : p - 1 - k = 0 := by
    by_contra hne
    have hd : 1 ≤ p - 1 - k := by omega
    obtain ⟨d, hd_eq⟩ : ∃ d, d = p - 1 - k := ⟨_, rfl⟩
    obtain ⟨h, hh_eq⟩ : ∃ h, h = p * (p - 1) - d * (p + q) := ⟨_, rfl⟩
    have h2' : q - 1 = S * h := by rw [hh_eq, hd_eq]; exact h2
    have hh' : 1 ≤ h := by rw [hh_eq, hd_eq]; exact hh
    have hd' : 1 ≤ d := by rw [hd_eq]; exact hd
    have hdh : 1 ≤ d * h := by nlinarith
    have hdhS : S ≤ d * h * S := by nlinarith
    have hrel : p * (p - 1) = h + d * (p + 1) + d * h * S := by
      linear_combination -hh_eq + d * h2'
    have hdp : 0 ≤ d * (p + 1) := mul_nonneg (by linarith) (by linarith)
    nlinarith
  have hk' : k = p - 1 := by linarith
  refine ⟨hk', ?_⟩
  linear_combination h2 + p * hS - S * (p + q) * hd0

set_option maxHeartbeats 1000000 in
/-- **Main theorem** (two-prime characterization of hyperperfect numbers). -/
theorem mcCranie_two_prime (k p q a b : ℕ) (hk : 1 ≤ k) (hp : p.Prime) (hq : q.Prime)
    (hpq : p ≠ q) (ha : 1 ≤ a) (hb : 1 ≤ b) (hab : 3 ≤ max a b) :
    IsHyperperfect k (p ^ a * q ^ b) ↔
      (b = 1 ∧ k = p - 1 ∧ q = p ^ (a + 1) - p + 1) ∨
      (a = 1 ∧ k = q - 1 ∧ p = q ^ (b + 1) - q + 1) := by
  have hp2 := hp.two_le
  have hq2 := hq.two_le
  have hp2' : (2 : ℤ) ≤ p := by exact_mod_cast hp2
  have hq2' : (2 : ℤ) ≤ q := by exact_mod_cast hq2
  have hσ := sigma_two a b hp hq hpq
  set S := ∑ i ∈ range a, (p : ℤ) ^ i with hS_def
  set U := ∑ i ∈ range b, (q : ℤ) ^ i with hU_def
  have hS : ((p : ℤ) - 1) * S = (p : ℤ) ^ a - 1 := geom _ _
  have hU : ((q : ℤ) - 1) * U = (q : ℤ) ^ b - 1 := geom _ _
  have hcast : ((p ^ a * q ^ b : ℕ) : ℤ) = (p : ℤ) ^ a * (q : ℤ) ^ b := by push_cast; ring
  unfold IsHyperperfect
  rw [hσ, hcast]
  constructor
  · rintro ⟨-, heq⟩
    by_cases hab2 : 2 ≤ a ∧ 2 ≤ b
    · exfalso
      obtain ⟨ha2, hb2⟩ := hab2
      have hS1 : 1 + (p : ℤ) ≤ S := geom_ge2 _ (by linarith) ha2
      have hU1 : 1 + (q : ℤ) ≤ U := geom_ge2 _ (by linarith) hb2
      have hX2 : (p : ℤ) ^ 2 ≤ (p : ℤ) ^ a := pow_le_pow_right₀ (by linarith) ha2
      have hY2 : (q : ℤ) ^ 2 ≤ (q : ℤ) ^ b := pow_le_pow_right₀ (by linarith) hb2
      rcases lt_or_gt_of_ne hpq with hlt | hgt
      · have hlt' : (p : ℤ) < q := by exact_mod_cast hlt
        refine caseA p q k _ _ S U hp2' hlt' (by exact_mod_cast hk) hS hU hS1 hU1 hY2 ?_ heq
        by_cases ha3 : a = 2
        · left
          subst ha3
          refine ⟨by simp [hS_def, sum_range_succ], rfl, geom_ge3 _ (by linarith) ?_⟩
          omega
        · right; exact pow_le_pow_right₀ (by linarith) (by omega)
      · have hgt' : (q : ℤ) < p := by exact_mod_cast hgt
        refine caseA q p k _ _ U S hq2' hgt' (by exact_mod_cast hk) hU hS hU1 hS1 hX2 ?_
          (by linear_combination heq)
        by_cases hb3 : b = 2
        · left
          subst hb3
          refine ⟨by simp [hU_def, sum_range_succ], rfl, geom_ge3 _ (by linarith) ?_⟩
          omega
        · right; exact pow_le_pow_right₀ (by linarith) (by omega)
    · by_cases hb1 : b = 1
      · left
        subst hb1
        have ha3 : 3 ≤ a := by omega
        have hU1 : U = 1 := by simp [hU_def]
        have hS3 := geom_ge3 (p : ℤ) (by linarith) ha3
        rw [hU1] at heq
        simp only [pow_one] at heq
        obtain ⟨hk1, hq1⟩ := caseB p q k _ S hp2' hq2' (by exact_mod_cast hk) hS hS3 heq
        refine ⟨rfl, by omega, ?_⟩
        have hpa : p ≤ p ^ (a + 1) := Nat.le_self_pow (by omega) p
        have hc : ((p ^ (a + 1) : ℕ) : ℤ) = (p : ℤ) * (p : ℤ) ^ a := by push_cast; ring
        rw [← hc] at hq1
        generalize p ^ (a + 1) = N at hpa hq1 ⊢
        omega
      · right
        have ha1 : a = 1 := by omega
        subst ha1
        have hb3 : 3 ≤ b := by omega
        have hS1 : S = 1 := by simp [hS_def]
        have hU3 := geom_ge3 (q : ℤ) (by linarith) hb3
        rw [hS1] at heq
        simp only [pow_one] at heq
        obtain ⟨hk1, hp1⟩ := caseB q p k _ U hq2' hp2' (by exact_mod_cast hk) hU hU3
          (by linear_combination heq)
        refine ⟨rfl, by omega, ?_⟩
        have hqb : q ≤ q ^ (b + 1) := Nat.le_self_pow (by omega) q
        have hc : ((q ^ (b + 1) : ℕ) : ℤ) = (q : ℤ) * (q : ℤ) ^ b := by push_cast; ring
        rw [← hc] at hp1
        generalize q ^ (b + 1) = N at hqb hp1 ⊢
        omega
  · rintro (⟨hb1, hk1, hq1⟩ | ⟨ha1, hk1, hp1⟩)
    · subst hb1
      have hU1 : U = 1 := by simp [hU_def]
      have hpa : p ≤ p ^ (a + 1) := Nat.le_self_pow (by omega) p
      have hq1' : (q : ℤ) = (p : ℤ) * (p : ℤ) ^ a - p + 1 := by
        have hc : ((p ^ (a + 1) : ℕ) : ℤ) = (p : ℤ) * (p : ℤ) ^ a := by push_cast; ring
        rw [← hc]; omega
      have hk1' : (k : ℤ) = p - 1 := by omega
      refine ⟨?_, ?_⟩
      · have : 1 ≤ p ^ a := Nat.one_le_pow _ _ (by omega)
        simp only [pow_one]
        nlinarith
      · rw [hU1, hk1']
        simp only [pow_one]
        linear_combination hq1' - (1 + (q : ℤ)) * hS
    · subst ha1
      have hS1 : S = 1 := by simp [hS_def]
      have hqb : q ≤ q ^ (b + 1) := Nat.le_self_pow (by omega) q
      have hp1' : (p : ℤ) = (q : ℤ) * (q : ℤ) ^ b - q + 1 := by
        have hc : ((q ^ (b + 1) : ℕ) : ℤ) = (q : ℤ) * (q : ℤ) ^ b := by push_cast; ring
        rw [← hc]; omega
      have hk1' : (k : ℤ) = q - 1 := by omega
      refine ⟨?_, ?_⟩
      · have : 1 ≤ q ^ b := Nat.one_le_pow _ _ (by omega)
        simp only [pow_one]
        nlinarith
      · rw [hS1, hk1']
        simp only [pow_one]
        linear_combination hp1' - (1 + (p : ℤ)) * hU

/-- Corollary (ext1 note): if `p^a q^b` is hyperperfect with `a, b ≥ 2`, then `a = b = 2`. -/
theorem both_exponents_ge_two (k p q a b : ℕ) (hk : 1 ≤ k) (hp : p.Prime) (hq : q.Prime)
    (hpq : p ≠ q) (ha : 2 ≤ a) (hb : 2 ≤ b) (h : IsHyperperfect k (p ^ a * q ^ b)) :
    a = 2 ∧ b = 2 := by
  by_contra hne
  have hab : 3 ≤ max a b := by omega
  rcases (mcCranie_two_prime k p q a b hk hp hq hpq (by omega) (by omega) hab).mp h with
    ⟨hb1, -⟩ | ⟨ha1, -⟩ <;> omega

/-! ## The odd-`k` corollary -/

lemma geom_succ' (x : ℤ) (n : ℕ) :
    ∑ i ∈ range (n + 1), x ^ i = 1 + x * ∑ i ∈ range n, x ^ i := by
  induction n with
  | zero => simp
  | succ n ih =>
    conv_lhs => rw [sum_range_succ, ih]
    rw [sum_range_succ]; ring

/-- No prime power is hyperperfect. -/
lemma not_prime_pow (k p a : ℕ) (hp : p.Prime) : ¬ IsHyperperfect k (p ^ a) := by
  rintro ⟨h1, heq⟩
  rcases Nat.eq_zero_or_pos a with rfl | ha
  · simp at h1
  obtain ⟨b, rfl⟩ : ∃ b, a = b + 1 := ⟨a - 1, by omega⟩
  rw [sigma_one_apply_prime_pow hp] at heq
  push_cast at heq
  rw [sum_range_succ, geom_succ'] at heq
  have h3 : (p : ℤ) ^ (b + 1) - 1 = p * (k * ∑ i ∈ range b, (p : ℤ) ^ i) := by
    linear_combination heq
  have h2 : (p : ℤ) ∣ (p : ℤ) ^ (b + 1) := dvd_pow_self _ (by omega)
  have h4 : (p : ℤ) ∣ (p : ℤ) ^ (b + 1) - 1 := ⟨_, h3⟩
  have h5 : (p : ℤ) ∣ 1 := by
    have := dvd_sub h2 h4
    simpa using this
  have h6 := Int.eq_one_of_dvd_one (by positivity) h5
  have := hp.two_le
  omega

/-- If `p ∣ n`, `n ≠ p`, and `n` is `k`-hyperperfect, then `k < p`. -/
lemma k_lt_of_dvd (k n p : ℕ) (h : IsHyperperfect k n) (hp : p.Prime) (hpn : p ∣ n)
    (hnp : n ≠ p) : k < p := by
  obtain ⟨h1, heq⟩ := h
  obtain ⟨m, rfl⟩ := hpn
  have hp2 := hp.two_le
  have hm0 : m ≠ 0 := by rintro rfl; simp at h1
  have hm1 : m ≠ 1 := by rintro rfl; simp at hnp
  have hmlt : m < p * m := by
    have : 1 ≤ m := Nat.one_le_iff_ne_zero.mpr hm0
    nlinarith
  have hpm0 : p * m ≠ 0 := Nat.mul_ne_zero (by omega) hm0
  have hsub : ({1, m, p * m} : Finset ℕ) ⊆ (p * m).divisors := by
    intro d hd
    simp only [Finset.mem_insert, Finset.mem_singleton] at hd
    rw [Nat.mem_divisors]
    rcases hd with rfl | rfl | rfl
    · exact ⟨one_dvd _, hpm0⟩
    · exact ⟨dvd_mul_left _ _, hpm0⟩
    · exact ⟨dvd_rfl, hpm0⟩
  have hn1 : 1 ∉ ({m, p * m} : Finset ℕ) := by
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
    exact ⟨fun h => hm1 h.symm, fun h => by rw [← h] at hmlt; omega⟩
  have hn2 : m ∉ ({p * m} : Finset ℕ) := by
    simp only [Finset.mem_singleton]; exact ne_of_lt hmlt
  have hsum : ∑ d ∈ ({1, m, p * m} : Finset ℕ), d = 1 + m + p * m := by
    rw [Finset.sum_insert hn1, Finset.sum_insert hn2, Finset.sum_singleton]; ring
  have hσ : 1 + m + p * m ≤ ArithmeticFunction.sigma 1 (p * m) := by
    rw [sigma_one_apply, ← hsum]; exact Finset.sum_le_sum_of_subset hsub
  have hσ' : (1 + m + p * m : ℤ) ≤ (ArithmeticFunction.sigma 1 (p * m) : ℤ) := by
    exact_mod_cast hσ
  by_contra hk
  push Not at hk
  push_cast at heq
  have hk' : (p : ℤ) ≤ k := by exact_mod_cast hk
  have h5 : (k : ℤ) * m ≤ k * ((ArithmeticFunction.sigma 1 (p * m) : ℤ) - p * m - 1) :=
    mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  have h6 : (p : ℤ) * m ≤ k * m := mul_le_mul_of_nonneg_right hk' (by positivity)
  linarith

lemma parity4 (k n A : ℤ) (hk : Odd k) (hn : Odd n) (hA : k * A = (k + 1) * (n + 1) - 2)
    (h4 : (4 : ℤ) ∣ A) : False := by
  obtain ⟨j, rfl⟩ := hk
  obtain ⟨r, rfl⟩ := hn
  obtain ⟨c, rfl⟩ := h4
  have h : 4 * ((2 * j + 1) * c - (j + 1) * (r + 1)) = -2 := by linear_combination hA
  generalize (2 * j + 1) * c - (j + 1) * (r + 1) = w at h
  omega

lemma parity_odd (k n A : ℤ) (hk : Odd k) (hn : Odd n) (hA : k * A = (k + 1) * (n + 1) - 2)
    (hAo : Odd A) : False := by
  obtain ⟨j, rfl⟩ := hk
  obtain ⟨r, rfl⟩ := hn
  obtain ⟨c, rfl⟩ := hAo
  have h : 2 * ((2 * j + 1) * c + j - 2 * (j + 1) * (r + 1)) = -3 := by linear_combination hA
  generalize (2 * j + 1) * c + j - 2 * (j + 1) * (r + 1) = w at h
  omega

/-- the hyperperfect equation in parity form -/
lemma hyper_parity (k n : ℕ) (h : IsHyperperfect k n) :
    (k : ℤ) * (ArithmeticFunction.sigma 1 n : ℤ) = ((k : ℤ) + 1) * ((n : ℤ) + 1) - 2 := by
  linear_combination (-1 : ℤ) * h.2

set_option maxHeartbeats 1000000 in
/-- The `p² q` case with `k ≠ p - 1`. -/
lemma caseB2 (p q k : ℤ) (hp : 3 ≤ p) (hq : 2 ≤ q) (hk : 1 ≤ k) (hkne : k ≠ p - 1)
    (heq : p ^ 2 * q = 1 + k * ((1 + p + p ^ 2) * (1 + q) - p ^ 2 * q - 1)) :
    3 * k = 2 * p - 1 ∧ q = 2 * p + 3 := by
  have h1 : k * ((1 + p) * (p + q)) = p ^ 2 * q - 1 := by linear_combination (-1 : ℤ) * heq
  have hkp : k ≤ p - 1 := by
    by_contra h
    push Not at h
    have hpos : 0 ≤ (1 + p) * (p + q) := mul_nonneg (by linarith) (by linarith)
    have h3 : p * ((1 + p) * (p + q)) ≤ k * ((1 + p) * (p + q)) :=
      mul_le_mul_of_nonneg_right (by linarith) hpos
    have h4 : 0 ≤ p * q := mul_nonneg (by linarith) (by linarith)
    have h5 : 0 ≤ p ^ 3 := pow_nonneg (by linarith) 3
    have h6 : 0 ≤ p ^ 2 := pow_nonneg (by linarith) 2
    linarith
  have hd : 1 ≤ p - 1 - k := by omega
  have h2 : q - 1 = (1 + p) * (p * (p - 1) - (p - 1 - k) * (p + q)) := by
    linear_combination (-1 : ℤ) * h1
  have hh : 1 ≤ p * (p - 1) - (p - 1 - k) * (p + q) := by
    by_contra h
    push Not at h
    have : (1 + p) * (p * (p - 1) - (p - 1 - k) * (p + q)) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (by linarith) (by linarith)
    linarith
  have hpe : p + q = (p + 1) * (1 + (p * (p - 1) - (p - 1 - k) * (p + q))) := by
    linear_combination h2
  have h3 : (p + 1) * ((1 + (p - 1 - k) * (p + 1)) * (1 + (p * (p - 1) - (p - 1 - k) * (p + q)))
      - (p ^ 2 - p + 1)) = 0 := by
    linear_combination (-1 : ℤ) * h1 - (1 + (p - 1 - k) * (p + 1)) * hpe
  have hDe : (1 + (p - 1 - k) * (p + 1)) * (1 + (p * (p - 1) - (p - 1 - k) * (p + q)))
      = p ^ 2 - p + 1 := by
    rcases mul_eq_zero.mp h3 with h | h
    · linarith
    · linarith
  generalize hD : 1 + (p - 1 - k) * (p + 1) = D at hDe
  generalize he : 1 + (p * (p - 1) - (p - 1 - k) * (p + q)) = e at hDe hpe
  have hD2 : p + 2 ≤ D := by
    have : 0 ≤ (p - 1 - k - 1) * (p + 1) := mul_nonneg (by linarith) (by linarith)
    linarith
  have he1 : 2 ≤ e := by linarith
  have helt : e < p := by
    by_contra hc
    push Not at hc
    have h7 : (p + 2) * e ≤ D * e := mul_le_mul_of_nonneg_right hD2 (by linarith)
    have h8 : (p + 2) * p ≤ (p + 2) * e := mul_le_mul_of_nonneg_left hc (by linarith)
    linarith
  have hm : e - 3 = (p + 1) * (p - 2 - (p - 1 - k) * e) := by
    linear_combination hDe + e * hD
  generalize hmdef : p - 2 - (p - 1 - k) * e = m at hm
  have hm0 : m = 0 := by
    rcases lt_trichotomy m 0 with h | h | h
    · have : (p + 1) * m ≤ (p + 1) * (-1) := mul_le_mul_of_nonneg_left (by linarith) (by linarith)
      linarith
    · exact h
    · have : (p + 1) * 1 ≤ (p + 1) * m := mul_le_mul_of_nonneg_left (by linarith) (by linarith)
      linarith
  have he3 : e = 3 := by rw [hm0] at hm; linarith
  subst he3
  constructor
  · rw [hm0] at hmdef; linarith
  · linarith

/-- Two distinct primes with exponent exactly one, when `ω(n) ≥ 3` and `Ω(n) ≤ 4`. -/
lemma two_simple_primes (n : ℕ) (hω : 3 ≤ cardDistinctFactors n) (hΩ : cardFactors n ≤ 4) :
    ∃ p q, p ∈ n.primeFactors ∧ q ∈ n.primeFactors ∧ p ≠ q ∧
      n.factorization p = 1 ∧ n.factorization q = 1 := by
  rw [cardDistinctFactors_eq_card_primeFactors] at hω
  simp only [cardFactors_eq_sum_factorization, Finsupp.sum, Nat.support_factorization] at hΩ
  have hn : n ≠ 0 := by rintro rfl; simp at hω
  have hpos : ∀ p ∈ n.primeFactors, 1 ≤ n.factorization p := fun p hp =>
    (Nat.prime_of_mem_primeFactors hp).factorization_pos_of_dvd hn (Nat.dvd_of_mem_primeFactors hp)
  have hsplit := Finset.sum_filter_add_sum_filter_not n.primeFactors
    (fun p => n.factorization p = 1) n.factorization
  have hcard := Finset.card_filter_add_card_filter_not (s := n.primeFactors)
    (fun p => n.factorization p = 1)
  have hT : ∑ p ∈ n.primeFactors with n.factorization p = 1, n.factorization p =
      (n.primeFactors.filter (fun p => n.factorization p = 1)).card := by
    rw [Finset.card_eq_sum_ones]
    exact Finset.sum_congr rfl fun p hp => (Finset.mem_filter.mp hp).2
  have hU : (n.primeFactors.filter (fun p => ¬ n.factorization p = 1)).card • 2 ≤
      ∑ p ∈ n.primeFactors with ¬ n.factorization p = 1, n.factorization p := by
    apply Finset.card_nsmul_le_sum
    intro p hp
    have h1 := Finset.mem_filter.mp hp
    have := hpos p h1.1
    omega
  rw [smul_eq_mul] at hU
  have h2 : 1 < (n.primeFactors.filter (fun p => n.factorization p = 1)).card := by omega
  obtain ⟨p, hp, q, hq, hpq⟩ := Finset.one_lt_card.mp h2
  exact ⟨p, q, (Finset.mem_filter.mp hp).1, (Finset.mem_filter.mp hq).1, hpq,
    (Finset.mem_filter.mp hp).2, (Finset.mem_filter.mp hq).2⟩

lemma sigma_prime (p : ℕ) (hp : p.Prime) : ArithmeticFunction.sigma 1 p = 1 + p := by
  have := sigma_one_apply_prime_pow (i := 1) hp
  simpa [sum_range_succ] using this

/-- Splitting off a prime with exponent one. -/
lemma split_simple (n p : ℕ) (hp : p.Prime) (hn : n ≠ 0) (hf : n.factorization p = 1) :
    n = p * (n / p) ∧ ArithmeticFunction.sigma 1 n = (1 + p) * ArithmeticFunction.sigma 1 (n / p) := by
  have hcop := Nat.coprime_ordCompl hp hn
  rw [hf, pow_one] at hcop
  have hdvd : p ∣ n := Nat.dvd_of_factorization_pos (by omega)
  have hmul : n = p * (n / p) := (Nat.mul_div_cancel' hdvd).symm
  refine ⟨hmul, ?_⟩
  conv_lhs => rw [hmul]
  rw [isMultiplicative_sigma.map_mul_of_coprime hcop, sigma_prime p hp]

lemma odd_of_prime_ne_two (p : ℕ) (hp : p.Prime) (h2 : p ≠ 2) : ∃ s, p = 2 * s + 1 := by
  rcases hp.eq_two_or_odd' with h | ⟨s, hs⟩
  · exact absurd h h2
  · exact ⟨s, hs⟩

set_option maxHeartbeats 2000000 in
/-- **McCranie's conjecture for `ω(n) ≤ 2` or `Ω(n) ≤ 4`.** -/
theorem mcCranie_oddK (k n : ℕ) (hk1 : 1 < k) (hko : Odd k) (h : IsHyperperfect k n)
    (hsmall : cardDistinctFactors n ≤ 2 ∨ cardFactors n ≤ 4) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ n = p ^ 2 * q ∧ 2 * p = 3 * k + 1 ∧ q = 3 * k + 4 := by
  have hn1 : 1 < n := h.1
  have hn0 : n ≠ 0 := by omega
  -- n is odd
  have hnodd : ¬ 2 ∣ n := by
    intro h2
    by_cases hn2 : n = 2
    · subst hn2
      exact not_prime_pow k 2 1 Nat.prime_two (by simpa using h)
    · have := k_lt_of_dvd k n 2 h Nat.prime_two h2 hn2
      omega
  have hkoZ : Odd (k : ℤ) := (Int.odd_natCast k).mpr hko
  have hnoZ : Odd (n : ℤ) := (Int.odd_natCast n).mpr (Nat.odd_iff.mpr (by omega))
  have hpar := hyper_parity k n h
  by_cases hω : cardDistinctFactors n ≤ 2
  · -- at most two distinct prime factors
    rw [cardDistinctFactors_eq_card_primeFactors] at hω
    have hp2' : ∀ r : ℕ, r.Prime → 2 ≤ r := fun r hr => hr.two_le
    rcases (by omega : n.primeFactors.card = 0 ∨ n.primeFactors.card = 1 ∨
        n.primeFactors.card = 2) with hc | hc | hc
    · -- ω = 0
      exfalso
      have := Finset.card_eq_zero.mp hc
      rw [Nat.primeFactors_eq_empty] at this
      omega
    · -- ω = 1: prime power
      exfalso
      have hpp : IsPrimePow n := by
        rw [← cardDistinctFactors_eq_one_iff, cardDistinctFactors_eq_card_primeFactors]; exact hc
      obtain ⟨p, a, hp, -, rfl⟩ := (isPrimePow_nat_iff n).mp hpp
      exact not_prime_pow k p a hp h
    · -- ω = 2
      obtain ⟨p, q, hpq, hS⟩ := Finset.card_eq_two.mp hc
      have hpS : p ∈ n.primeFactors := by rw [hS]; simp
      have hqS : q ∈ n.primeFactors := by rw [hS]; simp
      have hp := Nat.prime_of_mem_primeFactors hpS
      have hq := Nat.prime_of_mem_primeFactors hqS
      have hpn := Nat.dvd_of_mem_primeFactors hpS
      have hqn := Nat.dvd_of_mem_primeFactors hqS
      have ha1 := hp.factorization_pos_of_dvd hn0 hpn
      have hb1 := hq.factorization_pos_of_dvd hn0 hqn
      have hn_eq : n = p ^ n.factorization p * q ^ n.factorization q := by
        conv_lhs => rw [← Nat.prod_factorization_pow_eq_self hn0]
        rw [Finsupp.prod, Nat.support_factorization, hS, Finset.prod_pair hpq]
      have hp2 : p ≠ 2 := by rintro rfl; exact hnodd hpn
      have hq2 : q ≠ 2 := by rintro rfl; exact hnodd hqn
      obtain ⟨s, hs⟩ := odd_of_prime_ne_two p hp hp2
      obtain ⟨t, ht⟩ := odd_of_prime_ne_two q hq hq2
      obtain ⟨j, hj⟩ := hko
      have := hp.two_le
      have := hq.two_le
      generalize n.factorization p = a at ha1 hn_eq
      generalize n.factorization q = b at hb1 hn_eq
      subst hn_eq
      have hσ := sigma_two a b hp hq hpq
      by_cases hmax : 3 ≤ max a b
      · exfalso
        rcases (mcCranie_two_prime k p q a b (by omega) hp hq hpq ha1 hb1 hmax).mp h with
          ⟨-, hk, -⟩ | ⟨-, hk, -⟩ <;> omega
      · have ha2 : a ≤ 2 := by omega
        have hb2 : b ≤ 2 := by omega
        have heq := h.2
        rw [hσ] at heq hpar
        push_cast at heq hpar
        interval_cases a <;> interval_cases b
        · -- p q
          exfalso
          have e1 : (k : ℤ) * ((1 + p) * (1 + q)) = (k + 1) * ((p : ℤ) * q + 1) - 2 := by
            simp only [sum_range_succ, sum_range_zero, pow_zero, pow_one, zero_add] at hpar
            linear_combination hpar
          have hno : Odd ((p : ℤ) * q) := by simpa using hnoZ
          exact parity4 k _ _ hkoZ hno e1 ⟨(s + 1) * (t + 1), by rw [hs, ht]; push_cast; ring⟩
        · -- p q^2
          have hkne : (k : ℤ) ≠ q - 1 := by omega
          simp only [sum_range_succ, sum_range_zero, pow_zero, pow_one, zero_add] at heq
          obtain ⟨h3, h4⟩ := caseB2 q p k (by omega) (by omega) (by omega) hkne
            (by linear_combination heq)
          exact ⟨q, p, hq, hp, hpq.symm, by ring, by omega, by omega⟩
        · -- p^2 q
          have hkne : (k : ℤ) ≠ p - 1 := by omega
          simp only [sum_range_succ, sum_range_zero, pow_zero, pow_one, zero_add] at heq
          obtain ⟨h3, h4⟩ := caseB2 p q k (by omega) (by omega) (by omega) hkne
            (by linear_combination heq)
          exact ⟨p, q, hp, hq, hpq, by ring, by omega, by omega⟩
        · -- p^2 q^2
          exfalso
          have e2 : (k : ℤ) * ((1 + p + p ^ 2) * (1 + q + q ^ 2)) =
              (k + 1) * ((p : ℤ) ^ 2 * q ^ 2 + 1) - 2 := by
            simp only [sum_range_succ, sum_range_zero, pow_zero, pow_one, zero_add] at hpar
            linear_combination hpar
          have hno : Odd ((p : ℤ) ^ 2 * q ^ 2) := by simpa using hnoZ
          refine parity_odd k _ _ hkoZ hno e2 ⟨2 * ((2 * s ^ 2 + 3 * s + 1) * (2 * t ^ 2 + 3 * t + 1))
            + (2 * s ^ 2 + 3 * s + 1) + (2 * t ^ 2 + 3 * t + 1), ?_⟩
          rw [hs, ht]; push_cast; ring
  · -- ω ≥ 3 and Ω ≤ 4: impossible
    exfalso
    have hΩ : cardFactors n ≤ 4 := hsmall.resolve_left hω
    obtain ⟨p, q, hpS, hqS, hpq, hfp, hfq⟩ := two_simple_primes n (by omega) hΩ
    have hp := Nat.prime_of_mem_primeFactors hpS
    have hq := Nat.prime_of_mem_primeFactors hqS
    obtain ⟨hn_eq, hσn⟩ := split_simple n p hp hn0 hfp
    have hn1' : n / p ≠ 0 := by intro h0; rw [h0, mul_zero] at hn_eq; exact hn0 hn_eq
    have hpdvd : p ∣ n := Nat.dvd_of_mem_primeFactors hpS
    have hqnd : ¬ q ∣ p := fun hd => hpq ((Nat.prime_dvd_prime_iff_eq hq hp).mp hd).symm
    have hfq' : (n / p).factorization q = 1 := by
      simp [Nat.factorization_div hpdvd, hfq, Nat.factorization_eq_zero_of_not_dvd hqnd]
    obtain ⟨-, hσn1⟩ := split_simple (n / p) q hq hn1' hfq'
    have hp2 : p ≠ 2 := by rintro rfl; exact hnodd hpdvd
    have hq2 : q ≠ 2 := by rintro rfl; exact hnodd (Nat.dvd_of_mem_primeFactors hqS)
    obtain ⟨s, hs⟩ := odd_of_prime_ne_two p hp hp2
    obtain ⟨t, ht⟩ := odd_of_prime_ne_two q hq hq2
    refine parity4 k n _ hkoZ hnoZ hpar ?_
    refine ⟨(s + 1) * (t + 1) * (ArithmeticFunction.sigma 1 (n / p / q) : ℤ), ?_⟩
    rw [hσn, hσn1, hs, ht]
    push_cast
    ring

end FactoryVerify.McCranieOddK

#print axioms FactoryVerify.McCranieOddK.mcCranie_two_prime
#print axioms FactoryVerify.McCranieOddK.both_exponents_ge_two
#print axioms FactoryVerify.McCranieOddK.mcCranie_oddK
