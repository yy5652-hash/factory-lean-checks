import Mathlib.NumberTheory.ArithmeticFunction.Misc
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# McCranie's conjecture: the two-prime characterization

Related Zenodo record title:
* "McCranie猜想在至多两种素因子或Ω(n)≤4时成立"
* "McCranie超完全数猜想对至多两个不同素因子的数成立"

Main theorem (`mcCranie_two_prime`): let `k ≥ 1`, `p ≠ q` primes, `a b ≥ 1`, `max a b ≥ 3`.
Then `p^a q^b` is `k`-hyperperfect iff, up to swapping `(p,a)` and `(q,b)`,
`b = 1`, `k = p - 1`, `q = p^(a+1) - p + 1`.

`n` is `k`-hyperperfect iff `n > 1` and `n = 1 + k (σ(n) - n - 1)` (computed in `ℤ`).
-/

open ArithmeticFunction Finset

namespace FactoryVerify.McCranie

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

end FactoryVerify.McCranie

#print axioms FactoryVerify.McCranie.mcCranie_two_prime
#print axioms FactoryVerify.McCranie.both_exponents_ge_two
