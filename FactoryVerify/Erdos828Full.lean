import Mathlib.Data.Nat.Totient
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.Nat.GCD.BigOperators
import Mathlib.NumberTheory.ArithmeticFunction.Misc
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Max
import Mathlib.Algebra.BigOperators.Associated
import Mathlib.Algebra.Order.BigOperators.Group.List
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Erdős Problem 828: classification of `φ(n) ∣ n + a` for bounded `ω(n)` and sublinear shift

Theorem (paper, Zenodo 10.5281/zenodo.24706237). Fix `r, L ≥ 1`, put `B_r = (4r)^(2^r - 1)`.
If `n > (2 B_r)^(L+1)`, `ω(n) ≤ r`, `|a| < n^(L/(L+1))`, then `φ(n) ∣ n + a` iff
`n = m t` with `gcd(m,t) = 1`, `m = 1` or `m = 2^u 3^v` (`u ≥ 1`), `Ω(t) ≤ L`, `a = -m (t - φ(t))`.

Here the shift condition is used in the equivalent integer form `|a|^(L+1) < n^L`.
-/

open Nat Finset

namespace FactoryVerify.Erdos828Full

/-! ## Converse direction -/

lemma totient_dvd_self_of_allowed (m u v : ℕ) (hm : m = 1 ∨ (1 ≤ u ∧ m = 2 ^ u * 3 ^ v)) :
    φ m ∣ m := by
  rcases hm with rfl | ⟨hu, rfl⟩
  · simp
  · have hcop : Nat.Coprime (2 ^ u) (3 ^ v) :=
      ((Nat.coprime_primes Nat.prime_two Nat.prime_three).mpr (by norm_num)).pow u v
    rw [Nat.totient_mul hcop]
    obtain ⟨u', rfl⟩ : ∃ u', u = u' + 1 := ⟨u - 1, by omega⟩
    rw [Nat.totient_prime_pow_succ Nat.prime_two, show (2 : ℕ) - 1 = 1 from rfl]
    rcases Nat.eq_zero_or_pos v with rfl | hv
    · simp only [pow_zero, Nat.totient_one, mul_one]
      exact ⟨2, by ring⟩
    · obtain ⟨v', rfl⟩ : ∃ v', v = v' + 1 := ⟨v - 1, by omega⟩
      rw [Nat.totient_prime_pow_succ Nat.prime_three, show (3 : ℕ) - 1 = 2 from rfl]
      exact ⟨3, by ring⟩

theorem converse (m t u v : ℕ) (a : ℤ) (hcop : Nat.Coprime m t)
    (hm : m = 1 ∨ (1 ≤ u ∧ m = 2 ^ u * 3 ^ v)) (ha : a = -(m : ℤ) * ((t : ℤ) - (φ t : ℤ))) :
    ((φ (m * t) : ℕ) : ℤ) ∣ ((m * t : ℕ) : ℤ) + a := by
  obtain ⟨c, hc⟩ := totient_dvd_self_of_allowed m u v hm
  have hc' : (m : ℤ) = (φ m : ℤ) * c := by exact_mod_cast hc
  refine ⟨(c : ℤ), ?_⟩
  rw [Nat.totient_mul hcop, ha]
  push_cast
  linear_combination (φ t : ℤ) * hc'

/-! ## Product inequalities -/

/-- `D = ∏ p`, `E = ∏ (p-1)`: `1 ≤ D`, `0 ≤ E ≤ D`, and `q (D - E) ≤ |R| D` if all `p ≥ q`. -/
lemma weier (R : Finset ℕ) (q : ℕ) (h : ∀ p ∈ R, q ≤ p ∧ 1 ≤ p) :
    1 ≤ ∏ p ∈ R, (p : ℤ) ∧ 0 ≤ ∏ p ∈ R, ((p : ℤ) - 1) ∧
      ∏ p ∈ R, ((p : ℤ) - 1) ≤ ∏ p ∈ R, (p : ℤ) ∧
      (q : ℤ) * (∏ p ∈ R, (p : ℤ) - ∏ p ∈ R, ((p : ℤ) - 1)) ≤ R.card * ∏ p ∈ R, (p : ℤ) := by
  induction R using Finset.induction_on with
  | empty => simp
  | insert p R hp ih =>
    obtain ⟨h1, h2, h3, h4⟩ := ih (fun x hx => h x (mem_insert_of_mem hx))
    obtain ⟨hqp, hp1⟩ := h p (mem_insert_self p R)
    have hp1' : (1 : ℤ) ≤ p := by exact_mod_cast hp1
    have hqp' : (q : ℤ) ≤ p := by exact_mod_cast hqp
    have hq0 : (0 : ℤ) ≤ q := by positivity
    rw [prod_insert hp, prod_insert hp, card_insert_of_notMem hp]
    push_cast
    generalize ∏ p ∈ R, (p : ℤ) = D at *
    generalize ∏ p ∈ R, ((p : ℤ) - 1) = E at *
    refine ⟨by nlinarith, mul_nonneg (by linarith) h2, ?_, ?_⟩
    · have : ((p : ℤ) - 1) * E ≤ ((p : ℤ) - 1) * D := mul_le_mul_of_nonneg_left h3 (by linarith)
      nlinarith
    · have e2 : (p : ℤ) * ((q : ℤ) * (D - E)) ≤ p * (R.card * D) :=
        mul_le_mul_of_nonneg_left h4 (by linarith)
      have e3 : (q : ℤ) * E ≤ p * D := mul_le_mul hqp' h3 h2 (by linarith)
      linarith

/-! ## The three contradictions -/

lemma L1 (n a k D E DR ER : ℤ) (hn : 0 < n) (hD : 1 ≤ D) (hDR : 1 ≤ DR) (hER : 0 ≤ ER)
    (hERDR : ER ≤ DR) (h2 : 2 * D * |a| < n) (hlt : k * E < D)
    (hs : k * (E * ER) * n = (n + a) * (D * DR)) : False := by
  have h1 : k * E * ER * n ≤ (D - 1) * ER * n :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by linarith) hER) hn.le
  have h2' : (D - 1) * ER * n ≤ (D - 1) * DR * n :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hERDR (by linarith)) hn.le
  have h3 : DR * ((n + a) * D - (D - 1) * n) ≤ 0 := by linarith
  have h4 : (n + a) * D - (D - 1) * n ≤ 0 := by
    by_contra hc
    push Not at hc
    have := mul_pos (by linarith : (0 : ℤ) < DR) hc
    linarith
  have h6 : D * (-a) ≤ D * |a| := mul_le_mul_of_nonneg_left (neg_le_abs a) (by linarith)
  have h7 : 0 ≤ D * |a| := mul_nonneg (by linarith) (abs_nonneg a)
  linarith

lemma L2 (n a k D E : ℤ) (hn : 0 < n) (hD : 1 ≤ D) (h2 : 2 * D * |a| < n)
    (hgt : D + 1 ≤ k * E) (hs : k * E * n = (n + a) * D) : False := by
  have h1 : (D + 1) * n ≤ k * E * n := mul_le_mul_of_nonneg_right hgt hn.le
  have h6 : D * a ≤ D * |a| := mul_le_mul_of_nonneg_left (le_abs_self a) (by linarith)
  have h7 : 0 ≤ D * |a| := mul_nonneg (by linarith) (abs_nonneg a)
  linarith

lemma L3 (n a k D E DR ER q c r : ℤ) (hn : 0 < n) (hD : 1 ≤ D) (hDR : 1 ≤ DR) (hER : 0 ≤ ER)
    (hERDR : ER ≤ DR) (hr : 1 ≤ r) (hc : c ≤ r) (hq : 4 * r * D ≤ q)
    (hw : q * (DR - ER) ≤ c * DR) (h2 : 2 * D * |a| < n) (hgt : D + 1 ≤ k * E)
    (hs : k * (E * ER) * n = (n + a) * (D * DR)) : False := by
  have hw1 : 4 * r * D * (DR - ER) ≤ q * (DR - ER) := mul_le_mul_of_nonneg_right hq (by linarith)
  have hw2 : c * DR ≤ r * DR := mul_le_mul_of_nonneg_right hc (by linarith)
  have hw3 : 4 * D * (DR - ER) ≤ DR := by
    by_contra hcon
    push Not at hcon
    have : r * DR < r * (4 * D * (DR - ER)) := mul_lt_mul_of_pos_left hcon (by linarith)
    linarith
  have h1 : (D + 1) * ER * n ≤ k * E * ER * n :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hgt hER) hn.le
  have h4 : (4 * D - 1) * DR ≤ 4 * D * ER := by linarith
  have h5 : (D + 1) * n * ((4 * D - 1) * DR) ≤ (D + 1) * n * (4 * D * ER) :=
    mul_le_mul_of_nonneg_left h4 (mul_nonneg (by linarith) hn.le)
  have h6 : 4 * D * ((D + 1) * ER * n) ≤ 4 * D * (k * E * ER * n) :=
    mul_le_mul_of_nonneg_left h1 (by linarith)
  have hs' : 4 * D * (k * (E * ER) * n) = 4 * D * ((n + a) * (D * DR)) := by rw [hs]
  have h7 : 0 ≤ DR * (4 * D * D * (n + a) - (D + 1) * (4 * D - 1) * n) := by linarith
  have h8 : 0 ≤ 4 * D * D * (n + a) - (D + 1) * (4 * D - 1) * n := by
    by_contra hcon
    push Not at hcon
    have := mul_neg_of_pos_of_neg (by linarith : (0 : ℤ) < DR) hcon
    linarith
  have h9 : 2 * D * n ≤ (3 * D - 1) * n := mul_le_mul_of_nonneg_right (by linarith) hn.le
  have h10 : 0 ≤ 2 * D * (2 * D * a - n) := by linarith
  have h12 : 0 ≤ 2 * D * a - n := by
    by_contra hc
    push Not at hc
    have := mul_neg_of_pos_of_neg (by linarith : (0 : ℤ) < 2 * D) hc
    linarith
  have : D * a ≤ D * |a| := mul_le_mul_of_nonneg_left (le_abs_self a) (by linarith)
  linarith

/-! ## The prime-divisor induction -/

lemma split_star (S P : Finset ℕ) (hPS : P ⊆ S) (n a k : ℤ)
    (hstar : k * (∏ p ∈ S, ((p : ℤ) - 1)) * n = (n + a) * ∏ p ∈ S, (p : ℤ)) :
    k * ((∏ p ∈ P, ((p : ℤ) - 1)) * ∏ p ∈ S \ P, ((p : ℤ) - 1)) * n =
      (n + a) * ((∏ p ∈ P, (p : ℤ)) * ∏ p ∈ S \ P, (p : ℤ)) := by
  rw [← prod_sdiff (f := fun p : ℕ => (p : ℤ)) hPS, ← prod_sdiff (f := fun p : ℕ => (p : ℤ) - 1) hPS] at hstar
  linear_combination hstar

lemma exp_identity (x : ℤ) (j : ℕ) : x ^ (2 ^ (j + 1) - 1) = x * (x ^ (2 ^ j - 1)) ^ 2 := by
  have h1 := Nat.one_le_two_pow (n := j)
  have he : 2 ^ (j + 1) - 1 = (2 ^ j - 1) * 2 + 1 := by
    rw [pow_succ]
    generalize 2 ^ j = M at *
    omega
  rw [he, pow_succ, pow_mul]
  ring

set_option maxHeartbeats 2000000 in
/-- **Prime-divisor induction**: some subset `P` of the prime factors has `k ∏(p-1) = ∏ p`. -/
lemma core (S : Finset ℕ) (hS : ∀ p ∈ S, p.Prime) (r : ℕ) (hr : 1 ≤ r) (hcard : S.card ≤ r)
    (n a k : ℤ) (hn : 0 < n) (hk : 1 ≤ k)
    (h2B : 2 * (4 * (r : ℤ)) ^ (2 ^ r - 1) * |a| < n)
    (hstar : k * (∏ p ∈ S, ((p : ℤ) - 1)) * n = (n + a) * ∏ p ∈ S, (p : ℤ)) :
    ∃ P ⊆ S, k * ∏ p ∈ P, ((p : ℤ) - 1) = ∏ p ∈ P, (p : ℤ) := by
  have h4r : (1 : ℤ) ≤ 4 * r := by
    have : (1 : ℤ) ≤ r := by exact_mod_cast hr
    linarith
  -- any `D ≤ (4r)^(2^j-1)` with `j ≤ r` gives `2 D |a| < n`
  have hsmall : ∀ (D : ℤ) (j : ℕ), j ≤ r → D ≤ (4 * (r : ℤ)) ^ (2 ^ j - 1) → 2 * D * |a| < n := by
    intro D j hj hD
    have h2j : 2 ^ j ≤ 2 ^ r := Nat.pow_le_pow_right (by norm_num) hj
    have hB : (4 * (r : ℤ)) ^ (2 ^ j - 1) ≤ (4 * (r : ℤ)) ^ (2 ^ r - 1) :=
      pow_le_pow_right₀ h4r (by omega)
    have : 2 * D * |a| ≤ 2 * (4 * (r : ℤ)) ^ (2 ^ r - 1) * |a| :=
      mul_le_mul_of_nonneg_right (by linarith) (abs_nonneg a)
    linarith
  have hS1 : ∀ T ⊆ S, ∀ p ∈ T, 0 ≤ p ∧ 1 ≤ p := fun T hT p hp =>
    ⟨Nat.zero_le _, (hS p (hT hp)).one_le⟩
  have claim : ∀ j, j ≤ S.card →
      (∃ P ⊆ S, k * ∏ p ∈ P, ((p : ℤ) - 1) = ∏ p ∈ P, (p : ℤ)) ∨
      (∃ P ⊆ S, P.card = j ∧ ∏ p ∈ P, (p : ℤ) ≤ (4 * (r : ℤ)) ^ (2 ^ j - 1) ∧
        ∏ p ∈ P, (p : ℤ) + 1 ≤ k * ∏ p ∈ P, ((p : ℤ) - 1)) := by
    intro j
    induction j with
    | zero =>
      intro _
      by_cases hk1 : k = 1
      · left; exact ⟨∅, empty_subset _, by simp [hk1]⟩
      · right; exact ⟨∅, empty_subset _, rfl, by simp, by simp; omega⟩
    | succ j ih =>
      intro hj
      rcases ih (by omega) with hl | ⟨P, hPS, hPc, hPD, hPk⟩
      · left; exact hl
      have hR : (S \ P).Nonempty := by
        rw [← card_pos, card_sdiff_of_subset hPS]; omega
      have hqR : (S \ P).min' hR ∈ S \ P := min'_mem _ _
      have hqmin : ∀ p ∈ S \ P, (S \ P).min' hR ≤ p := fun p hp => min'_le _ _ hp
      generalize (S \ P).min' hR = q at hqR hqmin
      have hqS := (mem_sdiff.mp hqR).1
      have hqP := (mem_sdiff.mp hqR).2
      have hq1 : (1 : ℤ) ≤ q := by exact_mod_cast (hS q hqS).one_le
      have hjr : j + 1 ≤ r := by omega
      obtain ⟨hDP1, hEP0, hEPD, -⟩ := weier P 0 (fun p hp => hS1 P hPS p hp)
      obtain ⟨hDR1, hER0, hERD, hw⟩ := weier (S \ P) q (fun p hp =>
        ⟨hqmin p hp, (hS p (mem_sdiff.mp hp).1).one_le⟩)
      have hRcard : ((S \ P).card : ℤ) ≤ r := by
        have := card_le_card (sdiff_subset (s := S) (t := P))
        exact_mod_cast (by omega : (S \ P).card ≤ r)
      have hsp := split_star S P hPS n a k hstar
      have hPa := hsmall _ j (by omega) hPD
      -- the next prime is small
      have hq_lt : (q : ℤ) < 4 * r * ∏ p ∈ P, (p : ℤ) := by
        by_contra hc
        push Not at hc
        exact L3 n a k _ _ _ _ q _ r hn hDP1 hDR1 hER0 hERD (by exact_mod_cast hr) hRcard hc hw
          hPa hPk hsp
      have hD' : (q : ℤ) * ∏ p ∈ P, (p : ℤ) ≤ (4 * (r : ℤ)) ^ (2 ^ (j + 1) - 1) := by
        rw [exp_identity]
        have e1 : (q : ℤ) * ∏ p ∈ P, (p : ℤ) ≤ 4 * r * (∏ p ∈ P, (p : ℤ)) * ∏ p ∈ P, (p : ℤ) :=
          mul_le_mul_of_nonneg_right hq_lt.le (by linarith)
        have e2 : (∏ p ∈ P, (p : ℤ)) * ∏ p ∈ P, (p : ℤ) ≤
            (4 * (r : ℤ)) ^ (2 ^ j - 1) * (4 * (r : ℤ)) ^ (2 ^ j - 1) :=
          mul_le_mul hPD hPD (by linarith) (by linarith)
        have e3 : 4 * (r : ℤ) * ((∏ p ∈ P, (p : ℤ)) * ∏ p ∈ P, (p : ℤ)) ≤
            4 * r * ((4 * (r : ℤ)) ^ (2 ^ j - 1) * (4 * (r : ℤ)) ^ (2 ^ j - 1)) :=
          mul_le_mul_of_nonneg_left e2 (by linarith)
        nlinarith
      have hPS' : insert q P ⊆ S := insert_subset hqS hPS
      have hsp' := split_star S (insert q P) hPS' n a k hstar
      rw [prod_insert hqP, prod_insert hqP] at hsp'
      obtain ⟨hDR1', hER0', hERD', -⟩ := weier (S \ insert q P) 0 (fun p hp =>
        hS1 _ sdiff_subset p hp)
      have hPa' := hsmall _ (j + 1) hjr hD'
      rcases lt_trichotomy (k * (((q : ℤ) - 1) * ∏ p ∈ P, ((p : ℤ) - 1))) ((q : ℤ) * ∏ p ∈ P, (p : ℤ))
        with hlt | heq | hgt
      · exfalso
        exact L1 n a k _ _ _ _ hn (by nlinarith) hDR1' hER0' hERD' hPa' hlt
          (by linear_combination hsp')
      · left
        exact ⟨insert q P, hPS', by rw [prod_insert hqP, prod_insert hqP]; exact heq⟩
      · right
        refine ⟨insert q P, hPS', by rw [card_insert_of_notMem hqP, hPc], ?_, ?_⟩
        · rw [prod_insert hqP]; exact hD'
        · rw [prod_insert hqP, prod_insert hqP]; linarith
  rcases claim S.card le_rfl with hl | ⟨P, hPS, hPc, hPD, hPk⟩
  · exact hl
  · exfalso
    have hPeq : P = S := eq_of_subset_of_card_le hPS (by omega)
    subst hPeq
    obtain ⟨hDP1, -, -, -⟩ := weier P 0 (fun p hp => hS1 P subset_rfl p hp)
    exact L2 n a k _ _ hn hDP1 (hsmall _ P.card hcard hPD) hPk (by linear_combination hstar)

/-! ## The prime set `P` is `∅`, `{2}` or `{2,3}` -/

lemma prime_mem_of_dvd_prod {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime) {l : ℕ} (hl : l.Prime)
    (h : l ∣ ∏ p ∈ P, p) : l ∈ P := by
  obtain ⟨p, hp, hlp⟩ := hl.prime.exists_mem_finset_dvd h
  rwa [(Nat.prime_dvd_prime_iff_eq hl (hP p hp)).mp hlp]

lemma not_sq_dvd_prod {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime) {l : ℕ} (hl : l.Prime) :
    ¬ l * l ∣ ∏ p ∈ P, p := by
  intro h
  have hlP : l ∈ P := prime_mem_of_dvd_prod hP hl (dvd_trans (dvd_mul_right l l) h)
  have e := mul_prod_erase P (fun p : ℕ => p) hlP
  rw [← e] at h
  have h2 : l ∣ ∏ p ∈ P.erase l, p := (Nat.mul_dvd_mul_iff_left hl.pos).mp h
  have := prime_mem_of_dvd_prod (fun p hp => hP p (mem_of_mem_erase hp)) hl h2
  simp at this

/-- If `∏_{p∈P} (p-1) ∣ ∏_{p∈P} p` for a set of primes `P`, then `P ⊆ {2,3}` and `3 ∈ P → 2 ∈ P`. -/
lemma classify (P : Finset ℕ) (hP : ∀ p ∈ P, p.Prime) (h : ∏ p ∈ P, (p - 1) ∣ ∏ p ∈ P, p) :
    (∀ p ∈ P, p = 2 ∨ p = 3) ∧ (3 ∈ P → 2 ∈ P) := by
  have hdiv : ∀ p ∈ P, p - 1 ∣ ∏ q ∈ P.erase p, q := by
    intro p hp
    have e1 := mul_prod_erase P (fun q : ℕ => q) hp
    have e2 := mul_prod_erase P (fun q : ℕ => q - 1) hp
    have h1 : p - 1 ∣ p * ∏ q ∈ P.erase p, q := by
      rw [e1]
      refine dvd_trans ?_ h
      rw [← e2]
      exact dvd_mul_right _ _
    have hcop : Nat.Coprime p (p - 1) := by
      rw [(hP p hp).coprime_iff_not_dvd]
      intro hd
      have h2 := (hP p hp).two_le
      have := Nat.le_of_dvd (by omega) hd
      omega
    exact hcop.symm.dvd_of_dvd_mul_left h1
  have hodd : ∀ p ∈ P, ∀ q ∈ P, p ≠ 2 → q ≠ 2 → p = q := by
    intro p hp q hq hp2 hq2
    by_contra hpq
    have hpo : 2 ∣ p - 1 := by
      obtain ⟨c, hc⟩ := (hP p hp).odd_of_ne_two hp2
      exact ⟨c, by omega⟩
    have hqo : 2 ∣ q - 1 := by
      obtain ⟨c, hc⟩ := (hP q hq).odd_of_ne_two hq2
      exact ⟨c, by omega⟩
    have hq' : q ∈ P.erase p := mem_erase.mpr ⟨Ne.symm hpq, hq⟩
    have e2 := mul_prod_erase P (fun x : ℕ => x - 1) hp
    have e3 := mul_prod_erase (P.erase p) (fun x : ℕ => x - 1) hq'
    have h3 : (p - 1) * (q - 1) ∣ ∏ x ∈ P, (x - 1) := by
      rw [← e2, ← e3, ← mul_assoc]
      exact dvd_mul_right _ _
    exact not_sq_dvd_prod hP Nat.prime_two (dvd_trans (dvd_trans (mul_dvd_mul hpo hqo) h3) h)
  have hmain : ∀ p ∈ P, p ≠ 2 → p = 3 ∧ 2 ∈ P := by
    intro p hp hp2
    have hsub : P.erase p ⊆ {2} := by
      intro q hq
      rw [mem_singleton]
      by_contra hq2
      exact (ne_of_mem_erase hq) (hodd q (mem_of_mem_erase hq) p hp hq2 hp2)
    have hp3 := (hP p hp).two_le
    have hd := hdiv p hp
    rcases subset_singleton_iff.mp hsub with he | he
    · rw [he, prod_empty] at hd
      have := Nat.le_of_dvd one_pos hd
      omega
    · rw [he, prod_singleton] at hd
      have := Nat.le_of_dvd two_pos hd
      have h2e : 2 ∈ P.erase p := by rw [he]; exact mem_singleton_self 2
      exact ⟨by omega, mem_of_mem_erase h2e⟩
  refine ⟨fun p hp => ?_, fun h3 => (hmain 3 h3 (by norm_num)).2⟩
  by_cases hp2 : p = 2
  · exact Or.inl hp2
  · exact Or.inr (hmain p hp hp2).1

lemma P_cases (P : Finset ℕ) (h23 : ∀ p ∈ P, p = 2 ∨ p = 3) (h32 : 3 ∈ P → 2 ∈ P) :
    P = ∅ ∨ P = {2} ∨ P = {2, 3} := by
  by_cases h2 : 2 ∈ P
  · by_cases h3 : 3 ∈ P
    · right; right
      ext x
      simp only [mem_insert, mem_singleton]
      constructor
      · intro hx; exact h23 x hx
      · rintro (rfl | rfl) <;> assumption
    · right; left
      ext x
      simp only [mem_singleton]
      constructor
      · intro hx
        rcases h23 x hx with rfl | rfl
        · rfl
        · exact absurd hx h3
      · rintro rfl; exact h2
  · left
    apply eq_empty_of_forall_notMem
    intro x hx
    rcases h23 x hx with rfl | rfl
    · exact h2 hx
    · exact h2 (h32 hx)

lemma cast_prod_sub (P : Finset ℕ) (hP : ∀ p ∈ P, p.Prime) :
    ((∏ p ∈ P, (p - 1) : ℕ) : ℤ) = ∏ p ∈ P, ((p : ℤ) - 1) := by
  rw [Nat.cast_prod]
  refine prod_congr rfl fun p hp => ?_
  rw [Nat.cast_sub (hP p hp).one_le, Nat.cast_one]

/-- The `m`-part: from `k ∏_P (p-1) = ∏_P p` with `P ∈ {∅,{2},{2,3}}`, `m = ∏_P p^{e_p}` is
`1` or `2^u 3^v` (`u ≥ 1`) and `k φ(m) = m`. -/
lemma m_part (P : Finset ℕ) (e : ℕ → ℕ) (k : ℤ) (hP : P = ∅ ∨ P = {2} ∨ P = {2, 3})
    (he : ∀ p ∈ P, 1 ≤ e p)
    (hPk : k * ∏ p ∈ P, ((p : ℤ) - 1) = ∏ p ∈ P, (p : ℤ)) :
    ∃ u v : ℕ, (∏ p ∈ P, p ^ e p = 1 ∨ (1 ≤ u ∧ ∏ p ∈ P, p ^ e p = 2 ^ u * 3 ^ v)) ∧
      k * (φ (∏ p ∈ P, p ^ e p) : ℤ) = ((∏ p ∈ P, p ^ e p : ℕ) : ℤ) := by
  rcases hP with rfl | rfl | rfl
  · rw [prod_empty, prod_empty, mul_one] at hPk
    refine ⟨0, 0, Or.inl prod_empty, ?_⟩
    rw [prod_empty, hPk]
    simp
  · rw [prod_singleton, prod_singleton] at hPk
    have hk : k = 2 := by norm_num at hPk; exact hPk
    have he2 := he 2 (mem_singleton_self 2)
    obtain ⟨u, hu⟩ : ∃ u, e 2 = u + 1 := ⟨e 2 - 1, by omega⟩
    refine ⟨e 2, 0, Or.inr ⟨he2, by rw [prod_singleton]; ring⟩, ?_⟩
    rw [prod_singleton, hu, Nat.totient_prime_pow_succ Nat.prime_two, hk,
      show (2 : ℕ) - 1 = 1 from rfl]
    push_cast
    ring
  · have h23 : (2 : ℕ) ≠ 3 := by norm_num
    rw [prod_pair h23, prod_pair h23] at hPk
    have hk : k = 3 := by norm_num at hPk; linarith
    have he2 := he 2 (by simp)
    have he3 := he 3 (by simp)
    obtain ⟨u, hu⟩ : ∃ u, e 2 = u + 1 := ⟨e 2 - 1, by omega⟩
    obtain ⟨v, hv⟩ : ∃ v, e 3 = v + 1 := ⟨e 3 - 1, by omega⟩
    refine ⟨e 2, e 3, Or.inr ⟨he2, prod_pair h23⟩, ?_⟩
    have hcop : Nat.Coprime (2 ^ (u + 1)) (3 ^ (v + 1)) :=
      ((Nat.coprime_primes Nat.prime_two Nat.prime_three).mpr h23).pow _ _
    rw [prod_pair h23, hu, hv, Nat.totient_mul hcop, Nat.totient_prime_pow_succ Nat.prime_two,
      Nat.totient_prime_pow_succ Nat.prime_three, hk, show (2 : ℕ) - 1 = 1 from rfl,
      show (3 : ℕ) - 1 = 2 from rfl]
    push_cast
    ring

/-! ## Totient and `Ω` estimates for the `t`-part -/

lemma hstar_of (n : ℕ) (k a : ℤ) (h : (n : ℤ) + a = (φ n : ℤ) * k) :
    k * (∏ p ∈ n.primeFactors, ((p : ℤ) - 1)) * n = (n + a) * ∏ p ∈ n.primeFactors, (p : ℤ) := by
  have e := Nat.totient_mul_prod_primeFactors n
  have e' : (φ n : ℤ) * ∏ p ∈ n.primeFactors, (p : ℤ) =
      (n : ℤ) * ∏ p ∈ n.primeFactors, ((p : ℤ) - 1) := by
    have h := congrArg (Nat.cast : ℕ → ℤ) e
    rw [Nat.cast_mul, Nat.cast_mul, cast_prod_sub _ (fun p hp => Nat.prime_of_mem_primeFactors hp),
      Nat.cast_prod] at h
    exact h
  rw [h]
  linear_combination (-k) * e'

/-- `φ(t) p ≤ t (p - 1)` for every prime `p ∣ t`. -/
lemma totient_mul_le (t p : ℕ) (hp : p ∈ t.primeFactors) : φ t * p ≤ t * (p - 1) := by
  have e := Nat.totient_mul_prod_primeFactors t
  have e1 := mul_prod_erase t.primeFactors (fun q : ℕ => q) hp
  have e2 := mul_prod_erase t.primeFactors (fun q : ℕ => q - 1) hp
  rw [← e1, ← e2] at e
  have hle : ∏ q ∈ t.primeFactors.erase p, (q - 1) ≤ ∏ q ∈ t.primeFactors.erase p, q :=
    Finset.prod_le_prod (fun q _ => Nat.sub_le q 1)
  have hpos : 0 < ∏ q ∈ t.primeFactors.erase p, q :=
    prod_pos (fun q hq => (Nat.prime_of_mem_primeFactors (mem_of_mem_erase hq)).pos)
  generalize ∏ q ∈ t.primeFactors.erase p, q = X at *
  generalize ∏ q ∈ t.primeFactors.erase p, (q - 1) = Y at *
  have h1 : φ t * p * X ≤ t * (p - 1) * X := by
    calc φ t * p * X = t * (p - 1) * Y := by simp only [mul_assoc] at e ⊢; exact e
      _ ≤ t * (p - 1) * X := Nat.mul_le_mul_left _ hle
  exact Nat.le_of_mul_le_mul_right h1 hpos

/-- `minFac(t)^Ω(t) ≤ t`. -/
lemma minFac_pow_le (t : ℕ) (ht : t ≠ 0) :
    t.minFac ^ ArithmeticFunction.cardFactors t ≤ t := by
  rw [ArithmeticFunction.cardFactors_apply]
  conv_rhs => rw [← Nat.prod_primeFactorsList ht]
  apply List.pow_length_le_prod
  intro x hx
  exact Nat.minFac_le_of_dvd (Nat.prime_of_mem_primeFactorsList hx).two_le
    (Nat.dvd_of_mem_primeFactorsList hx)

/-- **The `Ω(t) ≤ L` step** (integer form of `t - φ(t) ≥ t^{1-1/Ω(t)}` against `|a| < n^{L/(L+1)}`). -/
lemma omega_bound (m t L : ℕ) (a : ℤ) (hm : 1 ≤ m) (ht : 1 ≤ t)
    (ha : |a| = (m : ℤ) * ((t : ℤ) - φ t)) (hshift : |a| ^ (L + 1) < ((m : ℤ) * t) ^ L) :
    ArithmeticFunction.cardFactors t ≤ L := by
  by_contra hc
  push Not at hc
  obtain ⟨g, hg⟩ : ∃ g, ArithmeticFunction.cardFactors t = g + 1 := ⟨ArithmeticFunction.cardFactors t - 1, by omega⟩
  have hLg : L ≤ g := by omega
  have ht1 : t ≠ 1 := by
    rintro rfl
    simp [ArithmeticFunction.cardFactors_apply] at hg
  have ht0 : t ≠ 0 := by omega
  have hpP : t.minFac ∈ t.primeFactors :=
    Nat.mem_primeFactors.mpr ⟨Nat.minFac_prime ht1, Nat.minFac_dvd t, ht0⟩
  have hp2 := (Nat.minFac_prime ht1).two_le
  have h1 := totient_mul_le t _ hpP
  have h2 := minFac_pow_le t ht0
  rw [hg] at h2
  have h1' : (t : ℤ) ≤ ((t : ℤ) - φ t) * (t.minFac : ℤ) := by
    have : ((φ t * t.minFac : ℕ) : ℤ) ≤ ((t * (t.minFac - 1) : ℕ) : ℤ) := by exact_mod_cast h1
    push_cast [Nat.cast_sub (by omega : 1 ≤ t.minFac)] at this
    linarith
  have h2' : (t.minFac : ℤ) ^ (g + 1) ≤ t := by exact_mod_cast h2
  have hw0 : (0 : ℤ) ≤ (t : ℤ) - φ t := by
    have : ((φ t : ℕ) : ℤ) ≤ t := by exact_mod_cast Nat.totient_le t
    linarith
  have htZ : (0 : ℤ) < t := by exact_mod_cast (by omega : 0 < t)
  have hmZ : (1 : ℤ) ≤ m := by exact_mod_cast hm
  have h3 : (t : ℤ) ^ (g + 1) ≤ ((t : ℤ) - φ t) ^ (g + 1) * t := by
    calc (t : ℤ) ^ (g + 1) ≤ (((t : ℤ) - φ t) * t.minFac) ^ (g + 1) :=
          pow_le_pow_left₀ htZ.le h1' _
      _ = ((t : ℤ) - φ t) ^ (g + 1) * (t.minFac : ℤ) ^ (g + 1) := mul_pow _ _ _
      _ ≤ ((t : ℤ) - φ t) ^ (g + 1) * t := mul_le_mul_of_nonneg_left h2' (pow_nonneg hw0 _)
  have h4 : (t : ℤ) ^ g ≤ ((t : ℤ) - φ t) ^ (g + 1) := by
    rw [pow_succ (t : ℤ) g] at h3
    exact le_of_mul_le_mul_right h3 htZ
  have h5 : ((m : ℤ) * t) ^ g ≤ |a| ^ (g + 1) := by
    calc ((m : ℤ) * t) ^ g = (m : ℤ) ^ g * (t : ℤ) ^ g := mul_pow _ _ _
      _ ≤ (m : ℤ) ^ (g + 1) * ((t : ℤ) - φ t) ^ (g + 1) :=
          mul_le_mul (pow_le_pow_right₀ hmZ (by omega)) h4 (by positivity) (by positivity)
      _ = |a| ^ (g + 1) := by rw [ha, mul_pow]
  have hN1 : (1 : ℤ) ≤ (m : ℤ) * t := by nlinarith
  have e1 : (|a| ^ (L + 1)) ^ (g + 1) < (((m : ℤ) * t) ^ L) ^ (g + 1) :=
    pow_lt_pow_left₀ hshift (by positivity) (by omega)
  have e2 : (((m : ℤ) * t) ^ g) ^ (L + 1) ≤ (|a| ^ (g + 1)) ^ (L + 1) :=
    pow_le_pow_left₀ (by positivity) h5 _
  have e3 : ((m : ℤ) * t) ^ (L * (g + 1)) ≤ ((m : ℤ) * t) ^ (g * (L + 1)) :=
    pow_le_pow_right₀ hN1 (by nlinarith)
  rw [← pow_mul, ← pow_mul] at e1 e2
  rw [mul_comm (L + 1) (g + 1)] at e1
  linarith

/-! ## Main theorems -/

set_option maxHeartbeats 4000000 in
/-- **Erdős 828, forward direction.** -/
theorem forward (r L n : ℕ) (a : ℤ) (hr : 1 ≤ r)
    (hn : (2 * (4 * r) ^ (2 ^ r - 1)) ^ (L + 1) < n)
    (hω : ArithmeticFunction.cardDistinctFactors n ≤ r)
    (hshift : |a| ^ (L + 1) < (n : ℤ) ^ L)
    (hdvd : (φ n : ℤ) ∣ (n : ℤ) + a) :
    ∃ m t u v : ℕ, n = m * t ∧ Nat.Coprime m t ∧ (m = 1 ∨ (1 ≤ u ∧ m = 2 ^ u * 3 ^ v)) ∧
      ArithmeticFunction.cardFactors t ≤ L ∧ a = -(m : ℤ) * ((t : ℤ) - (φ t : ℤ)) := by
  rw [ArithmeticFunction.cardDistinctFactors_eq_card_primeFactors] at hω
  have hSp : ∀ p ∈ n.primeFactors, p.Prime := fun p hp => Nat.prime_of_mem_primeFactors hp
  have hn0 : 0 < n := lt_of_le_of_lt (Nat.zero_le _) hn
  have hnZ : (0 : ℤ) < n := by exact_mod_cast hn0
  have hB1 : (1 : ℤ) ≤ 2 * (4 * (r : ℤ)) ^ (2 ^ r - 1) := by
    have hr' : (1 : ℤ) ≤ r := by exact_mod_cast hr
    have : (1 : ℤ) ≤ (4 * (r : ℤ)) ^ (2 ^ r - 1) := one_le_pow₀ (by linarith)
    linarith
  -- `2 B_r |a| < n`
  have h2B : 2 * (4 * (r : ℤ)) ^ (2 ^ r - 1) * |a| < n := by
    have hnZ' : (2 * (4 * (r : ℤ)) ^ (2 ^ r - 1)) ^ (L + 1) < (n : ℤ) := by exact_mod_cast hn
    have : (2 * (4 * (r : ℤ)) ^ (2 ^ r - 1) * |a|) ^ (L + 1) < (n : ℤ) ^ (L + 1) := by
      rw [mul_pow (2 * (4 * (r : ℤ)) ^ (2 ^ r - 1)) |a| (L + 1), pow_succ' (n : ℤ) L]
      exact mul_lt_mul'' hnZ' hshift (by positivity) (by positivity)
    exact lt_of_pow_lt_pow_left₀ (L + 1) hnZ.le this
  -- the cofactor `k`
  obtain ⟨k, hk⟩ := hdvd
  have hφ0 : (0 : ℤ) < φ n := by exact_mod_cast Nat.totient_pos.mpr hn0
  have ha_lt : |a| < n := by
    have := mul_le_mul_of_nonneg_right hB1 (abs_nonneg a)
    linarith
  have hk1 : 1 ≤ k := by
    have hpos : 0 < (n : ℤ) + a := by have := neg_abs_le a; linarith
    rw [hk] at hpos
    have := pos_of_mul_pos_right hpos hφ0.le
    omega
  -- prime-divisor induction
  have hstar := hstar_of n k a hk
  obtain ⟨P, hPS, hPk⟩ := core n.primeFactors hSp r hr hω n a k hnZ hk1 h2B hstar
  have hPp : ∀ p ∈ P, p.Prime := fun p hp => hSp p (hPS hp)
  have hPdvd : ∏ p ∈ P, (p - 1) ∣ ∏ p ∈ P, p := by
    rw [← Int.natCast_dvd_natCast]
    exact ⟨k, by rw [cast_prod_sub P hPp, Nat.cast_prod, ← hPk]; ring⟩
  obtain ⟨h23, h32⟩ := classify P hPp hPdvd
  have he : ∀ p ∈ P, 1 ≤ n.factorization p := by
    intro p hp
    have := Finsupp.mem_support_iff.mp (show p ∈ n.factorization.support from hPS hp)
    omega
  obtain ⟨u, v, hmform, hkm⟩ := m_part P n.factorization k (P_cases P h23 h32) he hPk
  -- the splitting `n = m t`
  have hnprod : ∏ p ∈ n.primeFactors, p ^ n.factorization p = n :=
    Nat.prod_factorization_pow_eq_self hn0.ne'
  have hsplit := prod_sdiff (f := fun p => p ^ n.factorization p) hPS
  have hcop : Nat.Coprime (∏ p ∈ P, p ^ n.factorization p)
      (∏ p ∈ n.primeFactors \ P, p ^ n.factorization p) := by
    apply Nat.Coprime.prod_left
    intro p hp
    apply Nat.Coprime.prod_right
    intro q hq
    apply Nat.Coprime.pow
    rw [Nat.coprime_primes (hPp p hp) (hSp q (mem_sdiff.mp hq).1)]
    rintro rfl
    exact (mem_sdiff.mp hq).2 hp
  generalize ∏ p ∈ P, p ^ n.factorization p = m at hmform hkm hcop hsplit
  generalize ∏ p ∈ n.primeFactors \ P, p ^ n.factorization p = t at hcop hsplit
  have hnmt : n = m * t := by rw [← hnprod, ← hsplit, mul_comm]
  have hm1 : 1 ≤ m := by
    rcases Nat.eq_zero_or_pos m with h0 | h0
    · rw [h0, zero_mul] at hnmt; omega
    · exact h0
  have ht1 : 1 ≤ t := by
    rcases Nat.eq_zero_or_pos t with h0 | h0
    · rw [h0, mul_zero] at hnmt; omega
    · exact h0
  have hφn : (φ n : ℤ) = (φ m : ℤ) * φ t := by
    rw [hnmt, Nat.totient_mul hcop]; push_cast; ring
  have hn' : (n : ℤ) = m * t := by rw [hnmt]; push_cast; ring
  have ha : a = -(m : ℤ) * ((t : ℤ) - (φ t : ℤ)) := by
    rw [hφn, hn'] at hk
    linear_combination hk + (φ t : ℤ) * hkm
  have habs : |a| = (m : ℤ) * ((t : ℤ) - φ t) := by
    have hw0 : (0 : ℤ) ≤ (t : ℤ) - φ t := by
      have : ((φ t : ℕ) : ℤ) ≤ t := by exact_mod_cast Nat.totient_le t
      linarith
    have hm0 : (0 : ℤ) ≤ m := by positivity
    rw [ha, abs_of_nonpos (by nlinarith)]
    ring
  refine ⟨m, t, u, v, hnmt, hcop, hmform, ?_, ha⟩
  exact omega_bound m t L a hm1 ht1 habs (by rw [← hn']; exact hshift)

/-- **Erdős 828, full classification** (paper's main theorem, shift in integer form
`|a|^(L+1) < n^L`, i.e. `|a| < n^(L/(L+1))`). -/
theorem erdos828_classification (r L n : ℕ) (a : ℤ) (hr : 1 ≤ r)
    (hn : (2 * (4 * r) ^ (2 ^ r - 1)) ^ (L + 1) < n)
    (hω : ArithmeticFunction.cardDistinctFactors n ≤ r)
    (hshift : |a| ^ (L + 1) < (n : ℤ) ^ L) :
    (φ n : ℤ) ∣ (n : ℤ) + a ↔
      ∃ m t u v : ℕ, n = m * t ∧ Nat.Coprime m t ∧ (m = 1 ∨ (1 ≤ u ∧ m = 2 ^ u * 3 ^ v)) ∧
        ArithmeticFunction.cardFactors t ≤ L ∧ a = -(m : ℤ) * ((t : ℤ) - (φ t : ℤ)) := by
  constructor
  · exact forward r L n a hr hn hω hshift
  · rintro ⟨m, t, u, v, rfl, hcop, hm, -, ha⟩
    exact converse m t u v a hcop hm ha

/-- The real-power shift condition `|a| < n^(L/(L+1))` is equivalent to `|a|^(L+1) < n^L`. -/
lemma shift_iff (n L : ℕ) (a : ℤ) :
    |(a : ℝ)| < (n : ℝ) ^ ((L : ℝ) / (L + 1)) ↔ |a| ^ (L + 1) < (n : ℤ) ^ L := by
  have hx : (0 : ℝ) ≤ |(a : ℝ)| := abs_nonneg _
  have hy : (0 : ℝ) ≤ (n : ℝ) ^ ((L : ℝ) / (L + 1)) := Real.rpow_nonneg (Nat.cast_nonneg n) _
  rw [← pow_lt_pow_iff_left₀ hx hy (Nat.succ_ne_zero L)]
  rw [← Real.rpow_natCast ((n : ℝ) ^ ((L : ℝ) / (L + 1))) (L + 1),
    ← Real.rpow_mul (Nat.cast_nonneg n)]
  have h : (L : ℝ) / (L + 1) * ((L + 1 : ℕ) : ℝ) = ((L : ℕ) : ℝ) := by
    push_cast
    field_simp
  rw [h, Real.rpow_natCast]
  constructor <;> intro h' <;> exact_mod_cast h'

/-- **Erdős 828, full classification, real-power form** exactly as in the paper:
`n > (2 B_r)^(L+1)`, `ω(n) ≤ r`, `|a| < n^(L/(L+1))`. -/
theorem erdos828_classification_rpow (r L n : ℕ) (a : ℤ) (hr : 1 ≤ r)
    (hn : (2 * (4 * r) ^ (2 ^ r - 1)) ^ (L + 1) < n)
    (hω : ArithmeticFunction.cardDistinctFactors n ≤ r)
    (hshift : |(a : ℝ)| < (n : ℝ) ^ ((L : ℝ) / (L + 1))) :
    (φ n : ℤ) ∣ (n : ℤ) + a ↔
      ∃ m t u v : ℕ, n = m * t ∧ Nat.Coprime m t ∧ (m = 1 ∨ (1 ≤ u ∧ m = 2 ^ u * 3 ^ v)) ∧
        ArithmeticFunction.cardFactors t ≤ L ∧ a = -(m : ℤ) * ((t : ℤ) - (φ t : ℤ)) :=
  erdos828_classification r L n a hr hn hω ((shift_iff n L a).mp hshift)

end FactoryVerify.Erdos828Full

#print axioms FactoryVerify.Erdos828Full.core
#print axioms FactoryVerify.Erdos828Full.classify
#print axioms FactoryVerify.Erdos828Full.omega_bound
#print axioms FactoryVerify.Erdos828Full.forward
#print axioms FactoryVerify.Erdos828Full.erdos828_classification
#print axioms FactoryVerify.Erdos828Full.erdos828_classification_rpow
