import Mathlib.Data.Nat.Totient
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Erdős Problem 828 — the converse direction of the classification

Related Zenodo record title: "Erdős 第828题给出素因子数有界且位移次线性增长时φ(n)整除n+a的充要条件".

Paper theorem: for `n > (2B_r)^{L+1}`, `ω(n) ≤ r`, `|a| < n^{L/(L+1)}`, `φ(n) ∣ n + a` iff
`n = m t` with `gcd(m,t) = 1`, `m = 1` or `m = 2^u 3^v` (`u ≥ 1`), `Ω(t) ≤ L`, `a = -m(t - φ(t))`;
"the converse needs no size hypothesis".

Here (partial): the converse direction is proved in full generality (no size hypothesis, no
`Ω(t)` condition needed). The forward direction (Pomerance-type recursion) is not formalized.
-/

namespace FactoryVerify.Erdos828

open Nat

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

/-- **Converse direction** of the classification (no size hypothesis). -/
theorem converse (m t u v : ℕ) (a : ℤ) (hcop : Nat.Coprime m t)
    (hm : m = 1 ∨ (1 ≤ u ∧ m = 2 ^ u * 3 ^ v)) (ha : a = -(m : ℤ) * ((t : ℤ) - (φ t : ℤ))) :
    ((φ (m * t) : ℕ) : ℤ) ∣ ((m * t : ℕ) : ℤ) + a := by
  obtain ⟨c, hc⟩ := totient_dvd_self_of_allowed m u v hm
  have hc' : (m : ℤ) = (φ m : ℤ) * c := by exact_mod_cast hc
  refine ⟨(c : ℤ), ?_⟩
  rw [Nat.totient_mul hcop, ha]
  push_cast
  linear_combination (φ t : ℤ) * hc'

end FactoryVerify.Erdos828

#print axioms FactoryVerify.Erdos828.converse
