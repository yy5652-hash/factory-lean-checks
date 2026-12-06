import Mathlib.Data.Nat.Choose.Central
import Mathlib.Data.Nat.ModEq
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Nat.Prime.Defs
import Mathlib.Tactic.Linarith

/-!
# OEIS A079727: the congruence `a(p²) ≡ 8 + p² (mod p³)` (finite verification)

`a(N) = ∑_{k ≤ N} C(2k,k)³` (OEIS A079727). For primes `p ≡ 3, 5, 6 (mod 7)`
(OEIS A003625) the congruence `a(p²) ≡ 8 + p² (mod p³)` is claimed.

This file defines the statement and proves it for every such prime `p < 60`
by `native_decide`. It is a finite check only, not a general proof.
-/

open Finset

namespace FactoryVerify.A079727C1

/-- OEIS A079727. -/
def a (N : ℕ) : ℕ := ∑ k ∈ range (N + 1), (Nat.centralBinom k) ^ 3

/-- The statement at the prime `p`. -/
def C1 (f : ℕ → ℕ) (p : ℕ) : Prop := f (p ^ 2) ≡ 8 + p ^ 2 [MOD p ^ 3]

instance (f : ℕ → ℕ) (p : ℕ) : Decidable (C1 f p) := by unfold C1; infer_instance

/-- one pass computing `(centralBinom N, a N)` -/
def acc : ℕ → ℕ × ℕ
  | 0 => (1, 1)
  | k + 1 =>
    match acc k with
    | (c, s) => (c * (2 * (2 * k + 1)) / (k + 1), s + (c * (2 * (2 * k + 1)) / (k + 1)) ^ 3)

lemma acc_eq : ∀ N, acc N = (Nat.centralBinom N, a N)
  | 0 => by simp [acc, a]
  | k + 1 => by
    have ih := acc_eq k
    have hc : Nat.centralBinom k * (2 * (2 * k + 1)) / (k + 1) = Nat.centralBinom (k + 1) := by
      rw [mul_comm, ← Nat.succ_mul_centralBinom_succ, Nat.mul_div_cancel_left _ (Nat.succ_pos k)]
    rw [acc, ih]
    simp only [hc, a, sum_range_succ _ (k + 1)]

def aF (N : ℕ) : ℕ := (acc N).2

lemma aF_eq : aF = a := funext fun N => by simp [aF, acc_eq]

/-- Computation (uses `native_decide`). -/
theorem check : ∀ p, p < 60 → p.Prime → (p % 7 = 3 ∨ p % 7 = 5 ∨ p % 7 = 6) → C1 aF p := by
  native_decide

/-- For every prime `p < 60` with `p ≡ 3, 5, 6 (mod 7)`: `a(p²) ≡ 8 + p² (mod p³)`. -/
theorem a_p_sq_lt_60 (p : ℕ) (hp : p.Prime) (h7 : p % 7 = 3 ∨ p % 7 = 5 ∨ p % 7 = 6)
    (h60 : p < 60) : a (p ^ 2) ≡ 8 + p ^ 2 [MOD p ^ 3] := by
  have h := check p h60 hp h7
  rw [aF_eq] at h
  exact h

end FactoryVerify.A079727C1

#print axioms FactoryVerify.A079727C1.a_p_sq_lt_60
