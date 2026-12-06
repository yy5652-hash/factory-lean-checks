import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Int.GCD
import Mathlib.Data.Int.ModEq
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Nat.Prime.Defs
import Mathlib.Tactic.Linarith

/-!
# OEIS A179524: vanishing of the partial sums modulo `p²` (finite verification)

`a(n) = ∑_k C(n,k)² C(n-k,k)² (-4)^k` (OEIS A179524) and `A(p) = ∑_{n<p} a(n)`.
Claim: `A(p) ≡ 0 (mod p²)` for every prime `p ≡ 11, 13, 17, 19 (mod 20)`.

This file defines the statement and proves it for every such prime `p < 200`
by `native_decide`. It is a finite check only, not a general proof.
-/

open Finset Int

namespace FactoryVerify.A179524VanishPublic

/-- OEIS A179524. -/
def a (n : ℕ) : ℤ :=
  ∑ k ∈ range (n + 1), ((n.choose k : ℤ) ^ 2 * ((n - k).choose k : ℤ) ^ 2) * (-4) ^ k

/-- `A(p) = ∑_{n<p} a(n)`. -/
def A (p : ℕ) : ℤ := ∑ n ∈ range p, a n

/-- multiplicative binomial -/
def chooseF (n : ℕ) : ℕ → ℕ
  | 0 => 1
  | k + 1 => chooseF n k * (n - k) / (k + 1)

lemma chooseF_eq (n k : ℕ) : chooseF n k = n.choose k := by
  induction k with
  | zero => simp [chooseF]
  | succ k ih =>
    rw [chooseF, ih, ← Nat.choose_succ_right_eq, Nat.mul_div_cancel _ (Nat.succ_pos k)]

def aF (n : ℕ) : ℤ :=
  ∑ k ∈ range (n + 1), ((chooseF n k : ℤ) ^ 2 * (chooseF (n - k) k : ℤ) ^ 2) * (-4) ^ k

def AF (p : ℕ) : ℤ := ∑ n ∈ range p, aF n

lemma AF_eq (p : ℕ) : AF p = A p := by
  simp only [AF, A, aF, a, chooseF_eq]

/-- Computation (uses `native_decide`). -/
theorem check : ∀ p : ℕ, p < 200 → p.Prime →
    (p % 20 = 11 ∨ p % 20 = 13 ∨ p % 20 = 17 ∨ p % 20 = 19) → AF p ≡ 0 [ZMOD (p : ℤ) ^ 2] := by
  native_decide

/-- For every prime `p < 200` with `p ≡ 11, 13, 17, 19 (mod 20)`: `A(p) ≡ 0 (mod p²)`. -/
theorem vanish_lt_200 (p : ℕ) (hp : p.Prime) (h200 : p < 200)
    (hc : p % 20 = 11 ∨ p % 20 = 13 ∨ p % 20 = 17 ∨ p % 20 = 19) :
    A p ≡ 0 [ZMOD (p : ℤ) ^ 2] := by
  rw [← AF_eq]; exact check p h200 hp hc

end FactoryVerify.A179524VanishPublic

#print axioms FactoryVerify.A179524VanishPublic.vanish_lt_200
