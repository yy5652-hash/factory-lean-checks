import Mathlib.Data.Nat.Sqrt
import Mathlib.Data.List.Range
import Mathlib.Tactic.Linarith

/-!
# OEIS A256544 — sums of three values `⌊T(x)/m⌋` (finite verification)

Related Zenodo record title: "OEIS A256544对每个固定m仅有有限个例外".

Claim: for each fixed `m ≥ 1`, all but finitely many `n` are `⌊T(x)/m⌋ + ⌊T(y)/m⌋ + ⌊T(z)/m⌋`
(`T(x) = x(x+1)/2`), with no exceptions at all when `m = s²b`, `s` odd, `b ∈ {1,2,3,5,7,13,15,21}`.

Here (partial): the representability predicate is defined, and for the "no exceptions" moduli
`m ∈ {1,2,3,5,7,13,15,21}` (s = 1) and `m ∈ {9,18,27,45,63,25}` (s = 3, 5) every `n ≤ 1000`
is shown representable by `native_decide`. The tail statement for general `m` is not formalized.
-/

namespace FactoryVerify.A256544

def T (x : ℕ) : ℕ := x * (x + 1) / 2

/-- `n` is a sum of three values `⌊T(·)/m⌋`. -/
def Rep (m n : ℕ) : Prop := ∃ x y z, n = T x / m + T y / m + T z / m

def chk (m n : ℕ) : Bool :=
  let B := Nat.sqrt (2 * m * (n + 1)) + 2
  (List.range B).any fun x => (List.range B).any fun y => (List.range B).any fun z =>
    decide (n = T x / m + T y / m + T z / m)

lemma chk_sound (m n : ℕ) (h : chk m n = true) : Rep m n := by
  simp only [chk, List.any_eq_true, List.mem_range, decide_eq_true_eq] at h
  obtain ⟨x, -, y, -, z, -, h⟩ := h
  exact ⟨x, y, z, h⟩

def moduli : List ℕ := [1, 2, 3, 5, 7, 13, 15, 21, 9, 18, 27, 45, 63, 25]

/-- Computation (uses `native_decide`). -/
theorem allchk : moduli.all (fun m => (List.range 1001).all (fun n => chk m n)) = true := by
  native_decide

/-- **Partial result**: for the listed moduli, every `n ≤ 1000` is representable. -/
theorem rep_le_1000 (m : ℕ) (hm : m ∈ moduli) (n : ℕ) (hn : n ≤ 1000) : Rep m n := by
  have h1 := List.all_eq_true.mp allchk m hm
  have h2 := List.all_eq_true.mp h1 n (List.mem_range.mpr (by omega))
  exact chk_sound m n h2

end FactoryVerify.A256544

#print axioms FactoryVerify.A256544.rep_le_1000
