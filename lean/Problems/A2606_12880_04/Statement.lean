import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Fin

namespace Problems.A2606_12880_04

/-- A subset of the square torus meets each row, column, diagonal and
antidiagonal in at least two distinct points. Coordinates in `Fin k`
represent residues modulo `k`. A difference line is written as
`x = y + t (mod k)` to avoid truncated natural subtraction. -/
def meetsEveryLine {k : ℕ} (A : Finset (Fin k × Fin k)) : Prop :=
  ∀ t : Fin k,
    2 ≤ (A.filter fun p => p.1 = t).card ∧
    2 ≤ (A.filter fun p => p.2 = t).card ∧
    2 ≤ (A.filter fun p => (p.1.val + p.2.val) % k = t.val).card ∧
    2 ≤ (A.filter fun p => p.1.val = (p.2.val + t.val) % k).card

/-- Ku, “Monochromatic k in a row”, arXiv:2606.12880, Conjecture 5.4.
“For every k ∈ 3ℕ, there is no subset A ⊆ (ℤ/kℤ)² with |A| ≤ 2k + 2
satisfying |L ∩ A| ≥ 2 for every axis-parallel or diagonal line L.”
The board size is a positive multiple of three. Finite sets represent
its subsets, and the four directions are those in the paper. -/
def statement : Prop :=
  ∀ k : ℕ, 0 < k → 3 ∣ k →
    ¬ ∃ A : Finset (Fin k × Fin k), A.card ≤ 2 * k + 2 ∧ meetsEveryLine A

end Problems.A2606_12880_04
