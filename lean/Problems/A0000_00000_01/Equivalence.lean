import Problems.A0000_00000_01.Statement
import Problems.A0000_00000_01.StatementB

namespace Problems.A0000_00000_01

private theorem sum_a (n : ℕ) : ∑ i ∈ Finset.range n, (2 * i + 1) = n ^ 2 := by
  induction n with
  | zero => simp
  | succ n ih => rw [Finset.sum_range_succ, ih]; ring

private theorem sum_b (n : ℕ) : ∑ k ∈ Finset.Icc 1 n, (2 * (k : ℤ) - 1) = (n : ℤ) ^ 2 := by
  induction n with
  | zero => simp
  | succ n ih => rw [Finset.sum_Icc_succ_top (by omega), ih]; push_cast; ring

/-- The two formalizations say the same thing. (Here both happen to be true, so each side is
proved outright; for an open problem the proof has to relate the two statements.) -/
theorem equivalence : statement ↔ B.statement :=
  ⟨fun _ => sum_b, fun _ => sum_a⟩

end Problems.A0000_00000_01
