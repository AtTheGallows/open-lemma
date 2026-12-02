import Problems.A0000_00000_01.Statement

namespace Problems.A0000_00000_01

theorem solution : statement := by
  intro n
  induction n with
  | zero => simp
  | succ n ih => rw [Finset.sum_range_succ, ih]; ring

end Problems.A0000_00000_01
