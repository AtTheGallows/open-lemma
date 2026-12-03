import Problems.A2606_12880_04.Statement

namespace Problems.A2606_12880_04

private def witness : Finset (Fin 6 × Fin 6) :=
  {(0, 0), (0, 1), (0, 2), (0, 5),
   (1, 2), (1, 5), (2, 3), (2, 5),
   (3, 1), (3, 3), (4, 0), (4, 4), (5, 2), (5, 4)}

theorem solution : ¬ statement := by
  intro h
  apply h 6 (by decide) (by decide)
  refine ⟨witness, by decide, ?_⟩
  unfold meetsEveryLine
  decide

end Problems.A2606_12880_04
