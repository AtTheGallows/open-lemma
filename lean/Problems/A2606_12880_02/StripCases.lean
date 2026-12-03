import Problems.A2606_12880_02.StripSearch
import Mathlib.Tactic.FinCases
import Mathlib.Data.Fintype.Vector

namespace Problems.A2606_12880_02.Plane

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem seedPairs (i j : Fin 15) :
    seedSafe (pairMask i ||| pairMask j) (pairMask i &&& pairMask j)
      [pairMask j,pairMask i] 4 = true := by
  fin_cases i <;> fin_cases j <;> decide +kernel


private theorem maskIndex : ∀ m ∈ light, ∃ i, pairMask i = m := by
  simp only [light,List.mem_cons,List.not_mem_nil,or_false]
  intro m h
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide

theorem excursionClosed : seedSafe 0 0 [] 6 = true := by
  rw [seedSafe]
  apply List.all_eq_true.mpr
  intro m hm
  obtain ⟨i,rfl⟩ := maskIndex m hm
  simp only [need,Nat.and_zero,Nat.zero_or,Nat.zero_and,bne_self_eq_false,
    Bool.false_or]
  rw [seedSafe]
  apply List.all_eq_true.mpr
  intro n hn
  obtain ⟨j,rfl⟩ := maskIndex n hn
  simpa [need] using seedPairs i j

end Problems.A2606_12880_02.Plane
