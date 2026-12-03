import Problems.A2606_12880_02.PlaneSearch
import Mathlib.Tactic.FinCases
import Mathlib.Data.Fintype.Vector

namespace Problems.A2606_12880_02.Plane

private def pairRow (i : Fin 15) : ℕ := ([3,5,6,9,10,12,17,18,20,24,33,34,36,40,48] : List ℕ).getD i.val 0

private theorem indexRow : ∀ m ∈ light, ∃ i, pairRow i = m := by
  simp only [light,List.mem_cons,List.not_mem_nil,or_false]
  intro m h
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem twoRows (i j : Fin 15) :
    walk (pairRow i ||| pairRow j) (pairRow i &&& pairRow j)
      [pairRow j,pairRow i] true 13 = false := by
  fin_cases i <;> fin_cases j <;> decide +kernel

theorem closed : walk 0 0 [] true 15 = false := by
  have simplifyHead (m : ℕ) (hm : m ∈ light) : walk m 0 [m] true 14 = false := by
    obtain ⟨i,rfl⟩ := indexRow m hm
    rw [walk]
    simp only [need]
    change ((light.any fun n => (n &&& 0 == 0 && (false || n &&& 0 == 0)) &&
      walk (pairRow i ||| n) (0 ||| (pairRow i &&& n)) [n,pairRow i] true 13) || false) = false
    simp only [Nat.and_zero,Nat.zero_or,beq_self_eq_true,Bool.or_true,Bool.true_and,Bool.or_false]
    apply List.any_eq_false.mpr
    intro n hn
    obtain ⟨j,rfl⟩ := indexRow n hn
    simp [twoRows i j]
  rw [walk]
  change ((light.any fun m => (m &&& 0 == 0 && (false || m &&& 0 == 0)) &&
    walk (0 ||| m) (0 ||| (0 &&& m)) [m] true 14) || false) = false
  simpa [Nat.and_zero,Nat.zero_or,Nat.zero_and] using
    (List.any_eq_false.mpr (fun m hm => by simp [simplifyHead m hm]) :
      (light.any fun m => walk m 0 [m] true 14) = false)

end Problems.A2606_12880_02.Plane
