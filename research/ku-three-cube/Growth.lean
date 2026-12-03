import Layers
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.Group.Finset.Powerset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

namespace KuCube

/-- The unnormalised second centred moment of twice the cardinality of a subset. -/
private theorem secondMoment {α : Type*} [DecidableEq α] (s : Finset α) :
    (∑ A ∈ s.powerset, (2*(A.card:Int)-s.card)^2) = (s.card:Int)*2^s.card := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.sum_powerset_insert ha, ← Finset.sum_add_distrib, Finset.card_insert_of_notMem ha]
    calc
      _ = ∑ A ∈ s.powerset, (2*(2*(A.card:Int)-s.card)^2+2) := by
        apply Finset.sum_congr rfl; intro A hA
        have notA : a ∉ A := fun h => ha (Finset.mem_powerset.mp hA h)
        rw [Finset.card_insert_of_notMem notA]
        push_cast
        ring
      _ = _ := by
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, ih]
        simp only [Finset.sum_const,
          Finset.card_powerset, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_add,
          Nat.cast_one, pow_succ]
        ring

private theorem outside (d r : Nat) (h : ¬((d+1)/3 ≤ r ∧ r ≤ 2*((d+1)/3))) :
    (d:Int)^2 ≤ 9*(2*(r:Int)-d)^2 := by
  rcases le_total (2*(r:Int)) d with e|e
  · have a : (d:Int) ≤ 3*((d:Int)-2*r) := by omega
    have q := mul_self_le_mul_self (by omega : (0:Int) ≤ d) a
    nlinarith
  · have a : (d:Int) ≤ 3*(2*(r:Int)-d) := by omega
    have q := mul_self_le_mul_self (by omega : (0:Int) ≤ d) a
    nlinarith

/-- An admissible family misses at most a fraction 9/d of all possible supports. -/
theorem concentration (d : Nat) : ∃ S : Finset (Word d), admissible S ∧
    d*(2^d-S.card) ≤ 9*2^d := by
  obtain ⟨S,ok,eq⟩ := layerConstruction d ((d+1)/3)
  refine ⟨S,ok,?_⟩
  rw [eq]
  let good := layers d ((d+1)/3)
  let bad := (Finset.univ : Finset (Finset (Fin d))) \ good
  have num : bad.card + good.card = 2^d := by
    rw [show bad.card = _ from Finset.card_sdiff_of_subset (Finset.subset_univ good)]
    have b := Finset.card_le_card (Finset.subset_univ good)
    have total : (Finset.univ : Finset (Finset (Fin d))).card = 2^d := by simp
    omega
  have localBound (A) (hA : A ∈ bad) : (d:Int)^2 ≤ 9*(2*(A.card:Int)-d)^2 := by
    apply outside
    have h := (Finset.mem_sdiff.mp hA).2
    simpa [good,layers] using h
  have z := Finset.sum_le_sum localBound
  have incl : bad ⊆ (Finset.univ : Finset (Finset (Fin d))) := Finset.subset_univ _
  have w := Finset.sum_le_sum_of_subset_of_nonneg (f:=fun A : Finset (Fin d) => 9*(2*(A.card:Int)-d)^2)
    incl (fun _ _ _ => by positivity)
  have full := secondMoment (Finset.univ : Finset (Fin d))
  simp only [Finset.card_univ, Fintype.card_fin, Finset.powerset_univ] at full
  have total := z.trans w
  rw [← Finset.mul_sum,full] at total
  simp only [Finset.sum_const,nsmul_eq_mul] at total
  by_cases hz : d=0
  · simp [hz]
  have dh : (0:Int)<d := by omega
  have res : (d:Int)*bad.card ≤ 9*2^d := by
    apply (le_of_mul_le_mul_left _ dh)
    nlinarith only [total]
  have eq' : 2^d-(layers d ((d+1)/3)).card = bad.card := by change 2^d-good.card=_; omega
  rw [eq']
  exact_mod_cast res
end KuCube
