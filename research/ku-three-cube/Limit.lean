import Growth
import Mathlib.Topology.MetricSpace.Pseudo.Defs
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Order.Filter.AtTopBot.Archimedean

namespace KuCube
noncomputable def maximum (d : Nat) : Nat := by
  classical
  exact (Finset.univ : Finset (Finset (Word d))).sup (fun S => if admissible S then S.card else 0)

theorem maximumBounds (d : Nat) : maximum d ≤ 2^d ∧ d*(2^d-maximum d) ≤ 9*2^d := by
  classical
  constructor
  · unfold maximum
    apply Finset.sup_le
    intro S _
    split
    · exact upper _ ‹_›
    · exact Nat.zero_le _
  · obtain ⟨S,ok,h⟩ := concentration d
    have b : S.card ≤ maximum d := by
      unfold maximum
      have q := Finset.le_sup (f:=fun T : Finset (Word d) => if admissible T then T.card else 0)
        (Finset.mem_univ S)
      simpa [ok] using q
    exact (Nat.mul_le_mul_left _ (Nat.sub_le_sub_left b _)).trans h

/-- The optimal occupied count on [3]^d is asymptotic to 2^d. -/
theorem normalizedLimit : Filter.Tendsto (fun d : Nat => (maximum d : ℝ)/(2:ℝ)^d)
    Filter.atTop (nhds 1) := by
  apply Metric.tendsto_atTop.mpr
  intro ε pos
  obtain ⟨N,hN⟩ := exists_nat_gt (9/ε)
  refine ⟨N,fun d hd => ?_⟩
  have den : (0:ℝ)<2^d := by positivity
  have sizes := maximumBounds d
  have upperR : (maximum d:ℝ) ≤ (2:ℝ)^d := by exact_mod_cast sizes.1
  have err : (d:ℝ)*((2:ℝ)^d-maximum d) ≤ 9*(2:ℝ)^d := by
    exact_mod_cast (show (d:Int)*((2:Int)^d-maximum d) ≤ 9*(2:Int)^d by
      have z : ((d*(2^d-maximum d):Nat):Int) ≤ ((9*2^d:Nat):Int) := by exact_mod_cast sizes.2
      simpa [Nat.cast_sub sizes.1] using z)
  have gt : 9/ε < (d:ℝ) := hN.trans_le (by exact_mod_cast hd)
  have eps := (div_lt_iff₀ pos).mp gt
  have hpos : (0:ℝ)<d := (div_pos (by norm_num) pos).trans gt
  rw [Real.dist_eq,abs_of_nonpos (sub_nonpos.mpr ((div_le_one den).mpr upperR))]
  have z := mul_lt_mul_of_pos_right eps den
  have goal : (2:ℝ)^d-maximum d < ε*2^d := by
    apply lt_of_mul_lt_mul_left (a:= (d:ℝ)) _ (le_of_lt hpos)
    nlinarith only [err,z]
  have rat : (2:ℝ)^d*(1-ε) < maximum d := by linarith [goal]
  have q := (lt_div_iff₀ den).mpr (by nlinarith [rat] : (1-ε)*2^d < (maximum d:ℝ))
  linarith
end KuCube
