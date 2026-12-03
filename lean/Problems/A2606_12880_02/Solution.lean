import Problems.A2606_12880_02.GeneralComparison
import Problems.A2606_12880_02.DefectSquare
import Problems.A2606_12880_02.StripCases
import Problems.A2606_12880_02.StripBound
import Problems.A2606_12880_02.Statement
import Problems.A2606_12880_02.PlaneCases
import Problems.A2606_12880_02.PlaneLines
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.FinCases
import Mathlib.Algebra.Order.BigOperators.Group.Finset

namespace Problems.A2606_12880_02

/-- Rows of a 9-column, 18-row period cell. Bit zero denotes column zero. -/
def hole (x y : ℕ) : Bool :=
  (([73,83,146,166,292,332,73,153,146,306,292,101,73,202,146,404,292,297] :
    List ℕ).getD (y % 18) 0).testBit (x % 9)

def segmentCount (x y dx dy : ℕ) : ℕ :=
  ∑ i : Fin 6, (hole (x+i.val*dx) (y+i.val*dy)).toNat

theorem periodCell :
    (∑ y : Fin 18, ∑ x : Fin 9, (hole x y).toNat) = 63 ∧
    ∀ (x : Fin 9) (y : Fin 18),
      2 ≤ segmentCount x y 1 0 ∧ 2 ≤ segmentCount x y 0 1 ∧
      2 ≤ segmentCount x y 1 1 ∧ 2 ≤ segmentCount x y 8 1 := by
  set_option maxRecDepth 10000 in decide


end Problems.A2606_12880_02

namespace Problems.A2606_12880_02

abbrev Row := Fin 512
def bit (a : Row) (x : ℕ) : ℕ := (a.val.testBit (x % 9)).toNat
def weight (a : Row) : ℕ := ∑ x : Fin 9, bit a x
def horizontal (a : Row) : Prop := ∀ x : Fin 9, 2 ≤ ∑ i : Fin 6, bit a (x+i.val)
instance (a : Row) : Decidable (horizontal a) := by unfold horizontal; infer_instance

/-- Three holes force the row to be a single residue class modulo three. -/
private lemma rowMin : ∀ a : Row, horizontal a → 3 ≤ weight a ∧
    (weight a = 3 → ∃ r : Fin 3, ∀ x : Fin 9, x.val % 3 ≠ r.val → bit a x = 0) := by
  set_option maxRecDepth 10000 in decide

def bandCount (rows : Fin 6 → Row) (x d : ℕ) : ℕ :=
  ∑ y : Fin 6, bit (rows y) (x+d*y.val)

private def start (r p z d : ℕ) := (r+9-(d*p)%9+3*z)%9
private def pencil (a : Row) (r p y : ℕ) :=
  ∑ d : Fin 3, ∑ z : Fin 3, bit a (start r p z (![0,1,8] d) + (![0,1,8] d)*y)

-- Counting the nine lines with slope 0, 1 or -1 through one residue class
-- at row p. They partition each row outside the pair p,p+3.
private lemma pencilPerm : ∀ (r p : Fin 3) (y : Fin 6),
    y.val % 3 ≠ p.val → ∀ a : Row, pencil a r p y = weight a := by
  intro r p y h a
  fin_cases r <;> fin_cases p <;> fin_cases y <;> first
    | exact False.elim (h (by decide))
    | simp [pencil,start,weight,bit,Fin.sum_univ_succ]; omega

private lemma pencilZero (a : Row) (r p : Fin 3) (y : Fin 6) (hy : y.val % 3 = p.val)
    (hz : ∀ x : Fin 9, x.val % 3 = r.val → bit a x = 0) : pencil a r p y = 0 := by
  have indices : ∀ (r p : Fin 3) (y : Fin 6) (d z : Fin 3), y.val % 3 = p.val →
      (start r p z (![0,1,8] d) + (![0,1,8] d)*y.val)%9%3 = r.val := by decide
  apply Finset.sum_eq_zero
  intro d _
  apply Finset.sum_eq_zero
  intro z _
  let v := start r p z (![0,1,8] d) + (![0,1,8] d)*y.val
  have h := hz ⟨v%9, Nat.mod_lt _ (by decide)⟩ (indices r p y d z hy)
  simpa only [bit, Nat.mod_mod] using h

theorem bandLower (rows : Fin 6 → Row) (hh : ∀ y, horizontal (rows y))
    (hv : ∀ (x : Fin 9) (d : Fin 3), 2 ≤ bandCount rows x (![0,1,8] d)) :
    21 ≤ ∑ y, weight (rows y) := by
  by_contra low
  have mins := fun y => (rowMin (rows y) (hh y)).1
  have pair : ∃ p : Fin 3, weight (rows ⟨p.val,by omega⟩) = 3 ∧
      weight (rows ⟨p.val+3,by omega⟩) = 3 := by
    by_contra hn
    push Not at hn
    simp [Fin.sum_univ_succ] at low
    have h0 := hn 0
    have h1 := hn 1
    have h2 := hn 2
    have m0 := mins 0; have m1 := mins 1; have m2 := mins 2
    have m3 := mins 3; have m4 := mins 4; have m5 := mins 5
    change (weight (rows 0) = 3 → weight (rows 3) ≠ 3) at h0
    change (weight (rows 1) = 3 → weight (rows 4) ≠ 3) at h1
    change (weight (rows 2) = 3 → weight (rows 5) ≠ 3) at h2
    omega
  obtain ⟨p,hu,hw⟩ := pair
  obtain ⟨u,hu'⟩ := (rowMin _ (hh _) ).2 hu
  obtain ⟨w,hw'⟩ := (rowMin _ (hh _) ).2 hw
  have miss : ∀ u w : Fin 3, ∃ r : Fin 3, r ≠ u ∧ r ≠ w := by decide
  obtain ⟨r,ru,rw'⟩ := miss u w
  have key (y : Fin 6) : pencil (rows y) r p y =
      (if y.val % 3 = p.val then 0 else weight (rows y)) := by
    split_ifs with h
    · apply pencilZero _ _ _ _ h
      intro x hx
      rcases (show y = ⟨p.val,by omega⟩ ∨ y = ⟨p.val+3,by omega⟩ by
        by_cases e : y.val = p.val
        · left; exact Fin.ext e
        · right; apply Fin.ext; dsimp; omega) with e | e
      · rw [e]; apply hu'; exact fun eq => ru (Fin.ext (hx.symm.trans eq))
      · rw [e]; apply hw'; exact fun eq => rw' (Fin.ext (hx.symm.trans eq))
    · exact pencilPerm _ _ _ h _
  have lower : 18 ≤ ∑ y, pencil (rows y) r p y := by
    unfold pencil
    rw [Finset.sum_comm]
    simp_rw [show ∀ d : Fin 3,
      (∑ y : Fin 6, ∑ z : Fin 3, bit (rows y) (start r p z (![0,1,8] d) + (![0,1,8] d)*y.val)) =
      ∑ z : Fin 3, bandCount rows (start r p z (![0,1,8] d)) (![0,1,8] d) from
      fun _ => Finset.sum_comm]
    calc 18 = ∑ _d : Fin 3, ∑ _z : Fin 3, (2:ℕ) := by decide
         _ ≤ _ := Finset.sum_le_sum fun d _ => Finset.sum_le_sum fun z _ =>
          hv ⟨_, Nat.mod_lt _ (by decide)⟩ d
  simp_rw [key] at lower
  fin_cases p <;> simp [Fin.sum_univ_succ] at lower hu hw low <;> omega

/-- The sharp six-row band bound and a periodic packing attaining it. -/
theorem widthNine :
    (∀ rows : Fin 6 → Row, (∀ y, horizontal (rows y)) →
      (∀ (x : Fin 9) (d : Fin 3), 2 ≤ bandCount rows x (![0,1,8] d)) →
      21 ≤ ∑ y, weight (rows y)) ∧
    (∑ y : Fin 18, ∑ x : Fin 9, (hole x y).toNat) = 63 ∧
    ∀ (x : Fin 9) (y : Fin 18),
      2 ≤ segmentCount x y 1 0 ∧ 2 ≤ segmentCount x y 0 1 ∧
      2 ≤ segmentCount x y 1 1 ∧ 2 ≤ segmentCount x y 8 1 :=
  ⟨bandLower, periodCell⟩

/-- Every open 6 by 15 rectangle contains at least 32 holes. Hence tiling
arbitrarily large boards in such rectangles gives occupied density at most
58/90 = 29/45 in the plane. The explicit rectangle attains the finite bound. -/
theorem ordinaryBand (R : Fin 15 → Fin 64) (ok : Plane.openRectangle R) :
    32 ≤ ∑ i, Plane.weight (R i) :=
  Plane.planeBound_of_search Plane.closed R (Plane.directAdmissible R ok)

theorem tiledBound {T : Type} [Fintype T] (R : T → Fin 15 → Fin 64)
    (h : ∀ t, Plane.openRectangle (R t)) :
    32 * Fintype.card T ≤ ∑ t, ∑ i, Plane.weight (R t i) := by
  simpa [Nat.mul_comm] using Finset.sum_le_sum
    (s := Finset.univ) (f := fun _ : T => 32) (fun t _ => ordinaryBand _ (h t))

theorem solution :
    (∀ rows : Fin 6 → Row, (∀ y, horizontal (rows y)) →
      (∀ (x : Fin 9) (d : Fin 3), 2 ≤ bandCount rows x (![0,1,8] d)) →
      21 ≤ ∑ y, weight (rows y)) ∧
    ((∑ y : Fin 18, ∑ x : Fin 9, (hole x y).toNat) = 63 ∧
      ∀ (x : Fin 9) (y : Fin 18),
        2 ≤ segmentCount x y 1 0 ∧ 2 ≤ segmentCount x y 0 1 ∧
        2 ≤ segmentCount x y 1 1 ∧ 2 ≤ segmentCount x y 8 1) ∧
    (∀ R, Plane.openRectangle R → 32 ≤ ∑ i, Plane.weight (R i)) ∧
    (Plane.openRectangle Plane.bandWitness ∧ (∑ i, Plane.weight (Plane.bandWitness i)) = 32) ∧
    (∀ n r, Plane.Strip r n → 15*n ≤ 7*(∑ i ∈ Finset.range n, Plane.weight (r i)) + 10) ∧
    Plane.exactStripPeriod ∧
    (∀ (G : Type) [AddCommGroup G] [Fintype G] (h : G → Nat) (a b : G),
      Defect.fourDirections h a b →
      14 * Fintype.card G ≤ 36 * (∑ g, h g) +
        9 * min (Defect.mismatch h (6 • a)) (Defect.mismatch h (6 • b))) ∧
    (∀ n, 11 ≤ n → ∀ S, configuration false n 6 S →
      14*((n-5)*(n-11)) ≤ 36*Defect.rectangleSum n n (Defect.holes S) +
        9*min (Defect.squareMismatch n (Defect.holes S))
          (Defect.squareMismatch n (fun y x => Defect.holes S x y))) ∧
    (∀ (k : Nat) [NeZero k], 2 ≤ k → Stability.comparison k) ∧ Stability.sharpExample :=
  ⟨widthNine.1,widthNine.2,ordinaryBand,Plane.bandAttained,
    Plane.holeBound Plane.excursionClosed,Plane.stripAttained,
    fun _ _ _ => Defect.twoDirectionBound,Defect.ordinarySquare,
    fun _ _ => Stability.planeTorus, Stability.sharpAtThree⟩

end Problems.A2606_12880_02
