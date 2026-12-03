import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.Vector
import Mathlib.Tactic.FinCases
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Tactic.Ring

namespace Problems.A2606_12880_02.Stability

section
variable {k : Nat} [NeZero k]

def wrap (k : Nat) [NeZero k] (z : Int) : Fin k :=
  ⟨(z % (k:Int)).toNat, by
    have pos : 0 < (k:Int) := by have := NeZero.pos k; omega
    have := Int.emod_nonneg z (by omega : (k:Int)≠0)
    have := Int.emod_lt_of_pos z pos
    omega⟩

private theorem wrapVal (z : Int) : ((wrap k z).val:Int) = z % (k:Int) := by
  apply Int.toNat_of_nonneg
  exact Int.emod_nonneg _ (by have := NeZero.pos k; omega)

def offset (y : Fin k) : Int := (y.val:Int) - (k/2:Nat)
def radius (y : Fin k) : Nat := (offset y).natAbs

private theorem radius_bound (y : Fin k) : radius y < k := by
  unfold radius offset
  have := y.isLt
  have := NeZero.pos k
  omega

/-- Coordinates on torus diagonals are indexed by the column at the central row.
This gives exactly one representative of each diagonal in each direction. -/
def torus (T : Fin k → Fin k → Bool) : Prop :=
  (∀ y, 2 ≤ ∑ x, (T y x).toNat) ∧ (∀ x, 2 ≤ ∑ y, (T y x).toNat) ∧
  (∀ a : Fin k, 2 ≤ ∑ y, (T y (wrap k ((a.val:Int)+offset y))).toNat) ∧
  (∀ a : Fin k, 2 ≤ ∑ y, (T y (wrap k ((a.val:Int)-offset y))).toNat)

/-- H uses integer column coordinates and ordinary, unwrapped length-k lines. -/
def patchOK (H : Fin k → Int → Bool) : Prop :=
  (∀ y, 2 ≤ ∑ x : Fin k, (H y x.val).toNat) ∧ (∀ x : Fin k, 2 ≤ ∑ y, (H y x.val).toNat) ∧
  (∀ a : Fin k, 2 ≤ ∑ y, (H y ((a.val:Int)+offset y)).toNat) ∧
  (∀ a : Fin k, 2 ≤ ∑ y, (H y ((a.val:Int)-offset y)).toNat)

def leftEdge (y x : Fin k) : Bool := decide (x.val < radius y)
def rightEdge (y x : Fin k) : Bool := decide (k ≤ x.val+radius y)

def repair (H : Fin k → Int → Bool) (y x : Fin k) : Bool :=
  H y x.val || (leftEdge y x && H y ((x.val:Int)+k)) ||
    (rightEdge y x && H y ((x.val:Int)-k))

omit [NeZero k] in
private theorem base_le (H : Fin k → Int → Bool) (y x : Fin k) :
    (H y x.val).toNat ≤ (repair H y x).toNat := by
  unfold repair
  cases H y x.val <;> simp

private theorem lift_le (H : Fin k → Int → Bool) (y a : Fin k) (v : Int)
    (range : -(radius y:Int) ≤ v ∧ v ≤ (radius y:Int)) :
    (H y ((a.val:Int)+v)).toNat ≤ (repair H y (wrap k ((a.val:Int)+v))).toNat := by
  let z := (a.val:Int)+v
  let x := wrap k z
  change (H y z).toNat ≤ (repair H y x).toNat
  have wx : (x.val:Int) = z % (k:Int) := wrapVal z
  have hb := radius_bound y
  have ha := a.isLt
  by_cases neg : z < 0
  · have ez : z + k = (x.val:Int) := by
      have s : (z+(k:Int)) % (k:Int) = z % (k:Int) := by simp
      rw [Int.emod_eq_of_lt (by dsimp [z] at *; omega) (by omega)] at s
      omega
    have ed : rightEdge y x = true := by
      simp only [rightEdge, decide_eq_true_eq]; dsimp [z] at ez; omega
    have q : (x.val:Int)-k = z := by omega
    simp only [repair, ed, Bool.true_and, q]
    cases H y z <;> simp
  · by_cases hi : (k:Int) ≤ z
    · have ez : z - k = (x.val:Int) := by
        have s : (z-(k:Int)) % (k:Int) = z % (k:Int) := by simp
        rw [Int.emod_eq_of_lt (by omega) (by dsimp [z] at *; omega)] at s
        omega
      have ed : leftEdge y x = true := by
        simp only [leftEdge, decide_eq_true_eq]; dsimp [z] at ez; omega
      have q : (x.val:Int)+k = z := by omega
      simp only [repair, ed, Bool.true_and, q]
      cases H y z <;> simp
    · rw [Int.emod_eq_of_lt (by omega) (by omega)] at wx
      simpa only [wx] using base_le H y x

theorem repairValid (H : Fin k → Int → Bool) (ok : patchOK H) : torus (repair H) := by
  refine ⟨fun y => (ok.1 y).trans (Finset.sum_le_sum fun x _ => base_le H y x),
    fun x => (ok.2.1 x).trans (Finset.sum_le_sum fun y _ => base_le H y x), ?_, ?_⟩
  · intro a; apply (ok.2.2.1 a).trans
    apply Finset.sum_le_sum; intro y _
    exact lift_le H y a (offset y) (by unfold radius; omega)
  · intro a; apply (ok.2.2.2 a).trans
    apply Finset.sum_le_sum; intro y _
    simpa only [sub_eq_add_neg] using lift_le H y a (-(offset y)) (by unfold radius; omega)

private theorem costBits : ∀ b p m l r : Bool,
    (b || (l && p) || (r && m)).toNat ≤
      b.toNat + l.toNat * (p.toNat-b.toNat) + r.toNat * (m.toNat-b.toNat) := by decide

omit [NeZero k] in
theorem repairCost (H : Fin k → Int → Bool) (y x : Fin k) :
    (repair H y x).toNat ≤ (H y x.val).toNat +
      (leftEdge y x).toNat * ((H y ((x.val:Int)+k)).toNat-(H y x.val).toNat) +
      (rightEdge y x).toNat * ((H y ((x.val:Int)-k)).toNat-(H y x.val).toNat) :=
  costBits _ _ _ _ _
end

section
private def radialSum (k : Nat) : Nat :=
  ∑ i ∈ Finset.range k, ((i:Int) - (k/2:Nat)).natAbs

private theorem radialStep (k : Nat) : radialSum (k+2) = radialSum k + k+1 := by
  unfold radialSum
  rw [Finset.sum_range_succ, Finset.sum_range_succ']
  have shift (i : Nat) :
      (((i+1:Nat):Int)-((k+2)/2:Nat)).natAbs = ((i:Int)-(k/2:Nat)).natAbs := by
    congr 1; omega
  simp_rw [shift]
  omega

private theorem radialParity (q : Nat) :
    radialSum (2*q) = q*q ∧ radialSum (2*q+1) = q*(q+1) := by
  induction q with
  | zero => decide
  | succ q ih =>
    constructor
    · rw [show 2*(q+1)=2*q+2 by omega, radialStep, ih.1]
      ring
    · rw [show 2*(q+1)+1=(2*q+1)+2 by omega, radialStep, ih.2]
      ring

private theorem radialClosed (k : Nat) : radialSum k = k^2/4 := by
  let q := k/2
  rcases (show k=2*q ∨ k=2*q+1 by dsimp [q]; omega) with e | e
  · rw [e, (radialParity q).1, show (2*q)^2 = 4*(q*q) by ring]
    omega
  · rw [e, (radialParity q).2, show (2*q+1)^2 = 4*(q*(q+1))+1 by ring]
    omega

private theorem leftCount {k : Nat} [NeZero k] (y : Fin k) :
    (∑ x : Fin k, (leftEdge y x).toNat) = radius y := by
  have hr : radius y < k := by
    unfold radius offset
    have := y.isLt
    omega
  let r : Fin k := ⟨radius y,hr⟩
  have e : Finset.univ.filter (fun x : Fin k => x.val < radius y) = Finset.Iio r := by
    ext x; simp [r, Fin.lt_def]
  have bit (x : Fin k) : (leftEdge y x).toNat = if x.val < radius y then 1 else 0 := by
    unfold leftEdge
    by_cases h : x.val < radius y <;> simp [h]
  simp only [bit, Finset.sum_boole, e, Fin.card_Iio]
  rfl

private theorem rightCount {k : Nat} [NeZero k] (y : Fin k) :
    (∑ x : Fin k, (rightEdge y x).toNat) = radius y := by
  rw [← leftCount y, ← Equiv.sum_comp (Fin.revPerm (n:=k)) (fun x : Fin k => (leftEdge y x).toNat)]
  apply Finset.sum_congr rfl
  intro x _
  have iff : k ≤ x.val+radius y ↔ ((Fin.revPerm (n:=k)) x).val < radius y := by
    change _ ↔ k-(x.val+1) < radius y
    omega
  simp only [rightEdge, leftEdge, iff]

theorem edgeCounts (k : Nat) [NeZero k] :
    (∑ y : Fin k, ∑ x : Fin k, (leftEdge y x).toNat) = k^2/4 ∧
    (∑ y : Fin k, ∑ x : Fin k, (rightEdge y x).toNat) = k^2/4 := by
  have s : (∑ y : Fin k, radius y) = radialSum k :=
    Fin.sum_univ_eq_sum_range (fun i : Nat => ((i:Int)-(k/2:Nat)).natAbs) k
  simp only [leftCount, rightCount, s, radialClosed, and_self]
end

end Problems.A2606_12880_02.Stability
