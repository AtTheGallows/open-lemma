import Problems.A2606_12880_02.DefectTorus
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Group.Action.End
import Mathlib.Algebra.BigOperators.Ring.Finset

namespace Problems.A2606_12880_02.Defect

/-- Coordinates are (row, column). Only ordinary length-six segments occur. -/
def admissiblePatch (H : Nat → Nat → Nat) : Prop :=
  (∀ x : Fin 6, 2 ≤ ∑ y : Fin 6, H y (3+x.val)) ∧
  (∀ y : Fin 6, 2 ≤ ∑ x : Fin 6, H y (3+x.val)) ∧
  (∀ s : Fin 7, 2 ≤ ∑ y : Fin 6, H y (s.val+y.val)) ∧
  (∀ s : Fin 7, 2 ≤ ∑ y : Fin 6, H y (s.val+(5-y.val)))

/-- Every diagonal may be lifted so that no torus cell has two external donors. -/
def donor (y x : Fin 6) : Nat :=
  ![![9, 10, 5, 6, 1, 2], ![9, 4, 5, 6, 7, 2], ![3, 4, 5, 6, 7, 8], ![9, 4, 5, 6, 7, 2], ![9, 10, 5, 6, 1, 2], ![9, 10, 11, 0, 1, 2]] y x

private def plusStart : Fin 6 → Fin 7 := ![3, 4, 5, 6, 1, 2]
private def minusStart : Fin 6 → Fin 7 := ![4, 5, 0, 1, 2, 3]

private theorem lifts :
    (∀ a y : Fin 6, (plusStart a).val+y.val = 3+(a+y).val ∨
      (plusStart a).val+y.val = donor y (a+y)) ∧
    (∀ a y : Fin 6, (minusStart a).val+(5-y.val) = 3+(a-y).val ∨
      (minusStart a).val+(5-y.val) = donor y (a-y)) := by decide

/-- The eighteen external cells lie exactly six columns from their base cells. -/
theorem donor_geometry :
    (∀ y x, donor y x = 3+x.val ∨ donor y x = (3+x.val)+6 ∨
       donor y x+6 = 3+x.val) ∧
    (∑ y : Fin 6, ∑ x : Fin 6, (decide (donor y x ≠ 3+x.val)).toNat) = 18 := by
  decide

/-- The central six-by-six tile pays once for each external excess. -/
theorem foldBound (H : Nat → Nat → Nat) (ok : admissiblePatch H) :
    14 ≤ (∑ y : Fin 6, ∑ x : Fin 6, H y (3+x.val)) +
         ∑ y : Fin 6, ∑ x : Fin 6, (H y (donor y x) - H y (3+x.val)) := by
  let T (y x : Fin 6) := max (H y (3+x.val)) (H y (donor y x))
  have center (x y : Fin 6) : H y (3+x.val) ≤ T y x := le_max_left _ _
  have lift (y x : Fin 6) (s : Nat) (h : s = 3+x.val ∨ s = donor y x) : H y s ≤ T y x := by
    rcases h with h | h
    · rw [h]; exact le_max_left _ _
    · rw [h]; exact le_max_right _ _
  have bound := torusMin T
    (fun x => (ok.1 x).trans (Finset.sum_le_sum fun y _ => center x y))
    (fun y => (ok.2.1 y).trans (Finset.sum_le_sum fun x _ => center x y))
    (fun a => (ok.2.2.2 (minusStart a)).trans (Finset.sum_le_sum fun y _ =>
      lift y (a-y) _ (lifts.2 a y)))
    (fun a => (ok.2.2.1 (plusStart a)).trans (Finset.sum_le_sum fun y _ =>
      lift y (a+y) _ (lifts.1 a y)))
  have split (y x : Fin 6) : T y x = H y (3+x.val) + (H y (donor y x) - H y (3+x.val)) := by
    dsimp [T]; omega
  simpa only [split, Finset.sum_add_distrib] using bound

variable {G : Type*} [AddCommGroup G] [Fintype G]

private theorem translate (f : G → Nat) (d : G) :
    (∑ g, f (g+d)) = ∑ g, f g :=
  Equiv.sum_comp (Equiv.addRight d) f

/-- One unit per unequal pair when h is the indicator of the holes. -/
def mismatch (h : G → Nat) (s : G) : Nat :=
  ∑ g, ((h (g+s)-h g) + (h g-h (g+s)))

private def up (h : G → Nat) (s : G) := ∑ g, (h (g+s)-h g)

private theorem balanced (h : G → Nat) (s : G) :
    (∑ g, (h g-h (g+s))) = up h s := by
  have eq (g : G) : h g + (h (g+s)-h g) = h (g+s) + (h g-h (g+s)) := by omega
  have z := Finset.sum_congr (s₁ := Finset.univ) rfl (fun g _ => eq g)
  simp only [Finset.sum_add_distrib, translate] at z
  unfold up
  omega

private theorem twice_up (h : G → Nat) (s : G) : mismatch h s = 2 * up h s := by
  rw [mismatch, Finset.sum_add_distrib, balanced]
  change up h s + up h s = _
  omega

/-- The 6 by 12 ordinary patch seen from origin g, with column step a
and row step b. This includes periodic rectangles of any two dimensions. -/
def patch (h : G → Nat) (a b g : G) (y x : Nat) := h (g+(y • b+x • a))

private theorem patchMean (h : G → Nat) (a b : G) (y x : Nat) :
    (∑ g, patch h a b g y x) = ∑ g, h g := translate _ _

private theorem upshift (h : G → Nat) (a b : G) (y x : Nat) :
    (∑ g, (patch h a b g y (x+6) - patch h a b g y x)) = up h (6 • a) := by
  have z := translate (fun g => h (g+6 • a) - h g) (y • b+x • a)
  simpa only [patch, add_nsmul, add_assoc, up] using z

private theorem downshift (h : G → Nat) (a b : G) (y x : Nat) :
    (∑ g, (patch h a b g y x - patch h a b g y (x+6))) = up h (6 • a) := by
  have z := translate (fun g => h g - h (g+6 • a)) (y • b+x • a)
  rw [balanced] at z
  simpa only [patch, add_nsmul, add_assoc] using z

private theorem donorMean (h : G → Nat) (a b : G) (y x : Fin 6) :
    (∑ g, (patch h a b g y (donor y x) - patch h a b g y (3+x.val))) =
    (decide (donor y x ≠ 3+x.val)).toNat * up h (6 • a) := by
  rcases donor_geometry.1 y x with eq | eq | eq
  · simp [eq]
  · have ne : donor y x ≠ 3+x.val := by omega
    simpa [ne, eq] using upshift h a b y (3+x.val)
  · have ne : donor y x ≠ 3+x.val := by omega
    have one : (decide (donor y x ≠ 3+x.val)).toNat = 1 := by rw [decide_eq_true ne]; rfl
    rw [one, one_mul]
    calc
      _ = (∑ g, (patch h a b g y (donor y x) - patch h a b g y (donor y x+6))) := by rw [eq]
      _ = _ := downshift h a b y (donor y x)

private theorem swapThree {A B C : Type*} [Fintype A] [Fintype B] [Fintype C]
    (f : A → B → C → Nat) :
    (∑ a, ∑ b, ∑ c, f a b c) = ∑ b, ∑ c, ∑ a, f a b c := by
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun b _ => Finset.sum_comm

/-- On every finite periodic board, the improvement over the six-torus costs
at least four times that improvement in horizontal six-step mismatch density. -/
theorem defectBound (h : G → Nat) (a b : G)
    (ok : ∀ g, admissiblePatch (patch h a b g)) :
    14 * Fintype.card G ≤ 36 * (∑ g, h g) + 9 * mismatch h (6 • a) := by
  have localBound := Finset.sum_le_sum (s := Finset.univ) (fun g _ => foldBound _ (ok g))
  simp only [Finset.sum_const, Finset.card_univ, smul_eq_mul, Finset.sum_add_distrib] at localBound
  have base : (∑ g, ∑ y : Fin 6, ∑ x : Fin 6, patch h a b g y (3+x.val)) = 36 * ∑ g, h g := by
    rw [swapThree]
    simp only [patchMean, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
    omega
  have donors : (∑ g, ∑ y : Fin 6, ∑ x : Fin 6,
      (patch h a b g y (donor y x) - patch h a b g y (3+x.val))) = 18 * up h (6 • a) := by
    rw [swapThree]
    simp_rw [donorMean, ← Finset.sum_mul]
    rw [donor_geometry.2]
  rw [base, donors] at localBound
  rw [twice_up]
  omega


/-- For every origin, require at least two holes on each of the horizontal,
vertical and two diagonal six-cell segments. Reversing a segment preserves its count. -/
def fourDirections (h : G → Nat) (a b : G) : Prop := ∀ g,
  (2 ≤ ∑ j : Fin 6, h (g + j.val • a)) ∧
  (2 ≤ ∑ j : Fin 6, h (g + j.val • b)) ∧
  (2 ≤ ∑ j : Fin 6, h (g + (j.val • b + j.val • a))) ∧
  (2 ≤ ∑ j : Fin 6, h (g + (j.val • b + (5-j.val) • a)))

private theorem revSum (f : Fin 6 → Nat) : (∑ j, f j) = ∑ j, f (Fin.rev j) := by
  exact (Equiv.sum_comp (Fin.revPerm (n := 6)) f).symm

omit [Fintype G] in
private theorem transpose {h : G → Nat} {a b : G} (ok : fourDirections h a b) :
    fourDirections h b a := by
  intro g
  refine ⟨(ok g).2.1, (ok g).1, ?_, ?_⟩
  · simpa only [add_comm] using (ok g).2.2.1
  · apply (ok g).2.2.2.trans_eq
    rw [revSum (fun j : Fin 6 => h (g+(j.val • b + (5-j.val) • a)))]
    apply Finset.sum_congr rfl
    intro j _
    have e : (Fin.rev j).val = 5-j.val := by fin_cases j <;> rfl
    have f : 5-(Fin.rev j).val = j.val := by rw [e]; omega
    rw [f, e, add_comm ((5-j.val) • b)]

omit [Fintype G] in
private theorem patches {h : G → Nat} {a b : G} (ok : fourDirections h a b) (g : G) :
    admissiblePatch (patch h a b g) := by
  refine ⟨fun x => ?_, fun y => ?_, fun s => ?_, fun s => ?_⟩
  · simpa only [patch, add_assoc, add_left_comm, add_comm] using (ok (g+(3+x.val) • a)).2.1
  · apply ((ok (g+(y.val • b+3 • a))).1).trans_eq
    apply Finset.sum_congr rfl
    intro x _
    unfold patch
    rw [add_nsmul]
    congr 1
    ac_rfl
  · simpa only [patch, add_nsmul, add_assoc, add_left_comm, add_comm] using (ok (g+s.val • a)).2.2.1
  · simpa only [patch, add_nsmul, add_assoc, add_left_comm, add_comm] using (ok (g+s.val • a)).2.2.2

/-- Both six-step translates must differ from the board on a positive portion
of all cells if its occupied density exceeds 11/18. Take h to be 1 at holes
and 0 elsewhere. The quantitative bound is excess density ≤ min(δₓ,δᵧ)/4. -/
theorem twoDirectionBound (h : G → Nat) (a b : G) (ok : fourDirections h a b) :
    14 * Fintype.card G ≤ 36 * (∑ g, h g) +
      9 * min (mismatch h (6 • a)) (mismatch h (6 • b)) := by
  have x := defectBound h a b (patches ok)
  have y := defectBound h b a (patches (transpose ok))
  omega

end Problems.A2606_12880_02.Defect
