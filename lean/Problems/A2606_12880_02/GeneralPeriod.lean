import Problems.A2606_12880_02.GeneralFold
import Mathlib.Algebra.Group.Action.End
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Abel
import Mathlib.Algebra.Group.Fin.Basic

namespace Problems.A2606_12880_02.Stability

section
variable {G : Type*} [AddCommGroup G] [Fintype G]
variable {k : Nat} [NeZero k]

/-- A straight, ordinary length-k window in direction v from every possible origin. -/
def windows (k : Nat) (h : G → Bool) (v : G) : Prop :=
  ∀ g, 2 ≤ ∑ j : Fin k, (h (g+j.val • v)).toNat

def four (k : Nat) (h : G → Bool) (a b : G) : Prop :=
  windows k h a ∧ windows k h b ∧ windows k h (a+b) ∧ windows k h (b-a)

def mass (h : G → Bool) := ∑ g, (h g).toNat

/-- The number of sites differing from the translate by v. -/
def differences (h : G → Bool) (v : G) : Nat :=
  ∑ g, (decide (h (g+v) ≠ h g)).toNat

def boardPatch (h : G → Bool) (a b g : G) (y : Fin k) (x : Int) : Bool :=
  h (g+(y.val • b+x • a))

omit [Fintype G] [NeZero k] in
private theorem patchGood (h : G → Bool) (a b : G) (ok : four k h a b) (g : G) :
    patchOK (boardPatch h a b g : Fin k → Int → Bool) := by
  refine ⟨fun y => ?_, fun x => ?_, fun i => ?_, fun i => ?_⟩
  · apply (ok.1 (g+y.val • b)).trans_eq
    apply Finset.sum_congr rfl; intro x _
    simp only [boardPatch, natCast_zsmul, add_assoc]
  · apply (ok.2.1 (g+x.val • a)).trans_eq
    apply Finset.sum_congr rfl; intro y _
    simp only [boardPatch, natCast_zsmul, add_assoc, add_comm, add_left_comm]
  · apply (ok.2.2.1 (g + (((i.val:Int)-(k/2:Nat)) • a))).trans_eq
    apply Finset.sum_congr rfl; intro y _
    simp only [boardPatch, offset, add_zsmul, sub_zsmul, natCast_zsmul, nsmul_add]
    congr 2; abel
  · apply (ok.2.2.2 (g + (((i.val:Int)+(k/2:Nat)) • a))).trans_eq
    apply Finset.sum_congr rfl; intro y _
    simp only [boardPatch, offset, add_zsmul, sub_zsmul, natCast_zsmul, nsmul_sub]
    congr 2; abel

omit [Fintype G] [NeZero k] in
private theorem reversed {h : G → Bool} {v : G} (ok : windows k h v) : windows k h (-v) := by
  intro g
  apply (ok (g-(k-1) • v)).trans_eq
  rw [← Equiv.sum_comp (Fin.revPerm (n:=k))
    (fun j : Fin k => (h ((g-(k-1) • v)+j.val • v)).toNat)]
  apply Finset.sum_congr rfl; intro j _
  have size : ((Fin.revPerm (n:=k)) j).val + j.val = k-1 := by
    change k-(j.val+1)+j.val=k-1
    omega
  have shift := congrArg (fun n : Nat => n • v) size
  simp only [add_nsmul] at shift
  have cancel : j.val • (-v) + j.val • v = 0 := by rw [← nsmul_add]; simp
  have nv : j.val • (-v) = -(j.val • v) := eq_neg_of_add_eq_zero_left cancel
  rw [nv, ← shift]
  congr 2; abel

omit [Fintype G] in
private theorem swapped {h : G → Bool} {a b : G} (ok : four k h a b) : four k h b a :=
  ⟨ok.2.1,ok.1,by simpa [add_comm] using ok.2.2.1,
    by simpa only [neg_sub] using reversed ok.2.2.2⟩

private theorem translate (f : G → Nat) (s : G) : (∑ g, f (g+s)) = ∑ g, f g :=
  Equiv.sum_comp (Equiv.addRight s) f

private def rise (h : G → Bool) (v : G) := ∑ g, ((h (g+v)).toNat-(h g).toNat)
private def fall (h : G → Bool) (v : G) := ∑ g, ((h g).toNat-(h (g+v)).toNat)

private theorem totalDiff (h : G → Bool) (v : G) : rise h v + fall h v = differences h v := by
  rw [rise, fall, ← Finset.sum_add_distrib, differences]
  apply Finset.sum_congr rfl; intro g _
  cases h (g+v) <;> cases h g <;> decide

omit [NeZero k] in
private theorem shifts (h : G → Bool) (a b : G) (y x : Fin k) :
    (∑ g, (boardPatch h a b g y x.val).toNat) = mass h ∧
    (∑ g, ((boardPatch h a b g y ((x.val:Int)+k)).toNat-(boardPatch h a b g y x.val).toNat))
      = rise h (k • a) ∧
    (∑ g, ((boardPatch h a b g y ((x.val:Int)-k)).toNat-(boardPatch h a b g y x.val).toNat))
      = fall h (k • a) := by
  constructor
  · exact translate (fun g => (h g).toNat) _
  constructor
  · have z := translate (fun g => (h (g+k • a)).toNat-(h g).toNat) (y.val • b+x.val • a)
    simpa only [boardPatch, add_zsmul, natCast_zsmul, add_assoc, rise] using z
  · have z := translate (fun g => (h g).toNat-(h (g+k • a)).toNat)
      (y.val • b+(x.val • a-k • a))
    simpa only [boardPatch, sub_eq_add_neg, add_zsmul, neg_zsmul, natCast_zsmul,
      add_assoc, neg_add_cancel, add_zero, fall] using z

private theorem interchange {A B C : Type*} [Fintype A] [Fintype B] [Fintype C]
    (f : A → B → C → Nat) :
    (∑ a, ∑ b, ∑ c, f a b c) = ∑ b, ∑ c, ∑ a, f a b c := by
  rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun _ _ => Finset.sum_comm

/-- A torus hole lower bound m gives a quantitative k-step comparison.
The coefficient is floor(k²/4), before dividing by k² times the area. -/
theorem horizontal (m : Nat) (minBound : ∀ T : Fin k → Fin k → Bool,
    torus T → m ≤ ∑ y, ∑ x, (T y x).toNat)
    (h : G → Bool) (a b : G) (ok : four k h a b) :
    m * Fintype.card G ≤ k^2 * mass h + (k^2/4) * differences h (k • a) := by
  let B (g : G) := boardPatch h a b g (k := k)
  have repairSmall (g : G) := minBound _ (repairValid (B g) (patchGood h a b ok g))
  have localBound (g : G) := (repairSmall g).trans
    (Finset.sum_le_sum (fun y _ => Finset.sum_le_sum (fun x _ => repairCost (B g) y x)))
  have z := Finset.sum_le_sum (s := Finset.univ) (fun g _ => localBound g)
  rw [interchange] at z
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum, B] at z
  simp_rw [(shifts h a b _ _).1, (shifts h a b _ _).2.1, (shifts h a b _ _).2.2] at z
  simp only [← Finset.sum_mul, (edgeCounts k).1, (edgeCounts k).2,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] at z
  rw [← totalDiff]
  simpa only [Nat.mul_comm (Fintype.card G) m, pow_two, Nat.mul_add, Nat.add_assoc, Nat.mul_assoc] using z

theorem stability (m : Nat) (minBound : ∀ T : Fin k → Fin k → Bool,
    torus T → m ≤ ∑ y, ∑ x, (T y x).toNat)
    (h : G → Bool) (a b : G) (ok : four k h a b) :
    m * Fintype.card G ≤ k^2 * mass h +
      (k^2/4) * min (differences h (k • a)) (differences h (k • b)) := by
  rcases le_total (differences h (k • a)) (differences h (k • b)) with e | e
  · rw [min_eq_left e]; exact horizontal m minBound h a b ok
  · rw [min_eq_right e]; exact horizontal m minBound h b a (swapped ok)
end

section
private theorem torusThree :
    (∀ T : Fin 3 → Fin 3 → Bool, torus T → 8 ≤ ∑ y, ∑ x, (T y x).toNat) ∧
    ∃ T : Fin 3 → Fin 3 → Bool, torus T ∧ (∑ y, ∑ x, (T y x).toNat) = 8 := by
  unfold torus
  decide +kernel

/-- The five-period pattern has one occupied residue, x+2y ≡ 0 mod 5. -/
def fiveHoles (g : Fin 5) := decide (g≠0)

theorem sharpThree :
    (∀ T : Fin 3 → Fin 3 → Bool, torus T → 8 ≤ ∑ y, ∑ x, (T y x).toNat) ∧
    (∃ T : Fin 3 → Fin 3 → Bool, torus T ∧ (∑ y, ∑ x, (T y x).toNat) = 8) ∧
    four 3 fiveHoles 1 2 ∧ mass fiveHoles = 4 ∧
    differences fiveHoles (3 • (1 : Fin 5)) = 2 ∧
    differences fiveHoles (3 • (2 : Fin 5)) = 2 ∧
    8 * Fintype.card (Fin 5) = 3^2 * mass fiveHoles + (3^2/4) *
      min (differences fiveHoles (3 • (1 : Fin 5))) (differences fiveHoles (3 • (2 : Fin 5))) := by
  refine ⟨torusThree.1,torusThree.2,?_⟩
  unfold four windows
  decide +kernel
end

end Problems.A2606_12880_02.Stability
