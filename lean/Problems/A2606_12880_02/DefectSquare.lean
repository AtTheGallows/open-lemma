import Problems.A2606_12880_02.DefectPeriodic
import Problems.A2606_12880_02.Statement

namespace Problems.A2606_12880_02.Defect

/-- Sum a weight on an ordinary rectangle, with no wrap at either edge. -/
def rectangleSum (height width : Nat) (h : Nat → Nat → Nat) : Nat :=
  ∑ p : Fin height × Fin width, h p.1.val p.2.val

private theorem offsetSum (h : Nat → Nat → Nat) {m n M N y x : Nat}
    (hy : m+y ≤ M) (hx : n+x ≤ N) :
    rectangleSum m n (fun i j => h (i+y) (j+x)) ≤ rectangleSum M N h := by
  let e (p : Fin m × Fin n) : Fin M × Fin N :=
    (⟨p.1.val+y, by have := p.1.isLt; omega⟩, ⟨p.2.val+x, by have := p.2.isLt; omega⟩)
  unfold rectangleSum
  apply Finset.sum_le_sum_of_injOn (s := Finset.univ) (g := fun p : Fin M × Fin N => h p.1.val p.2.val) e _ (Finset.subset_univ _) (fun _ _ => le_rfl) (fun _ _ _ => Nat.zero_le _)
  intro p _ q _ he
  have h₁ := congrArg (fun t : Fin M × Fin N => t.1.val) he
  have h₂ := congrArg (fun t : Fin M × Fin N => t.2.val) he
  dsimp [e] at h₁ h₂
  exact Prod.ext (Fin.ext (by omega)) (Fin.ext (by omega))

/-- Number of unequal pairs of holes/occupied cells six columns apart, for a
zero-one weight. Both sites must be inside the square. -/
def squareMismatch (n : Nat) (h : Nat → Nat → Nat) : Nat :=
  rectangleSum n (n-6) (fun i j => (h i (j+6)-h i j)+(h i j-h i (j+6)))

private def pos (y x : Fin 6) := (decide (3+x.val < donor y x)).toNat
private def neg (y x : Fin 6) := (decide (donor y x < 3+x.val)).toNat

private theorem counts :
    (∑ y : Fin 6, ∑ x : Fin 6, pos y x) = 9 ∧
    (∑ y : Fin 6, ∑ x : Fin 6, neg y x) = 9 ∧
    (∀ y x : Fin 6, donor y x ≤ 11) := by decide

private def rises (n : Nat) (h : Nat → Nat → Nat) :=
  rectangleSum n (n-6) (fun i j => h i (j+6)-h i j)
private def falls (n : Nat) (h : Nat → Nat → Nat) :=
  rectangleSum n (n-6) (fun i j => h i j-h i (j+6))

private theorem donorSum (n : Nat) (hn : 11 ≤ n) (h : Nat → Nat → Nat) (y x : Fin 6) :
    rectangleSum (n-5) (n-11) (fun i j => h (i+y.val) (j+donor y x) - h (i+y.val) (j+(3+x.val))) ≤
      pos y x * rises n h + neg y x * falls n h := by
  have hy : n-5+y.val ≤ n := by omega
  have hd := counts.2.2 y x
  rcases donor_geometry.1 y x with eq | eq | eq
  · simp [eq, rectangleSum, pos, neg]
  · have hp : 3+x.val < donor y x := by omega
    have hm : ¬donor y x < 3+x.val := by omega
    simp only [pos, neg, decide_eq_true hp, decide_eq_false hm, Bool.toNat_true,
      Bool.toNat_false, one_mul, zero_mul, Nat.add_zero]
    have z := offsetSum (fun i j => h i (j+6) - h i j) hy
      (show n-11+(3+x.val) ≤ n-6 by omega)
    simpa only [rises, eq, Nat.add_assoc] using z
  · have hp : ¬3+x.val < donor y x := by omega
    have hm : donor y x < 3+x.val := by omega
    simp only [pos, neg, decide_eq_true hm, decide_eq_false hp, Bool.toNat_true,
      Bool.toNat_false, one_mul, zero_mul, Nat.zero_add]
    have z := offsetSum (fun i j => h i j-h i (j+6)) hy
      (show n-11+donor y x ≤ n-6 by omega)
    simpa only [falls, Nat.add_assoc, eq] using z

/-- All 12-by-6 patches staying in the square meet their ordinary window conditions. -/
def squarePatches (n : Nat) (h : Nat → Nat → Nat) : Prop :=
  ∀ (i : Fin (n-5)) (j : Fin (n-11)),
    admissiblePatch (fun y x => h (i.val+y) (j.val+x))

theorem squareBound (n : Nat) (hn : 11 ≤ n) (h : Nat → Nat → Nat) (ok : squarePatches n h) :
    14*((n-5)*(n-11)) ≤ 36*rectangleSum n n h + 9*squareMismatch n h := by
  let K := Fin (n-5) × Fin (n-11)
  have localBound := Finset.sum_le_sum (s := (Finset.univ : Finset K))
    (fun p _ => foldBound _ (ok p.1 p.2))
  simp only [Finset.sum_const, Finset.card_univ, smul_eq_mul, Finset.sum_add_distrib] at localBound
  have reorder (f : K → Fin 6 → Fin 6 → Nat) :
      (∑ p, ∑ y, ∑ x, f p y x) = ∑ y, ∑ x, ∑ p, f p y x := by
    rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun _ _ => Finset.sum_comm
  rw [reorder, reorder (fun (p : K) (y x : Fin 6) =>
    h (p.1.val+y.val) (p.2.val+donor y x) - h (p.1.val+y.val) (p.2.val+(3+x.val)))] at localBound
  have base (y x : Fin 6) :
      (∑ p : K, h (p.1.val+y.val) (p.2.val+(3+x.val))) ≤ rectangleSum n n h :=
    offsetSum h (by omega) (by omega)
  have bs := Finset.sum_le_sum (s := Finset.univ) fun y _ =>
    Finset.sum_le_sum (s := Finset.univ) fun x _ => base y x
  have ds := Finset.sum_le_sum (s := Finset.univ) fun y _ =>
    Finset.sum_le_sum (s := Finset.univ) fun x _ => donorSum n hn h y x
  simp only [rectangleSum] at ds
  simp only [Finset.sum_add_distrib, ← Finset.sum_mul, counts.1, counts.2.1] at ds
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] at bs
  have mm : squareMismatch n h = rises n h + falls n h := by
    simp only [squareMismatch, rises, falls, rectangleSum, Finset.sum_add_distrib]
  dsimp only [K] at localBound
  simp only [Fintype.card_prod, Fintype.card_fin, Nat.mul_comm ((n-5)*(n-11)) 14] at localBound
  have final := localBound.trans (Nat.add_le_add bs ds)
  rw [mm]
  omega

/-- Coordinates in Ku's source statement are (column, row); the transfer
argument indexes a patch by (row, column). -/
def holes (S : Finset (Int × Int)) (y x : Nat) : Nat :=
  if ((x:Int),(y:Int)) ∈ S then 0 else 1

private theorem sourceLine (n : Nat) (S : Finset (Int × Int))
    (cfg : Problems.A2606_12880_02.configuration false n 6 S)
    (x y dx dy : Int) (dir : (dx,dy) ∈ ([(1,0),(0,1),(1,1),(-1,1)] : List (Int × Int)))
    (inside : ∀ j : Fin 6, 0 ≤ x+j.val*dx ∧ x+j.val*dx < n ∧
      0 ≤ y+j.val*dy ∧ y+j.val*dy < n) :
    2 ≤ ∑ j : Fin 6, (if (x+j.val*dx, y+j.val*dy) ∈ S then 0 else 1 : Nat) := by
  have q := cfg.2 x y (dx,dy) dir (fun i hi => inside ⟨i,hi⟩)
  simp only [Bool.false_eq_true, ite_false] at q
  rw [Finset.card_filter] at q
  rw [Fin.sum_univ_eq_sum_range (fun j : Nat =>
    if (x+(j:Int)*dx, y+(j:Int)*dy) ∈ S then 0 else 1)]
  simpa only [ite_not] using q

private def ordinaryLines (n : Nat) (h : Nat → Nat → Nat) : Prop :=
  (∀ i j, i < n → j+5 < n → 2 ≤ ∑ t : Fin 6, h i (j+t.val)) ∧
  (∀ i j, i+5 < n → j < n → 2 ≤ ∑ t : Fin 6, h (i+t.val) j) ∧
  (∀ i j, i+5 < n → j+5 < n → 2 ≤ ∑ t : Fin 6, h (i+t.val) (j+t.val)) ∧
  (∀ i j, i+5 < n → j+5 < n → 2 ≤ ∑ t : Fin 6, h (i+t.val) (j+(5-t.val)))

private theorem sourceLines {n : Nat} {S : Finset (Int × Int)}
    (cfg : Problems.A2606_12880_02.configuration false n 6 S) : ordinaryLines n (holes S) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro i j hi hj
    have z := sourceLine n S cfg j i 1 0 (by decide) (fun t => by
      simp only [Int.mul_one, Int.mul_zero, Int.add_zero]; have := t.isLt; omega)
    simpa [holes] using z
  · intro i j hi hj
    have z := sourceLine n S cfg j i 0 1 (by decide) (fun t => by
      simp only [Int.mul_one, Int.mul_zero, Int.add_zero]; have := t.isLt; omega)
    simpa [holes] using z
  · intro i j hi hj
    have z := sourceLine n S cfg j i 1 1 (by decide) (fun t => by
      simp only [Int.mul_one]; have := t.isLt; omega)
    simpa [holes] using z
  · intro i j hi hj
    have z := sourceLine n S cfg ((j:Int)+5) i (-1) 1 (by decide) (fun t => by
      simp only [Int.mul_neg, Int.mul_one]; have := t.isLt; omega)
    apply z.trans_eq
    apply Finset.sum_congr rfl
    intro t _
    have v : ((j+(5-t.val):Nat):Int) = (j:Int)+5 + (t.val:Int)*(-1) := by
      have := t.isLt; simp; omega
    simp only [holes, Nat.cast_add, Int.mul_one, ← v]

private theorem ordinaryTranspose {n : Nat} {h : Nat → Nat → Nat} (ok : ordinaryLines n h) :
    ordinaryLines n (fun y x => h x y) := by
  refine ⟨fun i j hi hj => ok.2.1 j i hj hi, fun i j hi hj => ok.1 j i hj hi,
    fun i j hi hj => ok.2.2.1 j i hj hi, ?_⟩
  intro i j hi hj
  apply (ok.2.2.2 j i hj hi).trans_eq
  rw [← Equiv.sum_comp (Fin.revPerm (n := 6)) (fun t : Fin 6 => h (j+t.val) (i+(5-t.val)))]
  apply Finset.sum_congr rfl
  intro t _
  have e : ((Fin.revPerm (n := 6)) t).val = 5-t.val := by fin_cases t <;> rfl
  rw [e, show 5-(5-t.val) = t.val by omega]

private theorem localPatches {n : Nat} {h : Nat → Nat → Nat} (ok : ordinaryLines n h) :
    squarePatches n h := by
  intro i j
  refine ⟨fun x => ?_, fun y => ?_, fun s => ?_, fun s => ?_⟩
  · exact ok.2.1 i.val (j.val+(3+x.val)) (by omega) (by omega)
  · simpa only [Nat.add_assoc] using ok.1 (i.val+y.val) (j.val+3) (by omega) (by omega)
  · simpa only [Nat.add_assoc] using ok.2.2.1 i.val (j.val+s.val) (by omega) (by omega)
  · simpa only [Nat.add_assoc] using ok.2.2.2 i.val (j.val+s.val) (by omega) (by omega)

/-- Ordinary square-board bound using exactly the source configuration, with
both endpoints of each six-step comparison inside the board. -/
theorem ordinarySquare (n : Nat) (hn : 11 ≤ n) (S : Finset (Int × Int))
    (cfg : Problems.A2606_12880_02.configuration false n 6 S) :
    14*((n-5)*(n-11)) ≤ 36*rectangleSum n n (holes S) +
      9*min (squareMismatch n (holes S)) (squareMismatch n (fun y x => holes S x y)) := by
  have ok := sourceLines cfg
  have x := squareBound n hn (holes S) (localPatches ok)
  have y := squareBound n hn (fun i j => holes S j i) (localPatches (ordinaryTranspose ok))
  have swap : rectangleSum n n (fun i j => holes S j i) = rectangleSum n n (holes S) := by
    simp only [rectangleSum, Fintype.sum_prod_type]
    exact Finset.sum_comm
  rw [swap] at y
  omega

end Problems.A2606_12880_02.Defect
