import Problems.A2606_12880_02.GeneralPeriod
import Problems.A2606_12880_02.Statement

namespace Problems.A2606_12880_02.Stability

section
variable {k : Nat} [NeZero k]

def rect (m n : Nat) (f : Nat → Nat → Nat) := ∑ p : Fin m × Fin n, f p.1.val p.2.val

private theorem offsetRect (h : Nat → Nat → Nat) {m n M N y x : Nat}
    (hy : m+y ≤ M) (hx : n+x ≤ N) :
    rect m n (fun i j => h (i+y) (j+x)) ≤ rect M N h := by
  let e (p : Fin m × Fin n) : Fin M × Fin N :=
    (⟨p.1.val+y, by have := p.1.isLt; omega⟩, ⟨p.2.val+x, by have := p.2.isLt; omega⟩)
  unfold rect
  apply Finset.sum_le_sum_of_injOn (s := Finset.univ) (g := fun p : Fin M × Fin N => h p.1.val p.2.val)
    e _ (Finset.subset_univ _) (fun _ _ => le_rfl) (fun _ _ _ => Nat.zero_le _)
  intro p _ q _ he
  have h₁ := congrArg (fun t : Fin M × Fin N => t.1.val) he
  have h₂ := congrArg (fun t : Fin M × Fin N => t.2.val) he
  dsimp [e] at h₁ h₂
  exact Prod.ext (Fin.ext (by omega)) (Fin.ext (by omega))

def sqMass (n : Nat) (h : Nat → Nat → Bool) := rect n n (fun i j => (h i j).toNat)
def sqDiff (k n : Nat) (h : Nat → Nat → Bool) :=
  rect n (n-k) fun i j => (decide (h i (j+k) ≠ h i j)).toNat
private def up (k n : Nat) (h : Nat → Nat → Bool) :=
  rect n (n-k) fun i j => (h i (j+k)).toNat-(h i j).toNat
private def down (k n : Nat) (h : Nat → Nat → Bool) :=
  rect n (n-k) fun i j => (h i j).toNat-(h i (j+k)).toNat

private theorem both (k n : Nat) (h : Nat → Nat → Bool) :
    up k n h + down k n h = sqDiff k n h := by
  unfold up down sqDiff rect
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl; intro p _
  dsimp only
  cases h p.1.val (p.2.val+k) <;> cases h p.1.val p.2.val <;> decide

abbrev origins (k n : Nat) := Fin (n+1-k) × Fin (n+1-(k+2*(k/2)))

def openPatch (h : Nat → Nat → Bool) {n : Nat} (p : origins k n) (y : Fin k) (z : Int) :=
  h (p.1.val+y.val) (p.2.val + (((k/2:Nat):Int)+z).toNat)

omit [NeZero k] in
private theorem radiusHalf (y : Fin k) : radius y ≤ k/2 := by
  unfold radius offset
  have := y.isLt
  omega

private theorem sums (n : Nat) (hn : k+2*(k/2) ≤ n) (h : Nat → Nat → Bool) (y x : Fin k) :
    (∑ p : origins k n, (openPatch h p y x.val).toNat) ≤ sqMass n h ∧
    (∑ p : origins k n, (leftEdge y x).toNat *
      ((openPatch h p y ((x.val:Int)+k)).toNat-(openPatch h p y x.val).toNat))
      ≤ (leftEdge y x).toNat * up k n h ∧
    (∑ p : origins k n, (rightEdge y x).toNat *
      ((openPatch h p y ((x.val:Int)-k)).toNat-(openPatch h p y x.val).toNat))
      ≤ (rightEdge y x).toNat * down k n h := by
  have pos := NeZero.pos k
  have hy : (n+1-k)+y.val ≤ n := by omega
  have mid : (((k/2:Nat):Int)+x.val).toNat = k/2+x.val := by omega
  have rad := radiusHalf y
  constructor
  · have ub := offsetRect (fun i j => (h i j).toNat) hy
      (show (n+1-(k+2*(k/2)))+(k/2+x.val) ≤ n by omega)
    simpa only [openPatch, mid, rect, sqMass] using ub
  constructor
  · by_cases e : x.val < radius y
    · have yes : leftEdge y x = true := decide_eq_true e
      simp only [yes, Bool.toNat_true, one_mul]
      have out : (((k/2:Nat):Int)+((x.val:Int)+k)).toNat = (k/2+x.val)+k := by omega
      have ub := offsetRect (fun i j => (h i (j+k)).toNat-(h i j).toNat) hy
        (show (n+1-(k+2*(k/2)))+(k/2+x.val) ≤ n-k by omega)
      simpa only [openPatch, mid, out, rect, up, Nat.add_assoc] using ub
    · simp [leftEdge, e]
  · by_cases e : k ≤ x.val+radius y
    · have yes : rightEdge y x = true := decide_eq_true e
      simp only [yes, Bool.toNat_true, one_mul]
      have out : (((k/2:Nat):Int)+((x.val:Int)-k)).toNat = k/2+x.val-k := by omega
      have start : (k/2+x.val-k)+k=k/2+x.val := by omega
      have ub := offsetRect (fun i j => (h i j).toNat-(h i (j+k)).toNat) hy
        (show (n+1-(k+2*(k/2)))+(k/2+x.val-k) ≤ n-k by omega)
      simp only [rect, Nat.add_assoc, start] at ub
      simpa only [openPatch, mid, out, rect, down] using ub
    · simp [rightEdge, e]

theorem openHorizontal (n m : Nat) (hn : k+2*(k/2) ≤ n)
    (minBound : ∀ T : Fin k → Fin k → Bool, torus T → m ≤ ∑ y, ∑ x, (T y x).toNat)
    (h : Nat → Nat → Bool) (ok : ∀ p : origins k n, patchOK (openPatch h p)) :
    m*((n+1-k)*(n+1-(k+2*(k/2)))) ≤ k^2*sqMass n h + (k^2/4)*sqDiff k n h := by
  have localBound (p : origins k n) := (minBound _ (repairValid _ (ok p))).trans
    (Finset.sum_le_sum (fun y _ => Finset.sum_le_sum (fun x _ => repairCost (openPatch h p) y x)))
  have z := Finset.sum_le_sum (s := Finset.univ) (fun p _ => localBound p)
  have reorder (f : origins k n → Fin k → Fin k → Nat) :
      (∑ p, ∑ y, ∑ x, f p y x) = ∑ y, ∑ x, ∑ p, f p y x := by
    rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun _ _ => Finset.sum_comm
  rw [reorder] at z
  simp only [Finset.sum_add_distrib] at z
  have ub := Finset.sum_le_sum (s:=Finset.univ) fun y _ =>
    Finset.sum_le_sum (s:=Finset.univ) fun x _ =>
      Nat.add_le_add (Nat.add_le_add (sums n hn h y x).1 (sums n hn h y x).2.1) (sums n hn h y x).2.2
  simp only [Finset.sum_add_distrib] at ub
  have result := z.trans ub
  simp only [← Finset.sum_mul, (edgeCounts k).1, (edgeCounts k).2, Finset.sum_const,
    Finset.card_univ, Fintype.card_prod, Fintype.card_fin, smul_eq_mul] at result
  rw [← both]
  simpa only [Nat.mul_comm m ((n+1-k)*(n+1-(k+2*(k/2)))), pow_two, Nat.mul_add,
    Nat.add_assoc, Nat.mul_assoc] using result
end

section
variable {k : Nat} [NeZero k]

def holeFlag (S : Finset (Int × Int)) (y x : Nat) := decide (((x:Int),(y:Int)) ∉ S)

private theorem bitFlag (S : Finset (Int × Int)) (x y : Int) :
    (decide ((x,y) ∉ S)).toNat = if (x,y) ∈ S then 0 else 1 := by
  by_cases e : (x,y) ∈ S <;> simp [e]

private theorem sourceLine (n k : Nat) (S : Finset (Int × Int))
    (cfg : Problems.A2606_12880_02.configuration false n k S)
    (x y dx dy : Int) (dir : (dx,dy) ∈ ([(1,0),(0,1),(1,1),(-1,1)] : List (Int × Int)))
    (inside : ∀ j : Fin k, 0 ≤ x+j.val*dx ∧ x+j.val*dx < n ∧
      0 ≤ y+j.val*dy ∧ y+j.val*dy < n) :
    2 ≤ ∑ j : Fin k, (decide ((x+j.val*dx, y+j.val*dy) ∉ S)).toNat := by
  have q := cfg.2 x y (dx,dy) dir (fun i hi => inside ⟨i,hi⟩)
  simp only [Bool.false_eq_true, ite_false] at q
  rw [Finset.card_filter] at q
  simp_rw [bitFlag]
  rw [Fin.sum_univ_eq_sum_range (fun j : Nat => if (x+(j:Int)*dx,y+(j:Int)*dy) ∈ S then 0 else 1)]
  simpa only [ite_not] using q

private def lines (n k : Nat) (h : Nat → Nat → Bool) : Prop :=
  (∀ i j, i < n → j+k ≤ n → 2 ≤ ∑ t : Fin k, (h i (j+t.val)).toNat) ∧
  (∀ i j, i+k ≤ n → j < n → 2 ≤ ∑ t : Fin k, (h (i+t.val) j).toNat) ∧
  (∀ i j, i+k ≤ n → j+k ≤ n → 2 ≤ ∑ t : Fin k, (h (i+t.val) (j+t.val)).toNat) ∧
  (∀ i j, i+k ≤ n → j+k ≤ n → 2 ≤ ∑ t : Fin k, (h (i+t.val) (j+(k-1-t.val))).toNat)

omit [NeZero k] in
private theorem sourceLines {n : Nat} {S : Finset (Int × Int)}
    (cfg : Problems.A2606_12880_02.configuration false n k S) : lines n k (holeFlag S) := by
  refine ⟨?_,?_,?_,?_⟩
  · intro i j hi hj
    have z := sourceLine n k S cfg j i 1 0 (by decide) (fun t => by
      simp only [Int.mul_one, Int.mul_zero, Int.add_zero]; have := t.isLt; omega)
    simpa [holeFlag] using z
  · intro i j hi hj
    have z := sourceLine n k S cfg j i 0 1 (by decide) (fun t => by
      simp only [Int.mul_one, Int.mul_zero, Int.add_zero]; have := t.isLt; omega)
    simpa [holeFlag] using z
  · intro i j hi hj
    have z := sourceLine n k S cfg j i 1 1 (by decide) (fun t => by
      simp only [Int.mul_one]; have := t.isLt; omega)
    simpa [holeFlag] using z
  · intro i j hi hj
    have z := sourceLine n k S cfg ((j:Int)+(k-1:Nat)) i (-1) 1 (by decide) (fun t => by
      simp only [Int.mul_neg, Int.mul_one]; have := t.isLt; omega)
    apply z.trans_eq
    apply Finset.sum_congr rfl; intro t _
    have v : ((j+(k-1-t.val):Nat):Int) = (j:Int)+(k-1:Nat) + (t.val:Int)*(-1) := by
      have := t.isLt; simp; omega
    simp only [holeFlag, Nat.cast_add, Int.mul_one, ← v]

omit [NeZero k] in
private theorem transpose {n : Nat} {h : Nat → Nat → Bool} (ok : lines n k h) :
    lines n k (fun y x => h x y) := by
  refine ⟨fun i j hi hj => ok.2.1 j i hj hi, fun i j hi hj => ok.1 j i hj hi,
    fun i j hi hj => ok.2.2.1 j i hj hi, ?_⟩
  intro i j hi hj
  apply (ok.2.2.2 j i hj hi).trans_eq
  rw [← Equiv.sum_comp (Fin.revPerm (n:=k)) (fun t : Fin k => (h (j+t.val) (i+(k-1-t.val))).toNat)]
  apply Finset.sum_congr rfl; intro t _
  have e : ((Fin.revPerm (n:=k)) t).val = k-1-t.val := by change k-(t.val+1)=_; omega
  rw [e, show k-1-(k-1-t.val) = t.val by omega]

private theorem patches {n : Nat} {h : Nat → Nat → Bool} (ok : lines n k h)
    (p : origins k n) : patchOK (openPatch h p : Fin k → Int → Bool) := by
  have ip := p.1.isLt
  have jp := p.2.isLt
  have pos := NeZero.pos k
  refine ⟨fun y => ?_,fun x => ?_, fun a => ?_, fun a => ?_⟩
  · apply (ok.1 (p.1.val+y.val) (p.2.val+k/2) (by omega) (by omega)).trans_eq
    apply Finset.sum_congr rfl; intro x _
    unfold openPatch
    congr 2
    omega
  · apply (ok.2.1 p.1.val (p.2.val+(k/2+x.val)) (by omega) (by omega)).trans_eq
    apply Finset.sum_congr rfl; intro y _
    unfold openPatch
    congr 2
  · apply (ok.2.2.1 p.1.val (p.2.val+a.val) (by omega) (by omega)).trans_eq
    apply Finset.sum_congr rfl; intro y _
    unfold openPatch offset
    congr 2
    omega
  · apply (ok.2.2.2 p.1.val (p.2.val+a.val+(2*(k/2)-(k-1))) (by omega) (by omega)).trans_eq
    apply Finset.sum_congr rfl; intro y _
    unfold openPatch offset
    congr 2
    omega

/-- Every ordinary n-square in the original catalogue statement obeys the bound.
Each counted mismatch has both endpoints inside the square. -/
theorem sourceSquare (n m : Nat) (hn : k+2*(k/2) ≤ n)
    (minBound : ∀ T : Fin k → Fin k → Bool, torus T → m ≤ ∑ y, ∑ x, (T y x).toNat)
    (S : Finset (Int × Int)) (cfg : Problems.A2606_12880_02.configuration false n k S) :
    m*((n+1-k)*(n+1-(k+2*(k/2)))) ≤ k^2*sqMass n (holeFlag S) +
      (k^2/4)*min (sqDiff k n (holeFlag S)) (sqDiff k n (fun y x => holeFlag S x y)) := by
  have ok := sourceLines cfg
  have x := openHorizontal n m hn minBound _ (patches ok)
  have y := openHorizontal n m hn minBound _ (patches (transpose ok))
  have swap : sqMass n (fun i j => holeFlag S j i) = sqMass n (holeFlag S) := by
    simp only [sqMass, rect, Fintype.sum_prod_type]
    exact Finset.sum_comm
  rw [swap] at y
  rcases le_total (sqDiff k n (holeFlag S)) (sqDiff k n (fun y x => holeFlag S x y)) with e | e
  · rwa [min_eq_left e]
  · rwa [min_eq_right e]
end

end Problems.A2606_12880_02.Stability
