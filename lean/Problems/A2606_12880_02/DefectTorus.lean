import Mathlib.Tactic.FinCases
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fintype.Vector

namespace Problems.A2606_12880_02.Defect

private theorem blocking : ∀ (a0 a1 a2 a3 a4 a5 a6 a7 a8 : Bool),
    (a0 || a3 || a6) = true →
    (a1 || a4 || a7) = true →
    (a2 || a5 || a8) = true →
    (a0 || a1 || a2) = true →
    (a3 || a4 || a5) = true →
    (a6 || a7 || a8) = true →
    (a0 || a5 || a7) = true →
    (a1 || a3 || a8) = true →
    (a2 || a4 || a6) = true →
    (a0 || a4 || a8) = true →
    (a1 || a5 || a6) = true →
    (a2 || a3 || a7) = true →
    5 ≤ a0.toNat + a1.toNat + a2.toNat + a3.toNat + a4.toNat + a5.toNat + a6.toNat + a7.toNat + a8.toNat := by decide

theorem grid (a0 a1 a2 a3 a4 a5 a6 a7 a8 : Nat)
    (h0 : 4 ≤ a0 + a3 + a6)
    (h1 : 4 ≤ a1 + a4 + a7)
    (h2 : 4 ≤ a2 + a5 + a8)
    (h3 : 4 ≤ a0 + a1 + a2)
    (h4 : 4 ≤ a3 + a4 + a5)
    (h5 : 4 ≤ a6 + a7 + a8)
    (h6 : 4 ≤ a0 + a5 + a7)
    (h7 : 4 ≤ a1 + a3 + a8)
    (h8 : 4 ≤ a2 + a4 + a6)
    (h9 : 4 ≤ a0 + a4 + a8)
    (h10 : 4 ≤ a1 + a5 + a6)
    (h11 : 4 ≤ a2 + a3 + a7)
    : 14 ≤ a0 + a1 + a2 + a3 + a4 + a5 + a6 + a7 + a8 := by
  by_contra! low
  have bitBound (a : Nat) (h : 1 ≤ a) : 1 + (decide (2 ≤ a)).toNat ≤ a := by
    by_cases q : 2 ≤ a <;> simp [q]; omega
  have mina0 : 1 ≤ a0 := by
    have h := Nat.add_le_add (Nat.add_le_add h0 h3) (Nat.add_le_add h6 h9)
    clear h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11
    omega
  have mina1 : 1 ≤ a1 := by
    have h := Nat.add_le_add (Nat.add_le_add h1 h3) (Nat.add_le_add h7 h10)
    clear h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11
    omega
  have mina2 : 1 ≤ a2 := by
    have h := Nat.add_le_add (Nat.add_le_add h2 h3) (Nat.add_le_add h8 h11)
    clear h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11
    omega
  have mina3 : 1 ≤ a3 := by
    have h := Nat.add_le_add (Nat.add_le_add h0 h4) (Nat.add_le_add h7 h11)
    clear h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11
    omega
  have mina4 : 1 ≤ a4 := by
    have h := Nat.add_le_add (Nat.add_le_add h1 h4) (Nat.add_le_add h8 h9)
    clear h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11
    omega
  have mina5 : 1 ≤ a5 := by
    have h := Nat.add_le_add (Nat.add_le_add h2 h4) (Nat.add_le_add h6 h10)
    clear h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11
    omega
  have mina6 : 1 ≤ a6 := by
    have h := Nat.add_le_add (Nat.add_le_add h0 h5) (Nat.add_le_add h8 h10)
    clear h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11
    omega
  have mina7 : 1 ≤ a7 := by
    have h := Nat.add_le_add (Nat.add_le_add h1 h5) (Nat.add_le_add h6 h11)
    clear h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11
    omega
  have mina8 : 1 ≤ a8 := by
    have h := Nat.add_le_add (Nat.add_le_add h2 h5) (Nat.add_le_add h7 h9)
    clear h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11
    omega
  have cover (a b c : Nat) (h : 4 ≤ a+b+c) : (decide (2 ≤ a) || decide (2 ≤ b) || decide (2 ≤ c)) = true := by
    simp; omega
  have five := blocking (decide (2 ≤ a0)) (decide (2 ≤ a1)) (decide (2 ≤ a2)) (decide (2 ≤ a3)) (decide (2 ≤ a4)) (decide (2 ≤ a5)) (decide (2 ≤ a6)) (decide (2 ≤ a7)) (decide (2 ≤ a8))
    (cover _ _ _ h0) (cover _ _ _ h1) (cover _ _ _ h2) (cover _ _ _ h3) (cover _ _ _ h4) (cover _ _ _ h5) (cover _ _ _ h6) (cover _ _ _ h7) (cover _ _ _ h8) (cover _ _ _ h9) (cover _ _ _ h10) (cover _ _ _ h11)
  have ba0 := bitBound a0 mina0
  have ba1 := bitBound a1 mina1
  have ba2 := bitBound a2 mina2
  have ba3 := bitBound a3 mina3
  have ba4 := bitBound a4 mina4
  have ba5 := bitBound a5 mina5
  have ba6 := bitBound a6 mina6
  have ba7 := bitBound a7 mina7
  have ba8 := bitBound a8 mina8
  clear h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 cover bitBound
  omega

private theorem sumSix (f : Fin 6 → Nat) : (∑ i, f i) = f 0+f 1+f 2+f 3+f 4+f 5 := by
  simp [Fin.sum_univ_succ, Nat.add_assoc]

/-- Any nonnegative weighting of the six-torus with at least two on
each line has total weight at least fourteen. -/
theorem torusMin (T : Fin 6 → Fin 6 → Nat)
    (col : ∀ x, 2 ≤ ∑ y, T y x)
    (row : ∀ y, 2 ≤ ∑ x, T y x)
    (minus : ∀ a, 2 ≤ ∑ y, T y (a-y))
    (plus : ∀ a, 2 ≤ ∑ y, T y (a+y)) :
    14 ≤ ∑ y, ∑ x, T y x := by
  let m0 := (T 0 0 + T 0 3 + T 3 0 + T 3 3)
  let m1 := (T 0 1 + T 0 4 + T 3 1 + T 3 4)
  let m2 := (T 0 2 + T 0 5 + T 3 2 + T 3 5)
  let m3 := (T 1 0 + T 1 3 + T 4 0 + T 4 3)
  let m4 := (T 1 1 + T 1 4 + T 4 1 + T 4 4)
  let m5 := (T 1 2 + T 1 5 + T 4 2 + T 4 5)
  let m6 := (T 2 0 + T 2 3 + T 5 0 + T 5 3)
  let m7 := (T 2 1 + T 2 4 + T 5 1 + T 5 4)
  let m8 := (T 2 2 + T 2 5 + T 5 2 + T 5 5)
  have h0 : 4 ≤ m0 + m3 + m6 := by
    calc
      4 ≤ _ := Nat.add_le_add (col 0) (col 3)
      _ = _ := by simp only [sumSix]; dsimp only [m0, m3, m6]; ac_rfl
  have h1 : 4 ≤ m1 + m4 + m7 := by
    calc
      4 ≤ _ := Nat.add_le_add (col 1) (col 4)
      _ = _ := by simp only [sumSix]; dsimp only [m1, m4, m7]; ac_rfl
  have h2 : 4 ≤ m2 + m5 + m8 := by
    calc
      4 ≤ _ := Nat.add_le_add (col 2) (col 5)
      _ = _ := by simp only [sumSix]; dsimp only [m2, m5, m8]; ac_rfl
  have h3 : 4 ≤ m0 + m1 + m2 := by
    calc
      4 ≤ _ := Nat.add_le_add (row 0) (row 3)
      _ = _ := by simp only [sumSix]; dsimp only [m0, m1, m2]; ac_rfl
  have h4 : 4 ≤ m3 + m4 + m5 := by
    calc
      4 ≤ _ := Nat.add_le_add (row 1) (row 4)
      _ = _ := by simp only [sumSix]; dsimp only [m3, m4, m5]; ac_rfl
  have h5 : 4 ≤ m6 + m7 + m8 := by
    calc
      4 ≤ _ := Nat.add_le_add (row 2) (row 5)
      _ = _ := by simp only [sumSix]; dsimp only [m6, m7, m8]; ac_rfl
  have h6 : 4 ≤ m0 + m5 + m7 := by
    calc
      4 ≤ _ := Nat.add_le_add (minus 0) (minus 3)
      _ = _ := by simp only [sumSix]; change (T 0 0 + T 1 5 + T 2 4 + T 3 3 + T 4 2 + T 5 1) + (T 0 3 + T 1 2 + T 2 1 + T 3 0 + T 4 5 + T 5 4) = _; dsimp only [m0, m5, m7]; ac_rfl
  have h7 : 4 ≤ m1 + m3 + m8 := by
    calc
      4 ≤ _ := Nat.add_le_add (minus 1) (minus 4)
      _ = _ := by simp only [sumSix]; change (T 0 1 + T 1 0 + T 2 5 + T 3 4 + T 4 3 + T 5 2) + (T 0 4 + T 1 3 + T 2 2 + T 3 1 + T 4 0 + T 5 5) = _; dsimp only [m1, m3, m8]; ac_rfl
  have h8 : 4 ≤ m2 + m4 + m6 := by
    calc
      4 ≤ _ := Nat.add_le_add (minus 2) (minus 5)
      _ = _ := by simp only [sumSix]; change (T 0 2 + T 1 1 + T 2 0 + T 3 5 + T 4 4 + T 5 3) + (T 0 5 + T 1 4 + T 2 3 + T 3 2 + T 4 1 + T 5 0) = _; dsimp only [m2, m4, m6]; ac_rfl
  have h9 : 4 ≤ m0 + m4 + m8 := by
    calc
      4 ≤ _ := Nat.add_le_add (plus 0) (plus 3)
      _ = _ := by simp only [sumSix]; change (T 0 0 + T 1 1 + T 2 2 + T 3 3 + T 4 4 + T 5 5) + (T 0 3 + T 1 4 + T 2 5 + T 3 0 + T 4 1 + T 5 2) = _; dsimp only [m0, m4, m8]; ac_rfl
  have h10 : 4 ≤ m1 + m5 + m6 := by
    calc
      4 ≤ _ := Nat.add_le_add (plus 1) (plus 4)
      _ = _ := by simp only [sumSix]; change (T 0 1 + T 1 2 + T 2 3 + T 3 4 + T 4 5 + T 5 0) + (T 0 4 + T 1 5 + T 2 0 + T 3 1 + T 4 2 + T 5 3) = _; dsimp only [m1, m5, m6]; ac_rfl
  have h11 : 4 ≤ m2 + m3 + m7 := by
    calc
      4 ≤ _ := Nat.add_le_add (plus 2) (plus 5)
      _ = _ := by simp only [sumSix]; change (T 0 2 + T 1 3 + T 2 4 + T 3 5 + T 4 0 + T 5 1) + (T 0 5 + T 1 0 + T 2 1 + T 3 2 + T 4 3 + T 5 4) = _; dsimp only [m2, m3, m7]; ac_rfl
  calc
    14 ≤ _ := grid m0 m1 m2 m3 m4 m5 m6 m7 m8 h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11
    _ = _ := by simp only [sumSix]; dsimp only [m0, m1, m2, m3, m4, m5, m6, m7, m8]; ac_rfl

end Problems.A2606_12880_02.Defect
