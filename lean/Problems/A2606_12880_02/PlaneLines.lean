import Problems.A2606_12880_02.PlaneBound

namespace Problems.A2606_12880_02.Plane
/-- Eight six-cell windows on six consecutive open rows, listed oldest first. -/
def window (e d c b a f : ℕ) : Prop :=
  (∀ x : Fin 6, 2 ≤ bit e x + bit d x + bit c x + bit b x + bit a x + bit f x) ∧
  2 ≤ bit a 4 + bit b 3 + bit c 2 + bit d 1 + bit e 0 + bit f 5 ∧
  2 ≤ bit a 1 + bit b 2 + bit c 3 + bit d 4 + bit e 5 + bit f 0

/-- The ordinary open rectangle. Both reading orders enumerate physical
segments of the same rectangle. Rows use the low six bits without wrap. -/
def openRectangle (R : Fin 15 → Fin 64) : Prop :=
  (∀ i, 2 ≤ weight (R i)) ∧ ∀ back : Bool, ∀ t : Fin 10,
    let r := readRows R back
    window (r t) (r (t+1 : ℕ)) (r (t+2 : ℕ)) (r (t+3 : ℕ)) (r (t+4 : ℕ)) (r (t+5 : ℕ))

private lemma align {a b c d e f : ℕ} (small : ∀ v ∈ [a,b,c,d,e], v < 64)
    (ok : window e d c b a f) (rest : List ℕ) :
    f &&& need (a::b::c::d::e::rest) = need (a::b::c::d::e::rest) := by
  let A := a ||| b
  let B := A ||| c
  let C := B ||| d
  let hits := (a &&& b) ||| (A &&& c) ||| (B &&& d) ||| (C &&& e)
  let right := bit a 4 + bit b 3 + bit c 2 + bit d 1 + bit e 0
  let left := bit a 1 + bit b 2 + bit c 3 + bit d 4 + bit e 5
  have table : ∀ a b c d e f : Bool,
      2 ≤ e.toNat + d.toNat + c.toNat + b.toNat + a.toNat + f.toNat →
      (a || b || c || d || e) = true ∧
      (f && !(a && b || (a || b) && c || (a || b || c) && d || (a || b || c || d) && e)) =
       !(a && b || (a || b) && c || (a || b || c) && d || (a || b || c || d) && e) := by decide
  have scalar (x : Fin 6) := table _ _ _ _ _ _ (ok.1 x)
  have lowbits : ∀ x : Fin 6, (63:ℕ).testBit x = true := by decide
  have highbits (x : ℕ) (hx : 6 ≤ x) (v : ℕ) (hv : v < 64) : v.testBit x = false := by
    apply Nat.testBit_lt_two_pow
    exact lt_of_lt_of_le hv (show 2^6 ≤ 2^x from Nat.pow_le_pow_right (by decide) hx)
  have allhit : C ||| e = 63 := by
    apply Nat.eq_of_testBit_eq
    intro x
    simp only [C,B,A,Nat.testBit_or]
    by_cases hx : x < 6
    · exact (scalar ⟨x,hx⟩).1.trans (lowbits ⟨x,hx⟩).symm
    · simp [highbits x (by omega) a (small a (by simp)),
        highbits x (by omega) b (small b (by simp)), highbits x (by omega) c (small c (by simp)),
        highbits x (by omega) d (small d (by simp)), highbits x (by omega) e (small e (by simp)),
        highbits x (by omega) 63 (by decide)]
  have boolbound (x : ℕ) : bit f x ≤ 1 := by unfold bit; cases (f.testBit x) <;> decide
  have hr := ok.2.1
  have hl := ok.2.2
  change 2 ≤ right + bit f 5 at hr
  change 2 ≤ left + bit f 0 at hl
  have rne : right ≠ 0 := by have := boolbound 5; omega
  have lne : left ≠ 0 := by have := boolbound 0; omega
  have hmask : f &&& (63 ^^^ hits) = (63 ^^^ hits) := by
    apply Nat.eq_of_testBit_eq
    intro x
    simp only [Nat.testBit_and,Nat.testBit_xor,hits,A,B,C,Nat.testBit_or]
    by_cases hx : x < 6
    · simpa [lowbits ⟨x,hx⟩] using (scalar ⟨x,hx⟩).2
    · have hi := highbits x (by omega)
      simp [hi a (small a (by simp)), hi b (small b (by simp)), hi c (small c (by simp)),
        hi d (small d (by simp)), hi e (small e (by simp)),hi 63 (by decide)]
  have single (n x : ℕ) (hf : f.testBit x = true) (h : n = 2^x) : f &&& n = n := by
    subst n
    apply Nat.eq_of_testBit_eq
    intro j
    by_cases eq : x=j <;> simp_all [Nat.testBit_and,Nat.testBit_two_pow]
  have rb : f &&& (if right = 1 then 32 else 0) = (if right = 1 then 32 else 0) := by
    split_ifs with hr1
    · apply single _ 5 _ (by decide)
      cases eq : f.testBit 5 <;> simp_all [bit]
    · simp
  have lb : f &&& (if left = 1 then 1 else 0) = (if left = 1 then 1 else 0) := by
    split_ifs with hl1
    · apply single _ 0 _ (by decide)
      cases eq : f.testBit 0 <;> simp_all [bit]
    · simp
  have val (x y : ℕ) : f &&& (x ||| y) = (f &&& x) ||| (f &&& y) := by
    apply Nat.eq_of_testBit_eq
    intro i; simp only [Nat.testBit_and,Nat.testBit_or]; cases f.testBit i <;> simp
  have expected : need (a::b::c::d::e::rest) = (63 ^^^ hits) |||
      (if right = 1 then 32 else 0) ||| (if left = 1 then 1 else 0) := by
    change (if (C ||| e != 63 || right == 0 || left == 0) then 64 else _) = _
    simp only [allhit, show (63 != (63:ℕ)) = false by decide, Bool.false_or, beq_eq_false_iff_ne.mpr rne, beq_eq_false_iff_ne.mpr lne, Bool.false_eq_true, ite_false, beq_iff_eq]; rfl
  rw [expected, val, val, hmask,rb,lb]


theorem directAdmissible (R : Fin 15 → Fin 64) (ok : openRectangle R) : admissible R := by
  refine ⟨ok.1, ?_⟩
  intro back
  let r := readRows R back
  have small (j : ℕ) : r j < 64 := (R _).isLt
  constructor
  · intro x
    have h := (ok.2 back 0).1 x
    change 2 ≤ 0 + bit (r 0) x + bit (r 1) x + bit (r 2) x +
      bit (r 3) x + bit (r 4) x + bit (r 5) x
    simp only [Nat.zero_add]
    exact h
  · intro j hj
    change r j &&& need (past r j) = need (past r j)
    by_cases early : j < 5
    · have : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 := by omega
      rcases this with rfl|rfl|rfl|rfl|rfl <;> simp [past,need]
    · obtain ⟨t,rfl⟩ : ∃ t, j=t+5 := ⟨j-5,by omega⟩
      apply align
      · intro v hv
        simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
        rcases hv with rfl|rfl|rfl|rfl|rfl <;> apply small
      · exact ok.2 back ⟨t,by omega⟩

/-- An ordinary rectangular configuration attaining the local bound. -/
def bandWitness (i : Fin 15) : Fin 64 :=
  ![36,34,24,3,24,5,38,40,18,13,17,12,34,34,48] i

theorem bandAttained : openRectangle bandWitness ∧
    (∑ i, weight (bandWitness i)) = 32 := by
  unfold openRectangle window
  decide

end Problems.A2606_12880_02.Plane
