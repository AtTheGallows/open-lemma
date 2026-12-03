import Problems.A2606_12880_02.PlaneSearch
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.FinCases

namespace Problems.A2606_12880_02.Plane

def bit (m x : Nat) := (m.testBit x).toNat
def weight (m : Nat) := ∑ x : Fin 6, bit m x

private lemma lookup : ∀ r : Fin 64, (weight r = 2 ↔ r.val ∈ light) ∧
    (weight r = 3 ↔ r.val ∈ heavy) := by decide

def past (r : ℕ → ℕ) : ℕ → List ℕ
  | 0 => []
  | j+1 => r j :: past r j

private def memory (r : ℕ → ℕ) : ℕ → ℕ × ℕ
  | 0 => (0,0)
  | j+1 => let (a,b) := memory r j
           (a ||| r j, b ||| (a &&& r j))

private def count (r : ℕ → ℕ) (x : ℕ) : ℕ → ℕ
  | 0 => 0
  | j+1 => count r x j + bit (r j) x

private lemma seenBits (r : ℕ → ℕ) (x j : ℕ) :
    (((memory r j).1.testBit x = true) → 1 ≤ count r x j) ∧
    (((memory r j).2.testBit x = true) → 2 ≤ count r x j) := by
  induction j with
  | zero => simp [memory]
  | succ j ih =>
    simp only [memory,count,Nat.testBit_or,Nat.testBit_and, Bool.or_eq_true,
      Bool.and_eq_true, bit]
    constructor
    · rintro (a|b)
      · have := ih.1 a; omega
      · simp [b]
    · rintro (a|⟨b,c⟩)
      · have := ih.2 a; omega
      · have := ih.1 b; simp [c]; omega

private lemma count_mono (r : ℕ → ℕ) (x : Nat) : Monotone (count r x) :=
  monotone_nat_of_le_succ fun _ => Nat.le_add_right _ _

private lemma noTriple (r : ℕ → ℕ) (bound : ∀ j < 15, r j < 64)
    (cap : ∀ x : Fin 6, count r x 6 ≤ 2) (j : ℕ) (hj : j < 6) :
    r j &&& (memory r j).2 = 0 := by
  apply Nat.eq_of_testBit_eq
  intro x
  simp only [Nat.testBit_and, Nat.zero_testBit]
  by_cases h : (r j).testBit x
  · simp only [h, Bool.true_and]
    by_contra hn
    have two := (seenBits r x j).2 (by simpa using hn)
    by_cases hx : x < 6
    · have big := count_mono r x (show j+1 ≤ 6 by omega)
      have small := cap ⟨x,hx⟩
      change count r x j + bit (r j) x ≤ count r x 6 at big
      simp only [bit,h,Bool.toNat_true] at big
      change count r x 6 ≤ 2 at small
      omega
    · have pow : 64 ≤ 2^x := by calc
            64 = 2^6 := by decide
            _ ≤ _ := Nat.pow_le_pow_right (by decide) (by omega)
      have := Nat.testBit_lt_two_pow (lt_of_lt_of_le (bound j (by omega)) pow)
      simp_all
  · simp_all

private theorem complete (r : ℕ → ℕ) (p : ℕ)
    (early : 7 ≤ p)
    (choices : ∀ j < 15, r j ∈ light ∨ (j = p ∧ r j ∈ heavy))
    (fit : ∀ j < 15, r j &&& need (past r j) = need (past r j))
    (clean : ∀ j < 6, r j &&& (memory r j).2 = 0) :
    walk 0 0 [] true 15 = true := by
  suffices go : ∀ n j, n+j=15 → ∀ b : Bool, (j ≤ p → b=true) →
      walk (memory r j).1 (memory r j).2 (past r j) b n = true from
    go 15 0 rfl true (fun _ => rfl)
  intro n
  induction n with
  | zero => intros; rfl
  | succ n ih =>
    intro j eq b hb
    have hj : j < 15 := by omega
    have ok : ((r j &&& need (past r j) == need (past r j)) &&
      (decide (n < 9) || (r j &&& (memory r j).2 == 0))) = true := by
      by_cases hn : n < 9
      · simp [fit j hj, hn]
      · simp [fit j hj, clean j (by omega)]
    have small : r j < 64 := by
      rcases choices j hj with a | ⟨_,a⟩
      · exact (show ∀ m ∈ light, m < 64 from by simp [light]) _ a
      · exact (show ∀ m ∈ heavy, m < 64 from by simp [heavy]) _ a
    have skip : need (past r j) ≠ 64 := by
      intro bad
      have h := fit j hj
      rw [bad] at h
      have le : r j &&& 64 ≤ r j := Nat.and_le_left
      omega
    simp only [walk, beq_eq_false_iff_ne.mpr skip, Bool.false_eq_true, ite_false,
      Bool.or_eq_true]
    rcases choices j hj with a | ⟨e,a⟩
    · left
      exact List.any_eq_true.mpr ⟨r j,a,Bool.and_eq_true_iff.mpr ⟨ok,
        ih (j+1) (by omega) b (fun h => hb (by omega))⟩⟩
    · right
      have he := hb (by omega)
      simp only [he,Bool.true_and,show decide (n < 8) = true from by simp; omega]
      exact List.any_eq_true.mpr ⟨r j,a,Bool.and_eq_true_iff.mpr ⟨ok,
        ih (j+1) (by omega) false (fun h => by omega)⟩⟩

/-- Natural-index lookup in either vertical reading order. Coordinates evaluated
by the band test always lie in the indicated fifteen rows. -/
def readRows (R : Fin 15 → Fin 64) (back : Bool) (j : ℕ) : ℕ :=
  (R ⟨if back then 14 - j%15 else j%15, by split <;> omega⟩).val

/-- Open sides, with no horizontal or vertical wrap. Each row has at least two holes.
The latter tests require at least two per window, including the two full
diagonals of each 6 by 6 subboard. Reading upwards repeats the same lines. -/
def admissible (R : Fin 15 → Fin 64) : Prop :=
  (∀ i, 2 ≤ weight (R i)) ∧ ∀ back : Bool,
    let r := readRows R back
    (∀ x : Fin 6, 2 ≤ count r x 6) ∧
    (∀ j < 15, r j &&& need (past r j) = need (past r j))

private lemma firstCap (r : ℕ → ℕ) (lightSix : ∀ i : Fin 6, weight (r i) = 2)
    (vertical : ∀ x : Fin 6, 2 ≤ count r x 6) : ∀ x : Fin 6, count r x 6 ≤ 2 := by
  have swap : (∑ x : Fin 6, count r x 6) = ∑ i : Fin 6, weight (r i) := by
    unfold weight
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro x _
    simp [count, Fin.sum_univ_succ, Nat.add_comm, Nat.add_left_comm, Nat.add_assoc]
  have same : (∑ x : Fin 6, (2:ℕ)) = ∑ x : Fin 6, count r x 6 := by
    rw [swap]; simp [lightSix]
  have h := (Finset.sum_eq_sum_iff_of_le (fun x (_ : x ∈ (Finset.univ : Finset (Fin 6))) => vertical x)).mp same
  intro x
  exact (h x (by simp)).ge

private lemma exceptional (w : Fin 15 → ℕ) (lo : ∀ y, 2 ≤ w y)
    (total : (∑ y, w y) ≤ 31) :
    ∃ q, (∀ y, w y ≤ 3) ∧ ∀ y, y ≠ q → w y = 2 := by
  let e (y : Fin 15) := w y - 2
  have de (y) : e y + 2 = w y := Nat.sub_add_cancel (lo y)
  have h : (∑ y, e y) ≤ 1 := by
    have hsum : (∑ y : Fin 15, (e y + 2)) = ∑ y, w y := by simp_rw [de]
    rw [Finset.sum_add_distrib] at hsum
    simp at hsum
    omega
  have one (y : Fin 15) : e y ≤ 1 :=
    le_trans (Finset.single_le_sum (f := e) (fun _ _ => Nat.zero_le _) (Finset.mem_univ y)) h
  have up (y) : w y ≤ 3 := by have := one y; have := de y; omega
  by_cases ex : ∃ q, e q = 1
  · obtain ⟨q,hq⟩ := ex
    refine ⟨q,up,?_⟩
    intro y hy
    have hp := Finset.sum_le_sum_of_subset (f := e) (Finset.subset_univ ({y,q} : Finset (Fin 15)))
    simp [hy,hq] at hp
    have := de y
    omega
  · refine ⟨0,up,?_⟩
    intro y _
    have := one y; have := de y
    have hn : e y ≠ 1 := fun eq => ex ⟨y,eq⟩
    omega

theorem planeBound_of_search (closed : walk 0 0 [] true 15 = false)
    (R : Fin 15 → Fin 64) (ok : admissible R) :
    32 ≤ ∑ i, weight (R i) := by
  by_contra! low
  obtain ⟨q,up,other⟩ := exceptional (fun i => weight (R i)) ok.1 (by omega)
  let back := decide (q.val < 7)
  let p := if back then 14-q.val else q.val
  let r := readRows R back
  have rp : 7 ≤ p := by dsimp [p,back]; split <;> simp_all <;> omega
  have bound (j : ℕ) : r j < 64 := (R _).isLt
  have vals (j : ℕ) (hj : j < 15) : weight (r j) = 2 ∨
      (j = p ∧ weight (r j) = 3) := by
    let i : Fin 15 := ⟨if back then 14 - j%15 else j%15, by split <;> omega⟩
    change weight (R i) = 2 ∨ _
    by_cases he : i = q
    · have e : j = p := by
        have := congrArg Fin.val he
        dsimp only [i, p] at this ⊢
        by_cases hb : back = true <;> simp [hb, Nat.mod_eq_of_lt hj] at this ⊢ <;> omega
      have hl := ok.1 i; have hu := up i
      change weight (R i) = 2 ∨ (j = p ∧ weight (R i) = 3)
      omega
    · exact Or.inl (other i he)
  have allowed (j : ℕ) (hj : j < 15) : r j ∈ light ∨ (j=p ∧ r j ∈ heavy) := by
    have h := lookup ⟨r j,bound j⟩
    rcases vals j hj with a | ⟨b,c⟩
    · exact Or.inl (h.1.mp a)
    · exact Or.inr ⟨b,h.2.mp c⟩
  have first (i : Fin 6) : weight (r i) = 2 := by
    rcases vals i (by omega) with a | ⟨b,_⟩ <;> omega
  have cap := firstCap r first (ok.2 back).1
  have found := complete r p rp allowed (ok.2 back).2 (noTriple r (fun j _ => bound j) cap)
  simp [closed] at found

end Problems.A2606_12880_02.Plane
