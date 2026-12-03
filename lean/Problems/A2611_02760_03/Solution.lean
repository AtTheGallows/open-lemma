import Problems.A2611_02760_03.Statement

namespace Problems.A2611_02760_03

def extend {m : ℕ} (a : Fin (m+2) → Fin (m+2) → Bool) :
    Fin (m+3) → Fin (m+3) → Bool :=
  Fin.cases (Fin.cases false (fun j => decide (j ≠ 0)))
    (fun i => Fin.cases false (a i))

private lemma oriented_extend {m : ℕ} {a : Fin (m+2) → Fin (m+2) → Bool}
    (h : IsOriented a) : IsOriented (extend a) := by
  intro i j
  cases i using Fin.cases <;> cases j using Fin.cases <;> simp [extend]
  exact h _ _

private lemma out_extend_zero {m : ℕ} (a : Fin (m+2) → Fin (m+2) → Bool) :
    out (extend a) 0 = m+1 := by
  rw [out, Fin.sum_univ_succ]
  simp only [extend, Fin.cases_zero, Fin.cases_succ, Bool.false_eq_true, ite_false, Nat.zero_add]
  rw [Fin.sum_univ_succ]
  simp

private lemma out_extend_succ {m : ℕ} (a : Fin (m+2) → Fin (m+2) → Bool) (v : Fin (m+2)) :
    out (extend a) v.succ = out a v := by
  rw [out, Fin.sum_univ_succ]
  simp [extend, out]

private lemma count_extend_zero {m : ℕ} (a : Fin (m+2) → Fin (m+2) → Bool) :
    starCount (extend a) 0 = (m+1).choose 2 := by
  rw [starCount, out_extend_zero, Fin.sum_univ_succ]
  simp [extend]

private lemma count_extend_succ {m : ℕ} (a : Fin (m+2) → Fin (m+2) → Bool) (v : Fin (m+2)) :
    starCount (extend a) v.succ = starCount a v + (if v = 0 then 0 else m) := by
  rw [starCount, out_extend_succ, Fin.sum_univ_succ, out_extend_zero, starCount]
  simp only [extend, Fin.cases_zero, Fin.cases_succ, decide_eq_true_eq, out_extend_succ,
    Nat.add_one_sub_one]
  split <;> simp_all [Nat.add_comm, Nat.add_left_comm]

private def Good (m : ℕ) (a : Fin (m+2) → Fin (m+2) → Bool) : Prop :=
  IsOriented a ∧ starCount a 0 = m.choose 2 ∧ Function.Injective (starCount a) ∧
  ∀ v, m.choose 2 < starCount a v + m

private lemma good_extend {m : ℕ} (hm : 0 < m) {a : Fin (m+2) → Fin (m+2) → Bool}
    (h : Good m a) : Good (m+1) (extend a) := by
  obtain ⟨ho, h0, hi, hlo⟩ := h
  have step : (m+1).choose 2 = m + m.choose 2 := by
    rw [Nat.choose_succ_succ' m 1, Nat.choose_one_right]
  have miss (v : Fin (m+2)) : starCount (extend a) v.succ ≠ starCount (extend a) 0 := by
    rw [count_extend_zero, count_extend_succ, step]
    by_cases hv : v = 0
    · simp [hv, h0, hm.ne']
    · simp only [ite_eq_right hv]
      intro he
      have := hi (show starCount a v = starCount a 0 by omega)
      exact hv this
  refine ⟨oriented_extend ho, count_extend_zero a, ?_, ?_⟩
  · intro x y eq
    cases x using Fin.cases with
    | zero =>
      cases y using Fin.cases with
      | zero => rfl
      | succ v => exact False.elim (miss v eq.symm)
    | succ v =>
      cases y using Fin.cases with
      | zero => exact False.elim (miss v eq)
      | succ w =>
        rw [count_extend_succ, count_extend_succ] at eq
        by_cases hv : v = 0 <;> by_cases hw : w = 0
        · simp [hv, hw]
        · simp only [hv, ite_eq_left, Nat.add_zero, ite_eq_right hw, h0] at eq
          have := hlo w
          omega
        · simp only [hw, ite_eq_left, Nat.add_zero, ite_eq_right hv, h0] at eq
          have := hlo v
          omega
        · simp only [ite_eq_right hv, ite_eq_right hw] at eq
          exact congrArg Fin.succ (hi (by omega))
  · intro v
    cases v using Fin.cases with
    | zero => rw [count_extend_zero]; omega
    | succ v =>
      rw [count_extend_succ, step]
      by_cases hv : v = 0
      · simp [hv, h0]; omega
      · simp only [ite_eq_right hv]
        have := hlo v
        omega

private def seed (i j : Fin 8) : Bool :=
  (([252, 236, 152, 240, 192, 192, 128, 0] : List ℕ).getD i 0).testBit j

private lemma seed_good : Good 6 seed := by
  unfold Good IsOriented Function.Injective
  decide

/-- There is an out-two-star irregular oriented graph of every order at least eight. -/
theorem solution (n : ℕ) (h : 8 ≤ n) :
    ∃ a : Fin n → Fin n → Bool, IsOriented a ∧ Function.Injective (starCount a) := by
  obtain ⟨k,rfl⟩ : ∃ k, n = k+6+2 := ⟨n-8, by omega⟩
  suffices g : ∃ a, Good (k+6) a by
    rcases g with ⟨a, ho, _, hi, _⟩
    exact ⟨a,ho,hi⟩
  induction k with
  | zero => exact ⟨seed, seed_good⟩
  | succ k ih =>
    obtain ⟨a, ha⟩ := ih (by omega)
    exact ⟨extend a, good_extend (by omega) ha⟩

end Problems.A2611_02760_03
