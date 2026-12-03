import Problems.Aoeis_A211898_01.Statement
import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum

namespace Problems.Aoeis_A211898_01

private def weight (k : ℕ) : ℤ := (base k / 3) ^ k

/-- Integer recurrence for the normalised Taylor coefficients. -/
private def normal : ℕ → ℤ
  | 0 => 1
  | n + 1 =>
    ∑ k : Fin (n + 1),
      (n.descFactorial k.val : ℤ) * weight (k.val + 1) * normal (n - k.val)
termination_by n => n

private lemma weight_eq (k : ℕ) :
    (base k : ℚ) ^ k = 3 ^ k * (weight k : ℚ) := by
  have h : (3 : ℤ) ∣ base k := by
    simpa [base] using sub_dvd_pow_sub_pow (2 : ℤ) (-1) k
  have e : (3 : ℤ) * (base k / 3) = base k := Int.mul_ediv_cancel' h
  have e' : (3 : ℚ) * ((base k / 3 : ℤ) : ℚ) = (base k : ℚ) := by exact_mod_cast e
  unfold weight
  push_cast
  rw [← mul_pow, e']

private lemma scale (n : ℕ) :
    (n.factorial : ℚ) * coefficient n = 3 ^ n * (normal n : ℚ) := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    cases n with
    | zero => simp [coefficient, normal]
    | succ n =>
      rw [coefficient, normal, Nat.factorial_succ]
      push_cast
      have hn : (n : ℚ) + 1 ≠ 0 := by positivity
      rw [show ((n : ℚ) + 1) * n.factorial * ((∑ i : Fin (n + 1),
        (base (i.val + 1) : ℚ) ^ (i.val + 1) * coefficient (n - i.val)) / (n + 1)) =
          n.factorial * (∑ i : Fin (n + 1),
        (base (i.val + 1) : ℚ) ^ (i.val + 1) * coefficient (n - i.val)) by field_simp]
      rw [Finset.mul_sum, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      have hi : i.val ≤ n := by omega
      have hf : ((n - i.val).factorial : ℚ) * n.descFactorial i.val = n.factorial := by
        exact_mod_cast Nat.factorial_mul_descFactorial hi
      have hp : (3 : ℚ) ^ (i.val + 1) * 3 ^ (n - i.val) = 3 ^ (n + 1) := by
        rw [← pow_add]
        congr 1
        omega
      rw [← hf, weight_eq, ← hp]
      linear_combination (n.descFactorial i.val : ℚ) * 3 ^ (i.val + 1) * weight (i.val + 1) *
        (ih (n - i.val) (by omega))

/-- In characteristic three only the terms with indices zero and one survive. -/
private lemma normal_rec (n : ℕ) :
    ((normal (n + 2) : ℤ) : ZMod 3) =
    (normal (n + 1) : ℤ) + (n + 1 : ℕ) * (normal n : ℤ) := by
  rw [normal, Int.cast_sum, Finset.sum_fin_eq_sum_range]
  rw [Finset.sum_range_succ', Finset.sum_range_succ']
  simp only [Nat.zero_add, Nat.descFactorial_zero, Nat.descFactorial_one,
    Nat.sub_zero, Nat.add_one_sub_one, Int.cast_mul, Int.cast_natCast, Nat.cast_one, one_mul]
  have w1 : weight 1 = 1 := by decide
  have w2 : weight 2 = 1 := by decide
  rw [w1, w2]
  have tail : ∀ j : ℕ, ((n+1).descFactorial (j+1+1) : ZMod 3) *
      (weight (j+1+1+1) : ZMod 3) = 0 := by
    intro j
    cases j with
    | zero =>
      have hw : weight 3 = 27 := by decide
      rw [hw]
      change _ * (27 : ZMod 3) = 0
      rw [show (27 : ZMod 3) = 0 by decide, mul_zero]
    | succ j =>
      have h1 : 3 ∣ (j+1+1+1).factorial := Nat.dvd_factorial (by decide) (by omega)
      have h2 := h1.trans (Nat.factorial_dvd_descFactorial (n+1) (j+1+1+1))
      rcases h2 with ⟨t, ht⟩
      rw [ht]
      push_cast
      rw [show (3 : ZMod 3) = 0 by decide, zero_mul, zero_mul]
  simp only [tail, zero_mul]
  simp [add_comm]

private lemma pattern (j : ℕ) :
    (normal (3*j) : ZMod 3) = 1 ∧ (normal (3*j+1) : ZMod 3) = 1 ∧
    (normal (3*j+2) : ZMod 3) = 2 := by
  induction j with
  | zero =>
    norm_num [normal, weight, base, Fin.sum_univ_succ, Nat.descFactorial_succ]
  | succ j ih =>
    obtain ⟨h0,h1,h2⟩ := ih
    have ha := normal_rec (3*j+1)
    have hb := normal_rec (3*j+2)
    have hc := normal_rec (3*j+3)
    push_cast at ha hb hc
    have ea : (normal (3*j+3) : ZMod 3) = 1 := by
      change (normal (3*j+3) : ZMod 3) = _ at ha
      rw [h2,h1] at ha
      rw [show (3 : ZMod 3) = 0 by decide] at ha
      simp only [zero_mul, zero_add] at ha
      exact ha.trans (by decide)
    have eb : (normal (3*j+4) : ZMod 3) = 1 := by
      change (normal (3*j+4) : ZMod 3) = _ at hb
      rw [ea,h2] at hb
      rw [show (3 : ZMod 3) = 0 by decide] at hb
      simp only [zero_mul, zero_add] at hb
      exact hb.trans (by decide)
    have ec : (normal (3*j+5) : ZMod 3) = 2 := by
      change (normal (3*j+5) : ZMod 3) = _ at hc
      rw [eb,ea] at hc
      rw [show (3 : ZMod 3) = 0 by decide] at hc
      simp only [zero_mul, zero_add] at hc
      exact hc.trans (by decide)
    simpa [Nat.mul_succ, Nat.add_assoc] using And.intro ea (And.intro eb ec)

theorem solution : statement := by
  intro n
  refine ⟨normal n, ?_, ?_⟩
  · intro hd
    obtain ⟨q,hq⟩ := hd
    have hz : (normal n : ZMod 3) = 0 := by
      rw [hq]
      push_cast
      rw [show (3 : ZMod 3) = 0 by decide, zero_mul]
    obtain ⟨h0,h1,h2⟩ := pattern (n/3)
    have cases3 : n % 3 = 0 ∨ n % 3 = 1 ∨ n % 3 = 2 := by omega
    rcases cases3 with hr | hr | hr
    · rw [show n = 3 * (n/3) by omega, h0] at hz
      exact one_ne_zero hz
    · rw [show n = 3 * (n/3) + 1 by omega, h1] at hz
      exact one_ne_zero hz
    · rw [show n = 3 * (n/3) + 2 by omega, h2] at hz
      exact (by decide : (2 : ZMod 3) ≠ 0) hz
  · exact (div_eq_iff (by positivity)).2 (by rw [scale, mul_comm])

end Problems.Aoeis_A211898_01
