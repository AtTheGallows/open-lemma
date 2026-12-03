import Problems.A2611_02760_03.Statement
import Mathlib.Data.Finset.Powerset

namespace Problems.A2611_02760_03

private abbrev Triple (n : ℕ) := {t : Finset (Fin n) // t.card = 3}

private def degree₃ {n : ℕ} (flags : Triple n → Bool) (v : Fin n) : ℕ :=
  ∑ t : Triple n, if v ∈ t.val ∧ flags t = true then 1 else 0

private def centred {n : ℕ} (b : Fin n → Bool) (i : Fin n) (t : Triple n) : Bool :=
  decide (i ∈ t.val ∧ ∀ j ∈ t.val, j ≠ i → b j = true)

private def HasRepeatedDegree (n : ℕ) : Prop := ∀ flags : Triple n → Bool,
  ¬ Function.Injective (degree₃ flags)

/-- Split the incidence count according to the centre of the star. Each local check
ranges over a single adjacency row and its two distinguished vertices. -/
private def RowCount (n : ℕ) : Prop := ∀ (b : Fin n → Bool) (i v : Fin n), b i = false →
  (∑ t : Triple n, if v ∈ t.val ∧ centred b i t = true then 1 else 0) =
    (if i = v then (∑ j, if b j then 1 else 0).choose 2 else 0) +
    (if b v then (∑ j, if b j then 1 else 0) - 1 else 0)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private lemma small_counts (n : ℕ) (hn : n = 2 ∨ n = 3 ∨ n = 4 ∨ n = 5) :
    RowCount n ∧ HasRepeatedDegree n := by
  rcases hn with rfl | rfl | rfl | rfl <;>
    unfold RowCount HasRepeatedDegree Function.Injective <;> decide

private theorem centre_unique {n : ℕ} {a : Fin n → Fin n → Bool} (h : IsOriented a)
    {t : Triple n} {i j : Fin n} (hi : centred (a i) i t) (hj : centred (a j) j t) : i = j := by
  simp [centred] at hi hj
  by_contra ne
  have hij := hi.2 j hj.1 (Ne.symm ne)
  have hji := hj.2 i hi.1 ne
  simp [h i j hij] at hji

/-- Every triple supports at most one out-star: two centres would give opposite arcs. -/
theorem noSmallHost {n : ℕ} (hn : n = 2 ∨ n = 3 ∨ n = 4 ∨ n = 5)
    (a : Fin n → Fin n → Bool) (ho : IsOriented a) : ¬ Function.Injective (starCount a) := by
  obtain ⟨rows, shadows⟩ := small_counts n hn
  let flags (t : Triple n) := decide (∃ i, centred (a i) i t = true)
  have one (v : Fin n) (t : Triple n) :
      (∑ i, if v ∈ t.val ∧ centred (a i) i t = true then 1 else 0) =
      (if v ∈ t.val ∧ flags t = true then 1 else 0) := by
    by_cases hv : v ∈ t.val
    · by_cases he : ∃ i, centred (a i) i t = true
      · obtain ⟨i, hi⟩ := he
        have unique (j : Fin n) : centred (a j) j t = true ↔ j = i :=
          ⟨fun hj => centre_unique ho hj hi, fun eq => eq ▸ hi⟩
        simp [hv, flags, unique]
      · simp [hv, flags, not_exists.mp he]
    · simp [hv]
  have same : degree₃ flags = starCount a := by
    funext v
    unfold degree₃
    simp_rw [← one]
    rw [Finset.sum_comm]
    have noLoop (i : Fin n) : a i i = false := by
      cases e : a i i with
      | false => rfl
      | true => exact e.symm.trans (ho i i e)
    simp_rw [rows _ _ _ (noLoop _)]
    simp [Finset.sum_add_distrib, starCount, out]
  rw [← same]
  exact shadows flags

end Problems.A2611_02760_03
