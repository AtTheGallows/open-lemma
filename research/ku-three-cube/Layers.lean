import Cube

namespace KuCube

/-- Choose extreme coordinates A. Mark exactly 2t−|A| of them with value 2
and mark all the other extreme coordinates with value 0. -/
def layers (d t : Nat) : Finset (Finset (Fin d)) :=
  Finset.univ.filter (fun A => t ≤ A.card ∧ A.card ≤ 2*t)

private noncomputable def positiveSet {d : Nat} (t : Nat) (A : Finset (Fin d)) :=
  if h : 2*t-A.card ≤ A.card then (Finset.exists_subset_card_eq h).choose else ∅

private theorem positiveSpec {d t : Nat} {A : Finset (Fin d)} (ok : A ∈ layers d t) :
    positiveSet t A ⊆ A ∧ (positiveSet t A).card = 2*t-A.card := by
  obtain ⟨lo,hi⟩ := (Finset.mem_filter.mp ok).2
  have h : 2*t-A.card ≤ A.card := by omega
  simpa [positiveSet, h] using (Finset.exists_subset_card_eq h).choose_spec

private noncomputable def word {d : Nat} (t : Nat) (A : Finset (Fin d)) : Word d :=
  fun i => if i ∈ positiveSet t A then 2 else if i ∈ A then 0 else 1

private theorem supportWord {d t : Nat} {A : Finset (Fin d)} (ok : A ∈ layers d t) :
    support (word t A) = A := by
  ext i
  simp only [support, plus, Finset.mem_filter, Finset.mem_univ, true_and]
  by_cases h : i ∈ positiveSet t A
  · simp [word, support, h, (positiveSpec ok).1 h]
  · by_cases q : i ∈ A <;> simp [support, word, h, q]

private theorem plusWord {d t : Nat} {A : Finset (Fin d)} :
    plus (word t A) = positiveSet t A := by
  ext i
  simp only [support, plus, Finset.mem_filter, Finset.mem_univ, true_and]
  by_cases h : i ∈ positiveSet t A <;> by_cases q : i ∈ A <;> simp [word, plus, h, q]

private theorem monotoneSets {d : Nat} {p q : Word d} (r : restricts p q) :
    support p ⊆ support q ∧ plus p ⊆ plus q := by
  constructor
  · intro i hi; simp only [support, Finset.mem_filter, Finset.mem_univ, true_and] at *
    rcases r i with h | h
    · exact False.elim (hi h)
    · exact h ▸ hi
  · intro i hi; simp only [plus, Finset.mem_filter, Finset.mem_univ, true_and] at *
    rcases r i with h | h <;> omega

/-- A family with one occupied site for every support of size t through 2t. -/
theorem layerConstruction (d t : Nat) : ∃ S : Finset (Word d),
    admissible S ∧ S.card = (layers d t).card := by
  let S := (layers d t).image (word t)
  have inj : Set.InjOn (word t) (↑(layers d t) : Set (Finset (Fin d))) := by
    intro A hA B hB eq
    simpa [supportWord hA, supportWord hB] using congrArg support eq
  refine ⟨S, (classification S).2 ?_, Finset.card_image_of_injOn inj⟩
  intro p hp q hq ne
  obtain ⟨A,hA,rfl⟩ := Finset.mem_image.mp hp
  obtain ⟨B,hB,rfl⟩ := Finset.mem_image.mp hq
  have diff : A ≠ B := fun e => ne (congrArg (word t) e)
  refine ⟨by simpa only [supportWord hA, supportWord hB] using diff, ?_⟩
  intro r
  obtain ⟨a,b⟩ := monotoneSets r
  rw [supportWord hA, supportWord hB] at a
  simp only [plusWord] at b
  have weight := Finset.card_le_card b
  rw [(positiveSpec hA).2,(positiveSpec hB).2] at weight
  have ha := (Finset.mem_filter.mp hA).2.2
  have hb := (Finset.mem_filter.mp hB).2.2
  exact diff (Finset.eq_of_subset_of_card_le a (by omega))

end KuCube
