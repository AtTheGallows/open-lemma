import Layers
namespace KuCube

private instance {d : Nat} (p q : Word d) : Decidable (restricts p q) := by
  unfold restricts; infer_instance

private theorem obstruction :
    ∀ u : Word 3, support u = {0} →
    ∀ v : Word 3, support v = {1} →
    ∀ p : Word 3, support p = {0,1} →
    ∀ q : Word 3, support q = Finset.univ →
      restricts u p ∨ restricts u q ∨ restricts v p ∨ restricts v q ∨ restricts p q := by
  decide +kernel

theorem threeUpper (S : Finset (Word 3)) (ok : admissible S) : S.card ≤ 6 := by
  by_contra! big
  have diff := (classification S).1 ok
  have inj : Set.InjOn (@support 3) (↑S : Set (Word 3)) := by
    intro p hp q hq e
    by_contra ne
    exact (diff p hp q hq ne).1 e
  let nonempty : Finset (Finset (Fin 3)) := Finset.univ.erase ∅
  have sub : S.image support ⊆ nonempty := by
    intro a ha
    obtain ⟨p,hp,rfl⟩ := Finset.mem_image.mp ha
    apply Finset.mem_erase.mpr
    refine ⟨?_,Finset.mem_univ _⟩
    intro empty
    obtain ⟨q,hq,ne⟩ := Finset.exists_mem_ne (by omega : 1 < S.card) p
    apply (diff p hp q hq ne.symm).2
    intro i
    have z : i ∉ support p := by simp [empty]
    exact Or.inl (by simpa [support] using z)
  have eq := Finset.eq_of_subset_of_card_le sub (show nonempty.card ≤ (S.image support).card by
    rw [Finset.card_image_of_injOn inj]
    have seven : nonempty.card = 7 := by decide
    omega)
  have get (a : Finset (Fin 3)) (ine : a ≠ ∅) : ∃ p ∈ S, support p = a := by
    apply Finset.mem_image.mp
    rw [eq]
    exact Finset.mem_erase.mpr ⟨ine, Finset.mem_univ _⟩
  obtain ⟨u,hu,su⟩ := get {0} (by decide)
  obtain ⟨v,hv,sv⟩ := get {1} (by decide)
  obtain ⟨p,hp,sp⟩ := get {0,1} (by decide)
  obtain ⟨q,hq,sq⟩ := get Finset.univ (by decide)
  have no {a b : Word 3} (ha : a ∈ S) (hb : b ∈ S) (ne : support a ≠ support b) :=
    (diff a ha b hb (fun e => ne (congrArg support e))).2
  have nup := no hu hp (by rw [su,sp]; decide)
  have nuq := no hu hq (by rw [su,sq]; decide)
  have nvp := no hv hp (by rw [sv,sp]; decide)
  have nvq := no hv hq (by rw [sv,sq]; decide)
  have npq := no hp hq (by rw [sp,sq]; decide)
  rcases obstruction u su v sv p sp q sq with a | a | a | a | a <;> contradiction

/-- The sharp occupied density on the ordinary 27-point cube is 6/27 = 2/9. -/
theorem threeExact :
    (∀ S : Finset (Word 3), admissible S → S.card ≤ 6) ∧
      ∃ S : Finset (Word 3), admissible S ∧ S.card = 6 := by
  obtain ⟨S,ok,h⟩ := layerConstruction 3 1
  exact ⟨threeUpper,S,ok,h.trans (by decide)⟩

end KuCube
