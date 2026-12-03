import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Powerset
import Mathlib.Tactic.FinCases

namespace KuCube
abbrev Word (d : Nat) := Fin d → Fin 3

/-- The middle symbol is 1. A varying ordinary coordinate traverses 0,1,2 or 2,1,0. -/
abbrev straight (a b c : Fin 3) : Prop :=
  (a=b ∧ b=c) ∨ (a=0 ∧ b=1 ∧ c=2) ∨ (a=2 ∧ b=1 ∧ c=0)

def line {d : Nat} (a b c : Word d) : Prop := a ≠ c ∧ ∀ i, straight (a i) (b i) (c i)

/-- At most one of the three sites of every ordinary geometric line is occupied. -/
def admissible {d : Nat} (S : Finset (Word d)) : Prop :=
  ∀ a b c, line a b c → ¬(a ∈ S ∧ b ∈ S) ∧ ¬(a ∈ S ∧ c ∈ S) ∧ ¬(b ∈ S ∧ c ∈ S)

def support {d : Nat} (p : Word d) : Finset (Fin d) := Finset.univ.filter (fun i => p i ≠ 1)
def plus {d : Nat} (p : Word d) : Finset (Fin d) := Finset.univ.filter (fun i => p i = 2)
def restricts {d : Nat} (p q : Word d) : Prop := ∀ i, p i = 1 ∨ p i = q i

private theorem mirror (a b : Fin 3) (h : b=1 ∨ b=a) :
    straight a b (if b=a then a else Fin.rev a) := by
  fin_cases a <;> fin_cases b <;> revert h <;> decide

private theorem middle (a c : Fin 3) (h : a=1 ↔ c=1) :
    straight a (if a=c then a else 1) c := by
  fin_cases a <;> fin_cases c <;> revert h <;> decide

private theorem geom (a b c : Fin 3) (h : straight a b c) :
    (a ≠ 1 ↔ c ≠ 1) ∧ (b=1 ∨ b=a) ∧ (b=1 ∨ b=c) := by
  rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ <;> simp

private theorem unequalEnds {d : Nat} {a b c : Word d} (l : line a b c) : a ≠ b ∧ b ≠ c := by
  constructor
  · rintro rfl
    apply l.1
    funext i
    have h := l.2 i
    rcases h with h | h | h <;> omega
  · rintro rfl
    apply l.1
    funext i
    have h := l.2 i
    rcases h with h | h | h <;> omega

/-- Occupied words have distinct extreme-coordinate supports and no occupied
word is obtained by replacing extreme symbols of another by middle symbols. -/
theorem classification {d : Nat} (S : Finset (Word d)) : admissible S ↔
    ∀ p ∈ S, ∀ q ∈ S, p ≠ q → support p ≠ support q ∧ ¬restricts p q := by
  constructor
  · intro ok p hp q hq ne
    constructor
    · intro eq
      let m : Word d := fun i => if p i = q i then p i else 1
      apply (ok p m q ⟨ne, fun i => middle _ _ ?_⟩).2.1 ⟨hp,hq⟩
      have e : (i ∈ support p) ↔ (i ∈ support q) := eq ▸ Iff.rfl
      simpa [support] using not_congr e
    · intro r
      let z : Word d := fun i => if p i = q i then q i else Fin.rev (q i)
      have ez : q ≠ z := by
        intro e
        apply ne
        funext i
        have hi := congrFun e i
        change q i = (if p i = q i then q i else Fin.rev (q i)) at hi
        by_cases k : p i=q i
        · exact k
        · rw [if_neg k] at hi
          have fixed : ∀ t : Fin 3, t = Fin.rev t → t=1 := by decide
          have hi' := fixed _ hi
          exact (r i).resolve_right k |>.trans hi'.symm
      exact (ok q p z ⟨ez, fun i => mirror _ _ (r i)⟩).1 ⟨hq,hp⟩
  · intro h a b c l
    obtain ⟨ab,bc⟩ := unequalEnds l
    refine ⟨fun ⟨ha,hb⟩ => (h b hb a ha ab.symm).2 (fun i => (geom _ _ _ (l.2 i)).2.1),
      fun ⟨ha,hc⟩ => (h a ha c hc l.1).1 ?_,
      fun ⟨hb,hc⟩ => (h b hb c hc bc).2 (fun i => (geom _ _ _ (l.2 i)).2.2)⟩
    ext i
    simpa [support] using (geom _ _ _ (l.2 i)).1

theorem upper {d : Nat} (S : Finset (Word d)) (ok : admissible S) : S.card ≤ 2^d := by
  have mono : Set.InjOn (@support d) (↑S : Set (Word d)) := by
    intro p hp q hq eq
    by_contra ne
    exact ((classification S).1 ok p hp q hq ne).1 eq
  have bound := Finset.card_le_card (Finset.subset_univ (S.image support))
  simpa [Finset.card_image_of_injOn mono] using bound

end KuCube
