import Problems.A2611_02760_03.Statement
import Mathlib.Data.Fintype.Prod

namespace Problems.A2611_02760_03.Tournaments

/-- Exactly one direction is present on each distinct pair. -/
def Tournament {V : Type} (a : V → V → Bool) : Prop :=
  (∀ i, a i i = false) ∧ ∀ i j, i ≠ j → a i j = !(a j i)

private def triangle {V : Type} (a : V → V → Bool) (i j k : V) : ℕ :=
  if a i j && a j k && a k i then 1 else 0

/-- Starting at a fixed vertex gives one ordered traversal per cyclic triangle. -/
def cycles {V : Type} [Fintype V] (a : V → V → Bool) (i : V) : ℕ :=
  ∑ j, ∑ k, triangle a i j k

theorem cycles_sum {V : Type} [Fintype V] (a : V → V → Bool) (i : V) :
    cycles a i = ∑ j, ∑ k, (a i j).toNat * (a j k).toNat * (a k i).toNat := by
  have h : ∀ x y z : Bool, (if x && y && z then 1 else 0 : ℕ) =
      x.toNat * y.toNat * z.toNat := by decide
  simp only [cycles, triangle, h]

private def base (i j : Fin 10) : Bool :=
  (([990, 532, 128, 150, 676, 847, 670, 290, 94, 396] : List ℕ).getD i 0).testBit j

private theorem base_ok : Tournament base ∧ Function.Injective (cycles base) ∧
    ∀ v, cycles base v < 100 := by
  unfold Tournament Function.Injective
  decide

private def lex {V : Type} [DecidableEq V] (a : V → V → Bool)
    (x y : V × Fin 10) : Bool := if x.1 = y.1 then base x.2 y.2 else a x.1 y.1

private theorem lex_tournament {V : Type} [DecidableEq V] {a : V → V → Bool}
    (h : Tournament a) : Tournament (lex a) := by
  constructor
  · intro x
    simp [lex, base_ok.1.1]
  · rintro ⟨i,x⟩ ⟨j,y⟩ ne
    by_cases hij : i = j
    · subst j
      simpa [lex] using base_ok.1.2 x y (fun e => ne (congrArg (Prod.mk i) e))
    · simpa [lex, hij, Ne.symm hij] using h.2 i j hij

private theorem opposite {V : Type} {a : V → V → Bool} (h : Tournament a) (i j : V) :
    ¬ (a i j = true ∧ a j i = true) := by
  by_cases e : i = j
  · simp [e, h.1]
  · simp [h.2 i j e]

private theorem lex_triangle {V : Type} [DecidableEq V] {a : V → V → Bool}
    (h : Tournament a) (i j k : V) (x y z : Fin 10) :
    triangle (lex a) (i,x) (j,y) (k,z) =
      triangle a i j k + (if j = i then (if k = i then triangle base x y z else 0) else 0) := by
  by_cases e : j = i
  · subst j
    by_cases f : k = i
    · subst k; simp [triangle, lex, h.1]
    · have o := opposite h i k
      simp [triangle, lex, f, Ne.symm f, h.1]
      grind
  · by_cases f : k = i
    · subst k
      have o := opposite h i j
      simp [triangle, lex, e, Ne.symm e, h.1]
      grind
    · by_cases g : j = k
      · subst k
        have o := opposite h i j
        simp [triangle, lex, e, Ne.symm e, h.1]
        grind
      · simp [triangle, lex, e, Ne.symm e, f, g]

private theorem lex_cycles {V : Type} [DecidableEq V] [Fintype V] {a : V → V → Bool}
    (h : Tournament a) (i : V) (x : Fin 10) :
    cycles (lex a) (i,x) = 100 * cycles a i + cycles base x := by
  simp only [cycles, Fintype.sum_prod_type, lex_triangle h, Finset.sum_add_distrib]
  simp [Finset.sum_ite_irrel, ← Finset.mul_sum, ← Nat.mul_assoc]


private theorem lift_injective {V : Type} [DecidableEq V] [Fintype V] {a : V → V → Bool}
    (h : Tournament a) (hi : Function.Injective (cycles a)) :
    Function.Injective (cycles (lex a)) := by
  rintro ⟨i,x⟩ ⟨j,y⟩ eq
  rw [lex_cycles h, lex_cycles h] at eq
  have hx := base_ok.2.2 x
  have hy := base_ok.2.2 y
  have eij : cycles a i = cycles a j := by omega
  have exy : cycles base x = cycles base y := by omega
  exact Prod.ext (hi eij) (base_ok.2.1 exy)

theorem powers (k : ℕ) : ∃ (V : Type) (_fv : Fintype V),
    Fintype.card V = 10^(k+1) ∧ ∃ a : V → V → Bool,
      Tournament a ∧ Function.Injective (cycles a) := by
  classical
  induction k with
  | zero => exact ⟨Fin 10, inferInstance, by simp, base, base_ok.1, base_ok.2.1⟩
  | succ k ih =>
    obtain ⟨V, fv, size, a, ha, hi⟩ := ih
    exact ⟨V × Fin 10, inferInstance, by simp [size, pow_succ], lex a,
      lex_tournament ha, lift_injective ha hi⟩


/-- The weakly connected oriented graphs on three vertices, up to isomorphism. -/
inductive Pattern where
  | outward | inward | path | transitive | cyclic
  deriving DecidableEq

private def arcs (p : Pattern) (i j : Fin 3) : Bool := match p with
  | .outward => decide (i = 0 ∧ j ≠ 0)
  | .inward => decide (j = 0 ∧ i ≠ 0)
  | .path => decide (i.val + 1 = j.val)
  | .transitive => decide (i < j)
  | .cyclic => decide (i + 1 = j)

private def triBoard (x y z : Bool) (i j : Fin 3) : Bool :=
  if i = j then false else
  if i = 0 then (if j = 1 then x else !z) else
  if i = 1 then (if j = 2 then y else !x) else (if j = 0 then z else !y)

/-- Count subgraphs by dividing the number of arc-preserving bijections by the
pattern's number of automorphisms. The three input bits orient 01, 12 and 20. -/
private def onTriple (p : Pattern) (x y z : Bool) : ℕ :=
  let emb := (Finset.univ.filter fun e : Fin 3 → Fin 3 =>
    Function.Injective e ∧ ∀ i j, arcs p i j = true → triBoard x y z (e i) (e j) = true).card
  let aut := match p with
    | .outward | .inward => 2
    | .cyclic => 3
    | _ => 1
  emb / aut

private def loss : Pattern → ℕ
  | .outward | .inward | .transitive => 1
  | _ => 0

private def gain : Pattern → ℕ
  | .path => 2
  | .cyclic => 1
  | _ => 0

private def baseline (p : Pattern) : ℕ := if p = .cyclic then 0 else 1

private theorem triple_table : ∀ (p : Pattern) (x y z : Bool),
    let c : ℕ := (if x && y && z then 1 else 0) + (if !x && !y && !z then 1 else 0)
    onTriple p x y z + loss p * c = baseline p + gain p * c := by
  intro p
  cases p <;> decide

private def valid {V : Type} [DecidableEq V] (v j k : V) : ℕ :=
  if v ≠ j ∧ j ≠ k ∧ k ≠ v then 1 else 0

/-- Sum over both orders of the other two vertices, hence twice the ordinary
number of copies containing v. A constant factor does not affect irregularity. -/
def twiceDegree {V : Type} [Fintype V] [DecidableEq V] (p : Pattern) (a : V → V → Bool)
    (v : V) : ℕ := ∑ j, ∑ k, valid v j k * onTriple p (a v j) (a j k) (a k v)

private def pairCount {V : Type} [Fintype V] [DecidableEq V] (v : V) : ℕ :=
  ∑ j, ∑ k, valid v j k

private lemma samePairs {V : Type} [Fintype V] [DecidableEq V] (v w : V) :
    pairCount v = pairCount w := by
  let e := Equiv.swap v w
  have h (j k : V) : valid v j k = valid w (e j) (e k) := by
    have he : e v = w := Equiv.swap_apply_left _ _
    rw [← he]
    simp [valid]
  unfold pairCount
  simp_rw [h]
  simp [Equiv.sum_comp]
  exact Equiv.sum_comp e (fun j => ∑ k, valid w j k)

private theorem degreeIdentity {V : Type} [Fintype V] [DecidableEq V] (p : Pattern)
    {a : V → V → Bool} (ha : Tournament a) (v : V) :
    twiceDegree p a v + loss p * (cycles a v + cycles a v) =
    baseline p * pairCount v + gain p * (cycles a v + cycles a v) := by
  have localCount (j k : V) :
      let c := triangle a v j k + triangle a v k j
      valid v j k * onTriple p (a v j) (a j k) (a k v) + loss p * c =
        baseline p * valid v j k + gain p * c := by
    dsimp only
    by_cases hvj : v = j
    · subst j
      simp [valid, triangle, ha.1]
    by_cases hjk : j = k
    · subst k
      simp [valid, triangle, ha.1]
    by_cases hkv : k = v
    · subst k
      simp [valid, triangle, ha.1]
    have h := triple_table p (a v j) (a j k) (a k v)
    simpa [valid, hvj, hjk, hkv, triangle, ha.2 v k (Ne.symm hkv),
      ha.2 k j (Ne.symm hjk), ha.2 j v (Ne.symm hvj), Bool.and_comm,
      Bool.and_left_comm, Bool.and_assoc] using h
  have swapped : (∑ j, ∑ k, triangle a v k j) = cycles a v := Finset.sum_comm
  have eq := congrArg (fun f : V → V → ℕ => ∑ j, ∑ k, f j k)
    (funext fun j => funext fun k => localCount j k)
  simpa only [twiceDegree, pairCount, Finset.sum_add_distrib, ← Finset.mul_sum,
    swapped, cycles] using eq

theorem patterns_of_cycles {V : Type} [Fintype V] [DecidableEq V] {a : V → V → Bool}
    (ha : Tournament a) (hi : Function.Injective (cycles a)) :
    ∀ p : Pattern, Function.Injective (twiceDegree p a) := by
  intro p v w eq
  apply hi
  have hv := degreeIdentity p ha v
  have hw := degreeIdentity p ha w
  rw [samePairs v w, eq] at hv
  cases p <;> simp [baseline, gain, loss] at hv hw <;> omega

/-- The same tournaments work simultaneously for all five patterns. -/
theorem simultaneous (k : ℕ) : ∃ (V : Type) (_fv : Fintype V) (_de : DecidableEq V),
    Fintype.card V = 10^(k+1) ∧ ∃ a : V → V → Bool,
      Tournament a ∧ ∀ p : Pattern, Function.Injective (twiceDegree p a) := by
  classical
  obtain ⟨V, fv, size, a, ha, hi⟩ := powers k
  exact ⟨V, fv, inferInstance, size, a, ha, patterns_of_cycles ha hi⟩


end Problems.A2611_02760_03.Tournaments
