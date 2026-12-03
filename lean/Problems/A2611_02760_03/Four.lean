import Problems.A2611_02760_03.Tournaments
import Mathlib.LinearAlgebra.Matrix.Kronecker

namespace Problems.A2611_02760_03.Four
open scoped Kronecker
open Matrix

private abbrev M (V : Type) := Matrix V V ℕ
private abbrev D := Fin 10
private def seed : M D := fun i j =>
  if (([128,493,457,321,239,653,673,776,113,287] : List ℕ).getD i 0).testBit j then 1 else 0
private def ones : M D := fun _ _ => 1

/-- A tournament adjacency matrix, with entries zero or one. -/
def Tour {V : Type} (A : M V) : Prop :=
  (∀ i, A i i = 0) ∧ ∀ i j, i ≠ j → A i j + A j i = 1

private lemma seedTour : Tour seed := by unfold Tour; decide

private def lift {V : Type} [DecidableEq V] (A : M V) : M (V × D) :=
  A ⊗ₖ ones + (1 : M V) ⊗ₖ seed

private lemma liftTour {V : Type} [DecidableEq V] {A : M V} (h : Tour A) : Tour (lift A) := by
  constructor
  · rintro ⟨i,x⟩
    simp [lift, Matrix.kroneckerMap, h.1, seedTour.1]
  · rintro ⟨i,x⟩ ⟨j,y⟩ ne
    by_cases e : i = j
    · subst j
      simpa [lift, Matrix.kroneckerMap, Matrix.kronecker, h.1] using
        seedTour.2 x y (fun ex => ne (congrArg (Prod.mk i) ex))
    · simpa [lift, Matrix.kroneckerMap, Matrix.kronecker, Matrix.one_apply, e, Ne.symm e, ones] using h.2 i j e

private lemma square_zero {V : Type} [Fintype V] {A : M V} (h : Tour A) (v : V) :
    (A * A) v v = 0 := by
  rw [Matrix.mul_apply]
  apply Finset.sum_eq_zero
  intro j _
  by_cases e : j = v
  · simp [e,h.1]
  · have := h.2 j v e
    have dis : A j v = 0 ∨ A v j = 0 := by omega
    rcases dis with h | h <;> simp [h]

private def closed₃ {V : Type} [Fintype V] (A : M V) (i : V) : ℕ := (A * A * A) i i
private def closed₄ {V : Type} [Fintype V] (A : M V) (i : V) : ℕ := (A * A * A * A) i i

private lemma coefficients : (∀ x : D, (ones * ones * ones) x x = 100 ∧
    (ones * ones * ones * ones) x x = 1000 ∧
    (seed * ones * ones * ones) x x + (ones * seed * ones * ones) x x +
      (ones * ones * seed * ones) x x + (ones * ones * ones * seed) x x = 1800) := by
  decide

private theorem lift_counts {V : Type} [Fintype V] [DecidableEq V] {A : M V}
    (h : Tour A) (i : V) (x : D) :
    closed₃ (lift A) (i,x) = 100 * closed₃ A i + closed₃ seed x ∧
    closed₄ (lift A) (i,x) = 1000 * closed₄ A i + 1800 * closed₃ A i + closed₄ seed x := by
  obtain ⟨c3,c4,cm⟩ := coefficients x
  constructor <;>
    simp only [closed₃, closed₄, lift, add_mul, mul_add, ← mul_kronecker_mul, Matrix.add_apply,
      one_mul, mul_one, kronecker_apply, Matrix.one_apply_eq, h.1, square_zero h, zero_mul,
      c3, c4, zero_add, add_zero]
  · omega
  · rw [← cm]
    ring

private def Ordered {V : Type} [Fintype V] (A : M V) : Prop :=
  ∀ i j, i ≠ j → (closed₃ A i < closed₃ A j ∧ closed₄ A i < closed₄ A j) ∨
                 (closed₃ A j < closed₃ A i ∧ closed₄ A j < closed₄ A i)

private lemma seed_order : Ordered seed ∧ ∀ x, closed₃ seed x < 100 ∧ closed₄ seed x < 1000 := by
  unfold Ordered
  decide

private lemma lift_order {V : Type} [DecidableEq V] [Fintype V] {A : M V}
    (ha : Tour A) (ho : Ordered A) : Ordered (lift A) := by
  rintro ⟨i,x⟩ ⟨j,y⟩ ne
  obtain ⟨a,b⟩ := lift_counts ha i x
  obtain ⟨c,d⟩ := lift_counts ha j y
  obtain ⟨_,_⟩ := seed_order.2 x
  obtain ⟨_,_⟩ := seed_order.2 y
  by_cases e : i = j
  · subst j
    have := seed_order.1 x y (fun ex => ne (congrArg (Prod.mk i) ex))
    omega
  · have := ho i j e
    omega

private lemma powers (k : ℕ) : ∃ (V : Type) (_fv : Fintype V),
    Fintype.card V = 10^(k+1) ∧ ∃ A : M V, Tour A ∧ Ordered A := by
  classical
  induction k with
  | zero => exact ⟨D, inferInstance, by simp, seed, seedTour, seed_order.1⟩
  | succ k ih =>
    obtain ⟨V, fv, size, A, ht, ho⟩ := ih
    exact ⟨V × D, inferInstance, by simp [size, pow_succ], lift A,
      liftTour ht, lift_order ht ho⟩

/-- The four strongly connected oriented patterns of order four. The five-arc
patterns are a four-cycle with a chord and two triangles sharing an arc. -/
inductive Pattern where
  | cycle | chord | shared | tournament
  deriving DecidableEq

private def arcs (p : Pattern) : List (Fin 4 × Fin 4) := match p with
  | .cycle => [(0,1),(1,2),(2,3),(3,0)]
  | .chord => [(0,1),(0,2),(1,2),(2,3),(3,0)]
  | .shared => [(0,1),(0,2),(1,3),(2,3),(3,0)]
  | .tournament => [(0,1),(0,2),(1,2),(1,3),(2,3),(3,0)]

private def factor : Pattern → ℕ
  | .cycle => 4
  | .chord | .shared => 2
  | .tournament => 1

private def onBoard (p : Pattern) (b : Fin 4 → Fin 4 → Bool) : ℕ :=
  (Finset.univ.filter fun e : Fin 4 → Fin 4 =>
    Function.Injective e ∧ (arcs p).all (fun z => b (e z.1) (e z.2))).card

private def cycleWeight {V : Type} (A : M V) (i j k l : V) : ℕ :=
  A i j * A j k * A k l * A l i

private def circuitSum {V : Type} (A : M V) (i j k l : V) : ℕ :=
  cycleWeight A i j k l + cycleWeight A i j l k + cycleWeight A i k j l +
    cycleWeight A i k l j + cycleWeight A i l j k + cycleWeight A i l k j

private def fourBoard (a b c d e f : Bool) : Fin 4 → Fin 4 → Bool :=
  ![![false,a,b,c], ![!a,false,d,e], ![!b,!d,false,f], ![!c,!e,!f,false]]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
private theorem table (p : Pattern) : ∀ a b c d e f : Bool,
    let B := fourBoard a b c d e f
    onBoard p B = factor p * circuitSum (fun i j => (B i j).toNat) 0 1 2 3 := by
  cases p <;> decide

private def supportWeight {V : Type} [DecidableEq V] (p : Pattern) (A : M V) (i j k l : V) : ℕ :=
  if i ≠ j ∧ i ≠ k ∧ i ≠ l ∧ j ≠ k ∧ j ≠ l ∧ k ≠ l then
    onBoard p (fourBoard (decide (A i j = 1)) (decide (A i k = 1)) (decide (A i l = 1))
                         (decide (A j k = 1)) (decide (A j l = 1)) (decide (A k l = 1)))
  else 0

/-- Six times the labelled copy incidence at i: each four-set containing i
occurs in six orders of the other three vertices. -/
def sixLabelledDegree {V : Type} [Fintype V] [DecidableEq V] (p : Pattern) (A : M V) (i : V) :=
  ∑ j, ∑ k, ∑ l, supportWeight p A i j k l

private lemma bits {V : Type} {A : M V} (h : Tour A) {i j : V} (ne : i ≠ j) :
    (decide (A i j = 1)).toNat = A i j ∧ (!(decide (A i j = 1))).toNat = A j i := by
  have sum := h.2 i j ne
  rcases (show (A i j = 0 ∧ A j i = 1) ∨ (A i j = 1 ∧ A j i = 0) by omega) with ⟨a,b⟩ | ⟨a,b⟩ <;> simp [a,b]

private lemma backtrack {V : Type} {A : M V} (h : Tour A) (i j : V) : A i j = 0 ∨ A j i = 0 := by
  by_cases e : i = j
  · simp [e,h.1]
  · have := h.2 i j e
    omega

private lemma degenerate {V : Type} {A : M V} (h : Tour A) (i j k l : V)
    (rep : i = j ∨ i = k ∨ i = l ∨ j = k ∨ j = l ∨ k = l) : cycleWeight A i j k l = 0 := by
  rcases rep with rfl | rfl | rfl | rfl | rfl | rfl <;> simp [cycleWeight, h.1]
  · rcases backtrack h i j with a | b <;> simp_all
  · rcases backtrack h j k with a | b <;> simp_all

private lemma weight_eq {V : Type} [DecidableEq V] {A : M V} (h : Tour A)
    (p : Pattern) (i j k l : V) :
    supportWeight p A i j k l = factor p * circuitSum A i j k l := by
  by_cases distinct : i ≠ j ∧ i ≠ k ∧ i ≠ l ∧ j ≠ k ∧ j ≠ l ∧ k ≠ l
  · obtain ⟨a,b,c,d,e,f⟩ := distinct
    have t := table p (decide (A i j = 1)) (decide (A i k = 1)) (decide (A i l = 1))
      (decide (A j k = 1)) (decide (A j l = 1)) (decide (A k l = 1))
    rw [supportWeight, ite_eq_left ⟨a,b,c,d,e,f⟩, t]
    simp [fourBoard, circuitSum, cycleWeight, (bits h a).1, (bits h a).2, (bits h b).1,
      (bits h b).2, (bits h c).1, (bits h c).2, (bits h d).1, (bits h d).2,
      (bits h e).1, (bits h e).2, (bits h f).1, (bits h f).2]
  · rw [supportWeight, ite_eq_right distinct]
    simp (disch := grind) [circuitSum, degenerate h]

private def total {V : Type} [Fintype V] (f : V → V → V → ℕ) : ℕ := ∑ j, ∑ k, ∑ l, f j k l

private lemma flip₁ {V : Type} [Fintype V] (f : V → V → V → ℕ) :
    total (fun i j k => f j i k) = total f := Finset.sum_comm

private lemma flip₂ {V : Type} [Fintype V] (f : V → V → V → ℕ) :
    total (fun i j k => f i k j) = total f := by
  unfold total
  exact Finset.sum_congr rfl (fun _ _ => Finset.sum_comm)

private theorem degree_eq {V : Type} [Fintype V] [DecidableEq V] {A : M V}
    (ht : Tour A) (p : Pattern) (i : V) :
    sixLabelledDegree p A i = factor p * (6 * closed₄ A i) := by
  let f := cycleWeight A i
  have h213 := flip₁ f
  have h132 := flip₂ f
  have h231 := (flip₁ (fun x y z => f x z y)).trans h132
  have h312 := (flip₂ (fun x y z => f y x z)).trans h213
  have h321 := (flip₂ (fun x y z => f y z x)).trans h231
  have walks : closed₄ A i = total (fun j k l => f l k j) := by
    simp [closed₄, total, f, cycleWeight, Matrix.mul_apply, Finset.sum_mul]
  unfold sixLabelledDegree
  simp_rw [weight_eq ht, ← Finset.mul_sum]
  congr 1
  simp only [circuitSum, Finset.sum_add_distrib]
  change total f + total (fun j k l => f j l k) + total (fun j k l => f k j l) +
      total (fun j k l => f k l j) + total (fun j k l => f l j k) +
      total (fun j k l => f l k j) = _
  rw [h132,h213,h231,h312,h321,walks,h321]
  omega

/-- Boolean arcs of the same adjacency matrix used for the four-vertex counts. -/
def arcsOf {V : Type} (A : M V) (i j : V) : Bool := decide (A i j = 1)

private lemma booleanTour {V : Type} {A : M V} (h : Tour A) :
    Tournaments.Tournament (arcsOf A) := by
  constructor
  · intro i
    simp [arcsOf, h.1]
  · intro i j ne
    have s := h.2 i j ne
    by_cases e : A i j = 1
    · have f : A j i = 0 := by omega
      simp [arcsOf,e,f]
    · have f : A j i = 1 := by omega
      simp [arcsOf,e,f]

private lemma arcValue {V : Type} {A : M V} (ht : Tour A) (i j : V) :
    (arcsOf A i j).toNat = A i j := by
  by_cases e : i = j
  · subst j
    simp [arcsOf, ht.1]
  · exact (bits ht e).1

private lemma triangle_eq {V : Type} [Fintype V] {A : M V} (ht : Tour A) (i : V) :
    Tournaments.cycles (arcsOf A) i = closed₃ A i := by
  rw [Tournaments.cycles_sum]
  simp only [arcValue ht, closed₃, Matrix.mul_apply, Finset.sum_mul]
  exact Finset.sum_comm

/-- At each positive power of ten, all nine patterns have distinct vertex degrees
in one and the same tournament. -/
theorem simultaneous (k : ℕ) : ∃ (V : Type) (_fv : Fintype V) (_de : DecidableEq V),
    Fintype.card V = 10^(k+1) ∧ ∃ A : Matrix V V ℕ, Tour A ∧
      (∀ p : Tournaments.Pattern, Function.Injective (Tournaments.twiceDegree p (arcsOf A))) ∧
      (∀ p : Pattern, Function.Injective (sixLabelledDegree p A)) := by
  classical
  obtain ⟨V, fv, size, A, ht, ho⟩ := powers k
  refine ⟨V, fv, inferInstance, size, A, ht, Tournaments.patterns_of_cycles (booleanTour ht) ?_, ?_⟩
  · intro i j eq
    by_contra ne
    rw [triangle_eq ht, triangle_eq ht] at eq
    have := ho i j ne
    omega
  · intro p i j eq
    by_contra ne
    have := ho i j ne
    rw [degree_eq ht, degree_eq ht] at eq
    cases p <;> simp [factor] at eq <;> omega

end Problems.A2611_02760_03.Four
