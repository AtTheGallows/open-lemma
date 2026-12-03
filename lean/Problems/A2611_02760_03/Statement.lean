import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.SetTheory.Cardinal.Finite

namespace Problems.A2611_02760_03

def IsOriented {n : ℕ} (a : Fin n → Fin n → Bool) : Prop :=
  ∀ i j, a i j = true → a j i = false

def out {n : ℕ} (a : Fin n → Fin n → Bool) (i : Fin n) : ℕ :=
  ∑ j, if a i j then 1 else 0

/-- Copies of the out-star on three vertices containing `i`. The first term counts
copies centred at `i`. Each incoming neighbour contributes one copy per other out-neighbour. -/
def starCount {n : ℕ} (a : Fin n → Fin n → Bool) (i : Fin n) : ℕ :=
  (out a i).choose 2 + ∑ j, if a j i then out a j - 1 else 0

/-- Each labelled copy preserves arcs. Extra host arcs between its vertices are permitted. -/
noncomputable def labelledDegree {s n : ℕ} (f : Fin s → Fin s → Bool) (g : Fin n → Fin n → Bool)
    (v : Fin n) : ℕ :=
  Nat.card {e : Fin s → Fin n // Function.Injective e ∧
    (∀ i j, f i j = true → g (e i) (e j) = true) ∧ ∃ i, e i = v}

/-- Dovzhenok, arXiv:2611.02760v1, Conjecture 3: “For every weakly connected
oriented graph F of order |F| ≥ 3, there are infinitely many F-irregular oriented graphs.”
Incidence counts of labelled copies differ from subgraph counts by the same positive
factor, the number of automorphisms of F. Weak connectivity means that every proper
nonempty vertex cut is crossed in either direction. There are finitely many isomorphism
classes of each order, so unbounded orders express infinitude up to isomorphism. -/
def statement : Prop :=
  ∀ (s : ℕ) (f : Fin s → Fin s → Bool), 3 ≤ s → IsOriented f →
    (∀ S : Set (Fin s), S.Nonempty → (∃ j, j ∉ S) →
      ∃ i ∈ S, ∃ j ∉ S, f i j = true ∨ f j i = true) →
    ∀ bound : ℕ, ∃ n ≥ bound, ∃ g : Fin n → Fin n → Bool,
      IsOriented g ∧ Function.Injective (labelledDegree f g)

end Problems.A2611_02760_03
