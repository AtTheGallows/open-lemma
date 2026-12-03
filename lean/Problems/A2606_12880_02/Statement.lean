import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Prod
import Mathlib.Data.Int.Basic

namespace Problems.A2606_12880_02

/-- Standard square board or the same square with coordinates taken modulo n.
S contains the occupied cells. Every contained k-line must have two holes. -/
def configuration (wrap : Bool) (n k : ℕ) (S : Finset (ℤ × ℤ)) : Prop :=
  let inside := fun p : ℤ × ℤ => 0 ≤ p.1 ∧ p.1 < n ∧ 0 ≤ p.2 ∧ p.2 < n
  (∀ p ∈ S, inside p) ∧ ∀ (x y : ℤ) (d : ℤ × ℤ),
    d ∈ ([(1,0),(0,1),(1,1),(-1,1)] : List (ℤ × ℤ)) →
    let cell := fun i : ℕ =>
      let a := x + i*d.1
      let b := y + i*d.2
      if wrap then (a % n,b % n) else (a,b)
    (∀ i < k, inside (cell i)) →
    2 ≤ ((Finset.range k).filter (fun i => cell i ∉ S)).card

/-- Ku, arXiv:2606.12880, Conjecture 5.2. The limiting square-board maximum
exceeds the k-torus maximum by a positive gap. By Proposition 2.8 the square
subsequence has the plane limit. Finite maxima over all configurations equal
those over maximal configurations. The reciprocal gap 1/b is cleared of
denominators in the last inequality. -/
def statement : Prop := ∀ k : ℕ, 0 < k → 3 ∣ k → ∃ b N : ℕ, 0 < b ∧ 0 < N ∧
  ∀ n ≥ N, ∀ S, configuration true k k S → ∃ T, configuration false n k T ∧
    b*n^2*S.card + n^2*k^2 ≤ b*k^2*T.card

end Problems.A2606_12880_02
