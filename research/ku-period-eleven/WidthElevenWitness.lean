import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fintype.Vector

namespace KuEleven

/-- Bit x of mask y marks a hole, with horizontal period 11 and vertical period 6. -/
def row (y : Fin 6) : Nat := ![198,1816,1121,398,1073,1682] y
def hole (x y : Nat) : Nat := ((row ⟨y%6,Nat.mod_lt _ (by decide)⟩).testBit (x%11)).toNat
def line (x y dx dy : Nat) : Nat := ∑ j : Fin 6, hole (x+j.val*dx) (y+j.val*dy)

theorem attainment :
    (∑ y : Fin 6, ∑ x : Fin 11, hole x y) = 27 ∧
    ∀ (x : Fin 11) (y : Fin 6), 2 ≤ line x y 1 0 ∧ 2 ≤ line x y 0 1 ∧
      2 ≤ line x y 1 1 ∧ 2 ≤ line x y 10 1 := by
  set_option maxRecDepth 10000 in decide +kernel

end KuEleven
