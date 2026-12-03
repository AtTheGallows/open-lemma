import Mathlib.Data.List.Basic

namespace Problems.A2606_12880_02.Plane

/-- All two-hole and three-hole rows, bits numbered from the left. -/
def light : List Nat := [3,5,6,9,10,12,17,18,20,24,33,34,36,40,48]
def heavy : List Nat := [7,11,13,14,19,21,22,25,26,28,35,37,38,41,42,44,49,50,52,56]

/-- The next row must cover columns hit exactly once in the preceding five.
A missing column, or a missing diagonal prefix, cannot be repaired. -/
def need (rows : List Nat) : Nat := match rows with
  | a::b::c::d::e::_ =>
    let u := a ||| b
    let v := u ||| c
    let w := v ||| d
    let hits := (a &&& b) ||| (u &&& c) ||| (v &&& d) ||| (w &&& e)
    let right := (a.testBit 4).toNat + (b.testBit 3).toNat + (c.testBit 2).toNat +
      (d.testBit 1).toNat + (e.testBit 0).toNat
    let left := (a.testBit 1).toNat + (b.testBit 2).toNat + (c.testBit 3).toNat +
      (d.testBit 4).toNat + (e.testBit 5).toNat
    if (w ||| e) != 63 || right == 0 || left == 0 then 64 else
      (63 ^^^ hits) ||| (if right == 1 then 32 else 0) ||| (if left == 1 then 1 else 0)
  | _ => 0

/-- A six-row search starts with all rows light. Two holes per row and at
least two per column force exactly two in each column. -/
def walk (seen twice : Nat) (rows : List Nat) (extra : Bool) : Nat → Bool
  | 0 => true
  | n+1 =>
    let required := need rows
    let legal := fun m => m &&& required == required &&
      (decide (n < 9) || m &&& twice == 0)
    let go := fun m b => walk (seen ||| m) (twice ||| (seen &&& m)) (m::rows) b n
    if required == 64 then false else
      (light.any fun m => legal m && go m extra) ||
      (extra && decide (n < 8) && heavy.any fun m => legal m && go m false)

end Problems.A2606_12880_02.Plane
