import Problems.A2606_12880_02.GeneralSquare
import Mathlib.Data.Int.ModEq

namespace Problems.A2606_12880_02.Stability

section
variable {k : Nat} [NeZero k]

private theorem wrap_value (z : Int) : ((wrap k z).val:Int) = z % (k:Int) := by
  apply Int.toNat_of_nonneg
  exact Int.emod_nonneg _ (by have := NeZero.pos k; omega)

private theorem wrap_fin (j : Fin k) : wrap k (j.val:Int) = j := by
  apply Fin.ext
  have h := wrap_value (k:=k) (j.val:Int)
  rw [Int.emod_eq_of_lt (by omega) (by have := j.isLt; omega)] at h
  omega

private theorem wrap_congr {a b : Int} (e : a % (k:Int) = b % (k:Int)) : wrap k a = wrap k b :=
  Fin.ext (congrArg Int.toNat e)

private def rotate (s : Int) : Fin k ≃ Fin k where
  toFun j := wrap k (s+j.val)
  invFun j := wrap k (-s+j.val)
  left_inv j := by
    rw [← wrap_fin j]; apply wrap_congr; simp only [wrap_value, Int.add_emod_emod]; congr 1; abel
  right_inv j := by
    rw [← wrap_fin j]; apply wrap_congr; simp only [wrap_value, Int.add_emod_emod]; congr 1; abel

private def point (p : Fin k × Fin k) : Int × Int := (p.1.val,p.2.val)
omit [NeZero k] in
private theorem point_inj : Function.Injective (point (k:=k)) := by
  intro p q eq
  have x := congrArg Prod.fst eq
  have y := congrArg Prod.snd eq
  dsimp [point] at x y
  exact Prod.ext (Fin.ext (by omega)) (Fin.ext (by omega))

/-- Occupied sites of a hole mask, with the original catalogue's integer coordinates. -/
def occupied (T : Fin k → Fin k → Bool) : Finset (Int × Int) :=
  (Finset.univ.filter (fun p : Fin k × Fin k => T p.2 p.1 = false)).image point

private theorem member (T : Fin k → Fin k → Bool) (x y : Int) :
    (x % (k:Int), y % (k:Int)) ∈ occupied T ↔ T (wrap k y) (wrap k x) = false := by
  have e : point (wrap k x, wrap k y) = (x % (k:Int), y % (k:Int)) :=
    Prod.ext (wrap_value x) (wrap_value y)
  rw [← e, occupied, Finset.mem_image]
  constructor
  · rintro ⟨p,hp,h⟩
    have := point_inj h
    subst p
    simpa using hp
  · intro b
    exact ⟨_, by simpa using b, rfl⟩

omit [NeZero k] in
theorem occupiedSize (T : Fin k → Fin k → Bool) :
    (occupied T).card + (∑ y, ∑ x, (T y x).toNat) = k^2 := by
  rw [occupied, Finset.card_image_of_injective _ point_inj]
  have c := Finset.card_filter_add_card_filter_not (s:=Finset.univ)
    (fun p : Fin k × Fin k => T p.2 p.1 = false)
  simp only [Finset.card_univ, Fintype.card_prod, Fintype.card_fin] at c
  rw [← pow_two] at c
  apply Eq.trans _ c
  congr 1
  rw [Finset.card_filter, Fintype.sum_prod_type, Finset.sum_comm]
  apply Finset.sum_congr rfl; intro y _
  apply Finset.sum_congr rfl; intro x _
  dsimp only
  cases T x y <;> decide

private theorem reduced (z n : Int) : Int.ModEq n (z%n) z := Int.emod_emod ..

private theorem torusWindows (T : Fin k → Fin k → Bool) (ok : torus T)
    (x y : Int) (d : Int × Int) (hd : d ∈ ([(1,0),(0,1),(1,1),(-1,1)] : List (Int × Int))) :
    2 ≤ ∑ j : Fin k, (T (wrap k (y+j.val*d.2)) (wrap k (x+j.val*d.1))).toNat := by
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
  rcases hd with rfl|rfl|rfl|rfl
  · simpa only [Int.mul_zero,Int.mul_one,add_zero,rotate,Equiv.coe_fn_mk] using
      (ok.1 (wrap k y)).trans_eq (Equiv.sum_comp (rotate (k:=k) x) (fun j => (T (wrap k y) j).toNat)).symm
  · simpa only [Int.mul_zero,Int.mul_one,add_zero,rotate,Equiv.coe_fn_mk] using
      (ok.2.1 (wrap k x)).trans_eq (Equiv.sum_comp (rotate (k:=k) y) (fun j => (T j (wrap k x)).toNat)).symm
  · let a := wrap k (x-y+(k/2:Nat))
    apply (ok.2.2.1 a).trans_eq
    rw [← Equiv.sum_comp (rotate (k:=k) y) (fun j => (T j (wrap k ((a.val:Int)+offset j))).toNat)]
    apply Finset.sum_congr rfl; intro j _
    simp only [Int.mul_one]
    congr 2
    apply wrap_congr
    simp only [a, offset, rotate, Equiv.coe_fn_mk, wrap_value]
    change Int.ModEq (k:Int) _ _
    apply Int.ModEq.trans ((reduced _ _).add ((reduced _ _).sub_right _))
    unfold Int.ModEq
    congr 1; abel
  · let a := wrap k (x+y-(k/2:Nat))
    apply (ok.2.2.2 a).trans_eq
    rw [← Equiv.sum_comp (rotate (k:=k) y) (fun j => (T j (wrap k ((a.val:Int)-offset j))).toNat)]
    apply Finset.sum_congr rfl; intro j _
    simp only [Int.mul_one, Int.mul_neg]
    congr 2
    apply wrap_congr
    simp only [a, offset, rotate, Equiv.coe_fn_mk, wrap_value]
    change Int.ModEq (k:Int) _ _
    apply Int.ModEq.trans ((reduced _ _).sub ((reduced _ _).sub_right _))
    unfold Int.ModEq
    congr 1; abel

theorem occupiedValid (T : Fin k → Fin k → Bool) (ok : torus T) :
    Problems.A2606_12880_02.configuration true k k (occupied T) := by
  constructor
  · intro p hp
    rcases Finset.mem_image.mp hp with ⟨q,_,rfl⟩
    dsimp [point]
    have := q.1.isLt
    have := q.2.isLt
    omega
  · intro x y d hd
    dsimp only [ite_true]
    intro _
    rw [Finset.card_filter, ← Fin.sum_univ_eq_sum_range]
    apply (torusWindows T ok x y d hd).trans_eq
    apply Finset.sum_congr rfl; intro j _
    change _ = if ((x+j.val*d.1)%(k:Int),(y+j.val*d.2)%(k:Int)) ∉ occupied T then 1 else 0
    simp only [member]
    cases T (wrap k (y+j.val*d.2)) (wrap k (x+j.val*d.1)) <;> decide
end

section
variable {k : Nat} [NeZero k]

/-- The hole count in the original board coordinates is the complement of the occupied count. -/
theorem squareMass {n : Nat} [NeZero n] {b : Bool} {l : Nat} {S : Finset (Int × Int)}
    (cfg : Problems.A2606_12880_02.configuration b n l S) :
    S.card + sqMass n (holeFlag S) = n^2 := by
  let mask (y x : Fin n) := holeFlag S y.val x.val
  have same : occupied mask = S := by
    ext p
    constructor
    · intro hp
      rcases Finset.mem_image.mp hp with ⟨q,hq,rfl⟩
      change ((q.1.val:Int),(q.2.val:Int)) ∈ S
      simpa [mask,holeFlag] using (Finset.mem_filter.mp hq).2
    · intro hp
      obtain ⟨hx,hX,hy,hY⟩ := cfg.1 p hp
      let x : Fin n := ⟨p.1.toNat,by omega⟩
      let y : Fin n := ⟨p.2.toNat,by omega⟩
      have ex : (x.val:Int) = p.1 := Int.toNat_of_nonneg hx
      have ey : (y.val:Int) = p.2 := Int.toNat_of_nonneg hy
      refine Finset.mem_image.mpr ⟨(x,y),Finset.mem_filter.mpr ⟨Finset.mem_univ _,?_⟩,?_⟩
      · simpa [mask,holeFlag,ex,ey] using hp
      · exact Prod.ext ex ey
  have c := occupiedSize mask
  rw [same] at c
  simpa only [sqMass,rect,Fintype.sum_prod_type,mask] using c

/-- Choose a maximum torus configuration in the exact source encoding. -/
theorem maximumTorus (hk : 2 ≤ k) : ∃ U, Problems.A2606_12880_02.configuration true k k U ∧
    (∀ V, Problems.A2606_12880_02.configuration true k k V → V.card ≤ U.card) ∧
    ∀ T : Fin k → Fin k → Bool, torus T → k^2-U.card ≤ ∑ y, ∑ x, (T y x).toNat := by
  classical
  let P (m : Nat) := ∃ U, Problems.A2606_12880_02.configuration true k k U ∧ k^2-U.card=m
  have good : torus (fun _ _ : Fin k => true) := by simpa [torus] using hk
  have existsP : ∃ m, P m := ⟨_, _, occupiedValid _ good, rfl⟩
  obtain ⟨U,valid,eq⟩ := Nat.find_spec existsP
  have maximum (V) (yes : Problems.A2606_12880_02.configuration true k k V) : V.card ≤ U.card := by
    have low := Nat.find_min' existsP (show P (k^2-V.card) from ⟨V,yes,rfl⟩)
    have a := squareMass yes
    have b := squareMass valid
    omega
  refine ⟨U,valid,maximum,fun T ok => ?_⟩
  have a := maximum _ (occupiedValid _ ok)
  have b := occupiedSize T
  omega

/-- The same source torus maximiser controls all periodic boards and all ordinary
squares. Both mismatch counts on an ordinary board have both endpoints inside it. -/
def comparison (k : Nat) [NeZero k] : Prop :=
  ∃ U, Problems.A2606_12880_02.configuration true k k U ∧
    (∀ V, Problems.A2606_12880_02.configuration true k k V → V.card ≤ U.card) ∧
    (∀ (G : Type) [AddCommGroup G] [Fintype G] (h : G → Bool) (a b : G), four k h a b →
      (k^2-U.card)*Fintype.card G ≤ k^2*mass h +
        (k^2/4)*min (differences h (k • a)) (differences h (k • b))) ∧
    ∀ n, k+2*(k/2) ≤ n → ∀ S, Problems.A2606_12880_02.configuration false n k S →
      (k^2-U.card)*((n+1-k)*(n+1-(k+2*(k/2)))) ≤ k^2*(n^2-S.card) +
        (k^2/4)*min (sqDiff k n (holeFlag S)) (sqDiff k n (fun y x => holeFlag S x y))

theorem planeTorus (hk : 2 ≤ k) : comparison k := by
  obtain ⟨U,valid,maximal,low⟩ := maximumTorus hk
  refine ⟨U,valid,maximal,(fun _ _ _ => stability _ low),?_⟩
  intro n hn S cfg
  have : NeZero n := ⟨by omega⟩
  have c := squareMass cfg
  have e : n^2-S.card = sqMass n (holeFlag S) := by omega
  rw [e]
  exact sourceSquare _ _ hn low S cfg
end

section
variable {k : Nat} [NeZero k]

def boardMask (S : Finset (Int × Int)) (y x : Fin k) := holeFlag S y.val x.val

private theorem originalWindow {S : Finset (Int × Int)}
    (cfg : Problems.A2606_12880_02.configuration true k k S) (x y : Int) (d : Int × Int)
    (hd : d ∈ ([(1,0),(0,1),(1,1),(-1,1)] : List (Int × Int))) :
    2 ≤ ∑ j : Fin k, (boardMask S (wrap k (y+j.val*d.2)) (wrap k (x+j.val*d.1))).toNat := by
  have pos : (0:Int) < k := by have := NeZero.pos k; omega
  have bounds (a : Int) : 0 ≤ a % (k:Int) ∧ a % (k:Int) < k :=
    ⟨Int.emod_nonneg _ (by omega),Int.emod_lt_of_pos _ pos⟩
  have z := cfg.2 x y d hd (fun i _ => by
    dsimp; exact ⟨(bounds _).1,(bounds _).2,(bounds _).1,(bounds _).2⟩)
  dsimp only at z
  rw [Finset.card_filter, ← Fin.sum_univ_eq_sum_range] at z
  apply z.trans_eq
  apply Finset.sum_congr rfl; intro j _
  unfold boardMask holeFlag
  rw [wrap_value,wrap_value]
  change (if ((x+j.val*d.1)%(k:Int),(y+j.val*d.2)%(k:Int)) ∉ S then 1 else 0) = _
  split <;> rename_i h <;> simp [h]

/-- Reading an original wrapped board as a hole mask preserves every torus condition. -/
theorem originalTorus {S : Finset (Int × Int)}
    (cfg : Problems.A2606_12880_02.configuration true k k S) : torus (boardMask (k:=k) S) := by
  refine ⟨fun i => ?_, fun i => ?_, fun i => ?_, fun i => ?_⟩
  · simpa [wrap_fin] using originalWindow cfg 0 i.val (1,0) (by decide)
  · simpa [wrap_fin] using originalWindow cfg i.val 0 (0,1) (by decide)
  · apply (originalWindow cfg ((i.val:Int)-(k/2:Nat)) 0 (1,1) (by decide)).trans_eq
    apply Finset.sum_congr rfl; intro j _
    simp only [Int.mul_one,zero_add,wrap_fin,offset]
    congr 3; omega
  · apply (originalWindow cfg ((i.val:Int)+(k/2:Nat)) 0 (-1,1) (by decide)).trans_eq
    apply Finset.sum_congr rfl; intro j _
    simp only [Int.mul_one,Int.mul_neg,zero_add,wrap_fin,offset]
    congr 3; omega

/-- The sharp example expressed with the source torus and the five-residue plane pattern. -/
def sharpExample : Prop :=
  (∀ S, Problems.A2606_12880_02.configuration true 3 3 S → S.card ≤ 1) ∧
  (∃ S, Problems.A2606_12880_02.configuration true 3 3 S ∧ S.card = 1) ∧
  four 3 fiveHoles 1 2 ∧ mass fiveHoles = 4 ∧
  differences fiveHoles (3 • (1 : Fin 5)) = 2 ∧ differences fiveHoles (3 • (2 : Fin 5)) = 2 ∧
  8 * Fintype.card (Fin 5) = 3^2 * mass fiveHoles + (3^2/4)*
    min (differences fiveHoles (3 • (1 : Fin 5))) (differences fiveHoles (3 • (2 : Fin 5)))

theorem sharpAtThree : sharpExample := by
  refine ⟨?_,?_,sharpThree.2.2⟩
  · intro S cfg
    have upper := sharpThree.1 _ (originalTorus cfg)
    have c := squareMass cfg
    simp only [sqMass, rect, Fintype.sum_prod_type] at c
    change S.card + (∑ y, ∑ x, (boardMask (k:=3) S y x).toNat) = 3^2 at c
    omega
  · obtain ⟨T,ok,count⟩ := sharpThree.2.1
    refine ⟨occupied T,occupiedValid T ok,?_⟩
    have c := occupiedSize T
    omega
end

end Problems.A2606_12880_02.Stability
