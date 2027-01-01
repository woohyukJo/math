import Classification.General.PreLongTail

/-! The first three long words have a forced crossing. The first
word prepares either a small input or an immediate reset. -/
namespace Classification.General.PreLong

open Physical.Pre
variable {b H k K g L n i s t u v P : Nat} {c A p : Int} {allow : Int → Prop}
    {x : Nat → Nat} {X : Nat → Nat → Nat}

structure Mark (b H g K i : Nat) (c : Int) (x : Nat → Nat) (t : Nat) : Prop where
  late : delay (span g c) i*b^(H-1) < t
  soon : t ≤ limit b i*b^(H-1)
  hit : pivotHeight b H ≤ x t
  bound : x t ≤ pivotHeight b H+loss b H
  post : ∀ j, t < j → j ≤ b^H → x j ≤ b^H+K*(loss b H+1) ∧ x j < pivotHeight b H

namespace Plan
variable (plan : Plan b H g K c allow)
include plan

theorem stop (i : Nat) : limit b i*b^(H-1) < b^H := by
  have hb := plan.src.base
  rw [← plan.room.units]
  exact Nat.mul_lt_mul_of_pos_right (by unfold limit; omega)
    (Nat.pow_pos (by omega))

theorem mark (hi : 1 ≤ i) (fit : i+2 ≤ span g c)
    (word : Outer.Word b H L (coefficient g i) allow x)
    (cap : 10*L+3*b^(H-1) ≤ 10*b^H) (init : x 0 ≤ pivotHeight b H+loss b H)
    (low : x s ≤ budget b i*b^H) (le : s ≤ t) (endAt : t ≤ limit b i*b^(H-1))
    (hit : pivotHeight b H ≤ x t) : Mark b H g K i c x t := by
  have pay := (plan.sizes hi fit).2.2.2.2.2.2
  have early := Nat.lt_of_le_of_lt endAt (plan.stop i)
  have late := plan.early_hit hi fit word low le (Nat.le_of_lt early) hit
  have reset := plan.room.reset word pay cap init early hit
  exact ⟨late,endAt,hit,plan.room.bound word pay cap init (by omega),
    fun j l u => plan.tail hi fit word (by omega) reset l u⟩

theorem force_word (hi : i ≤ 2) (word : Outer.Word b H L (coefficient g i) allow x)
    (live : ∀ j ≤ b^H, b^H ≤ 1000*x j) :
    ∃ t, (2-i)*b^(H-1) ≤ t ∧ t ≤ limit b i*b^(H-1) ∧ pivotHeight b H ≤ x t := by
  have hb := plan.src.base
  let T := (2-i)*b^(H-1)
  let u := limit b i*b^(H-1)
  have endAt : u < b^H := plan.stop i
  have eq : T+(b-4+1)*b^(H-1) = u := by
    unfold T u limit
    rw [← Nat.add_mul,show 2-i+(b-4+1)=b-1-i by omega]
  apply Classical.byContradiction
  intro none
  have prior (j : Nat) (h : T ≤ j) (e : j < u+1) : x j < pivotHeight b H :=
    Nat.lt_of_not_ge fun hit => none ⟨j,h,by change j ≤ u;omega,hit⟩
  have run : BeforeTop b (coefficient g i) (pivotHeight b H) T (u+1) x :=
    ⟨ordinary word endAt prior,prior⟩
  obtain ⟨p,ok,phase⟩ := word.phase
  have := live T (by omega)
  exact plan.force_hit (by omega : 2-i < b) (by omega : 0 < b)
    rfl (Nat.zero_mul _).symm (by unfold coefficient;omega)
    (by rw [Nat.zero_add];rfl : 0+(b-4)*b^H=pivotHeight b H) (by omega) (by omega)
    run endAt ok (phase.restrict (Nat.zero_le _) endAt) (by unfold T at *; omega) (by omega)

theorem prepare (word : Outer.Word b H L (coefficient g 0) allow x)
    (cap : 10*L+3*b^(H-1) ≤ 10*b^H)
    (init : x 0 ≤ pivotHeight b H+loss b H) (live : ∀ j ≤ b^H, b^H ≤ 1000*x j) :
    x (b^H) ≤ budget b 1*b^H ∨ pivotHeight b H ≤ x (b^H) := by
  have hb := plan.src.base
  have hg := plan.src.high
  have pay : coefficient g 0 ≤ ↑b := by unfold coefficient; omega
  by_cases last : pivotHeight b H ≤ x (b^H)
  · exact .inr last
  obtain ⟨t,unused,le,hit⟩ := plan.force_word (by decide : 0 ≤ 2) word live
  have endAt := Nat.lt_of_le_of_lt le (plan.stop 0)
  clear le unused
  have final : ∃ u, u < b^H ∧ pivotHeight b H ≤ x u ∧
      ∀ j, u+1 ≤ j → j < b^H → x j < pivotHeight b H := by
    generalize rem : b^H-t = n
    induction n using Nat.strongRecOn generalizing t with
    | ind n ih =>
      by_cases later : ∃ j, t+1 ≤ j ∧ j < b^H ∧ pivotHeight b H ≤ x j
      · obtain ⟨j,hj,hj',e⟩ := later
        exact ih (b^H-j) (by omega) j e hj' rfl
      exact ⟨t,endAt,hit,fun j l u => Nat.lt_of_not_ge fun h => later ⟨j,l,u,h⟩⟩
  obtain ⟨u,hu,reach,under⟩ := final
  have reset := plan.room.reset word pay cap init hu reach
  let T := 3*b^(H-1)
  let s := max (u+1) T
  have price : coefficient g 0+↑(1 : Nat)-↑(3 : Nat) = ↑g := by unfold coefficient;omega
  have units := plan.room.units
  have late : T+(b-5+1)*b^(H-1) < b^H := by
    unfold T
    rw [← Nat.add_mul,← units]
    exact Nat.mul_lt_mul_of_pos_right (by omega) (Nat.pow_pos (by omega))
  have start : u+1 ≤ s := Nat.le_max_left _ _
  have clock : T ≤ s := Nat.le_max_right _ _
  have prior (j : Nat) (l : s ≤ j) (r : j < b^H) := under j (by omega) r
  have path : BeforeTop b (coefficient g 0) (pivotHeight b H) s (b^H) x :=
    ⟨ordinary word (Nat.le_refl _) prior,prior⟩
  obtain ⟨p,ok,phase⟩ := word.phase
  have goal : b^H+(b-5)*b^H = pivotHeight b H := by
    rw [Nat.add_comm,← Nat.succ_mul,show (b-5).succ=b-4 by omega,pivotHeight]
  have small : T < s → x s ≤ b^H+b^H/20 := by
    intro more
    rw [show s=u+1 by unfold s at *; omega]
    omega
  have peak := plan.excess (by omega : 3 < b) (by omega : 1 < b)
    (show T = 3*b^(H-1) from rfl) (Nat.one_mul _).symm price pay goal
    (by omega) (by omega) path (Nat.le_refl _) ok
    (phase.restrict (Nat.zero_le _) (Nat.le_refl _)) clock (by unfold s;omega) small late
  have compare := Nat.mul_le_mul_right (b^H)
    (by unfold budget;omega : 10*1+20+3*b ≤ 10*budget b 1)
  rw [Nat.mul_assoc 10] at compare
  exact .inl (by omega)

end Plan
end Classification.General.PreLong
