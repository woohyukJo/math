import Classification.General.PreFloorGrid

/-! A first hit occurs strictly inside the last clock cell or at
its right endpoint. Projection may retain any number of terminal
children smaller than b, with the exact lead and overshoot. -/
namespace Classification.General.PreFloor
open Matched

structure Projected (b h j : Nat) (A : Int) (lo hi : Nat) (x : Nat → Nat) (p : Int)
    (s : Nat) : Prop where
  start : lo ≤ s
  pivot : j*b^(h-1) ≤ s
  live : s < hi
  above : ∀ t, s ≤ t → t ≤ hi → j*b^h ≤ x t
  entry : x s-j*b^h ≤ (b-1)*h+A.toNat
  path : ExactPortion b A (s-j*b^(h-1)) (hi-j*b^(h-1)) (drop (j*b^(h-1)) (j*b^h) x)
  tag : PortionPhase b A (s-j*b^(h-1)) (hi-j*b^(h-1)) (drop (j*b^(h-1)) (j*b^h) x)
    ((2:Int)^(j*b^(h-1))*p)
  clock : hi-j*b^(h-1)+(b^h-hi)=(b-j)*b^(h-1)
  state : drop (j*b^(h-1)) (j*b^h) x (hi-j*b^(h-1)) =
    (b-j)*b^h+(x hi-b^(h+1))
  below : ∀ t, s-j*b^(h-1) ≤ t → t < hi-j*b^(h-1) →
    drop (j*b^(h-1)) (j*b^h) x t < (b-j)*b^h

variable {r : Obstruction.Row} {width : Nat → Nat} {i q h j lo hi : Nat}
  {A p : Int} {x : Nat → Nat}

namespace Stage
variable (S : Stage r width i q h A)
include S

theorem late (order : lo ≤ hi) (path : BeforeTop r.b A (r.b^(h+1)) lo hi x)
    (ok : Group r i p) (tag : PortionPhase r.b A lo hi x p)
    (init : x lo+9*r.b ≤ r.b^(h-1)) (entryBound : x lo ≤ width h) (hit : r.b^(h+1) ≤ x hi) :
    (r.b-1)*r.b^(h-1) < hi := by
  apply Nat.lt_of_not_ge
  intro early
  have le := (S.grid (Nat.sub_le r.b 1) order early path ok tag init entryBound).1
  have size := Nat.pow_le_pow_right (by have := S.hb; omega : 0 < r.b) (Nat.sub_le h 1)
  have full : (r.b-1)*r.b^h+r.b^h=r.b^(h+1) := Projection.width S.hb h
  omega

theorem project (pos : 1 ≤ j) (hj : j < r.b) (order : lo ≤ hi) (stop : hi ≤ r.b^h)
    (path : BeforeTop r.b A (r.b^(h+1)) lo hi x)
    (ok : Group r i p) (tag : PortionPhase r.b A lo hi x p)
    (init : x lo+9*r.b ≤ r.b^(h-1)) (entryBound : x lo ≤ width h) (hit : r.b^(h+1) ≤ x hi) :
    ∃ s, Projected r.b h j A lo hi x p s := by
  let T := j*r.b^(h-1)
  let Y := j*r.b^h
  let E := (r.b-1)*h+A.toNat
  have depth := S.depth
  have hb := S.hb
  have late := S.late order path ok tag init entryBound hit
  have past : T < hi :=
    Nat.lt_of_le_of_lt (Nat.mul_le_mul_right _ (by omega : j ≤ r.b-1)) late
  let l := max lo T
  have beginAt : T ≤ l := Nat.le_max_right _ _
  have left : lo ≤ l := Nat.le_max_left _ _
  have right : l ≤ hi := by unfold l; omega
  have size := Nat.pow_le_pow_right (by omega : 0 < r.b) (Nat.sub_le h 1)
  have room : E+9*r.b ≤ r.b^(h-1) := S.space
  have short : x l ≤ Y+E := by
    by_cases first : lo ≤ T
    · rw [show l=T from Nat.max_eq_right first]
      have piece : BeforeTop r.b A (r.b^(h+1)) lo T x :=
        ⟨path.portion.restrict (Nat.le_refl _) (Nat.le_of_lt past),
          fun t lt ut => path.below t lt (Nat.lt_trans ut past)⟩
      have bound := (S.grid (Nat.le_of_lt hj) first (Nat.le_refl _) piece ok
        (tag.restrict (Nat.le_refl _) (Nat.le_of_lt past)) init entryBound).2 pos rfl
      unfold Y E
      omega
    rw [show l=lo from Nat.max_eq_left (by omega)]
    have full : r.b^h ≤ Y := Nat.le_mul_of_pos_left _ pos
    omega
  have full : Y+r.b^h ≤ r.b^(h+1) := by
    unfold Y
    rw [← Nat.succ_mul,Nat.pow_succ']
    exact Nat.mul_le_mul_right _ hj
  obtain ⟨s,l',u,snap,above⟩ := S.entry hj right stop
    (path.portion.restrict left (Nat.le_refl _)) beginAt (Nat.le_refl _) short
    (by unfold Y at *; omega)
  have start := Nat.le_trans left l'
  have pivot := Nat.le_trans beginAt l'
  have live : s < hi := by
    by_cases same : s=hi
    · rw [same] at snap
      unfold Y E at *
      omega
    omega
  have sub : BeforeTop r.b A (r.b^(h+1)) s hi x :=
    ⟨path.portion.restrict start (Nat.le_refl _),fun t lt ut =>
      path.below t (Nat.le_trans start lt) ut⟩
  obtain ⟨run,label⟩ := lifted hb (by omega) hj sub
    (tag.restrict start (Nat.le_refl _)) pivot u stop above
  have endtime : T+(r.b-j)*r.b^(h-1)=r.b^h := by
    unfold T
    rw [← Nat.add_mul,Nat.add_sub_of_le (Nat.le_of_lt hj),← Nat.pow_succ',show (h-1).succ=h by omega]
  have endval : Y+(r.b-j)*r.b^h=r.b^(h+1) := by
    unfold Y
    rw [← Nat.add_mul,Nat.add_sub_of_le (Nat.le_of_lt hj),← Nat.pow_succ']
  refine ⟨s,start,pivot,live,above,?_,run,label,?_,?_,?_⟩
  · omega
  · unfold T at *
    omega
  · rw [drop_eval x _ (Nat.le_of_lt past)]
    unfold Y at *
    omega
  intro t lt ut
  have := path.below (T+t) (by unfold T at *; omega) (by unfold T at *; omega)
  have := Nat.mul_le_mul_right (r.b^h) (by omega : 1 ≤ r.b-j)
  unfold T Y at *
  unfold drop
  have := Nat.pow_pos (n:=h) (by omega : 0 < r.b)
  omega

end Stage
end Classification.General.PreFloor
