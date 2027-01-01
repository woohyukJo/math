import Classification.General.PreWrapWitness

/-! Two different outer digits cannot have the same relative endpoint. Translation would preserve the next hit time but its required intervals are disjoint. -/
namespace Classification.General.PreFast.Sync
open Matched
open Physical.Pre.Outer (Cost)
variable {b g k h n l m i j J V K L d w t lo hi u v R M H s q a T W C e B N U P Y X Z I J' Y' F G : Nat}
  {allow : Int → Prop} {p π A : Int} {x y : Nat → Nat} {f : Nat → Nat → Nat}

theorem conflict (hb : 2≤b) (ord : i<j) (fit : j<b)
    (first : NextHit b h g i v) (second : NextHit b h g j w)
    (eq : v=w+(j-i)*b^(h+1)) : False := by
  obtain ⟨s,x,init,_,top,run,c⟩ := first
  obtain ⟨t,y,start,low,_,path,a⟩ := second
  have length : s<t := Nat.lt_of_lt_of_le top
    (Nat.le_trans (Nat.mul_le_mul_right _ (by omega : i+2≤j+1)) low)
  let R := (j-i)*b^(h+1)
  have cut : pivot b h i=R+pivot b h j := by
    rw [pivot,pivot,show R=(j-i)*b^(h+1) from rfl,← Nat.add_mul,
      show j-i+(b-j)=b-i by omega]
  have large : pivot b h i≤b^(h+2) := by
    rw [pivot,Nat.pow_succ' (n:=h+1)]
    exact Nat.mul_le_mul_right _ (Nat.sub_le _ _)
  have all (u : Nat) (le : u≤s) : x u=R+y u := by
    induction u with
    | zero => unfold R;omega
    | succ u ih =>
      have old := ih (by omega)
      have small := c.before u (Nat.zero_le _) le
      have dig := digits_top (q:=j-i) hb (by omega : 1≤h+1+1) (t:=y u)
        (by change R+y u<b^(h+2);omega)
      rw [Nat.add_sub_cancel] at dig
      have one := run u (Nat.zero_le _) le
      have two := path u (Nat.zero_le _) (by omega)
      rw [Chart.positive,old] at one
      rw [Chart.positive] at two
      change digits b (R+y u)=_ at dig
      omega
  have bound := a.before s (Nat.zero_le _) length
  have := c.atLevel
  rw [all s (Nat.le_refl _)] at this
  omega

theorem NextHit.unique (hb : 2≤b) (l : i<b) (r : j<b)
    (first : NextHit b h g i v) (second : NextHit b h g j w)
    (eq : v+i*b^(h+1)=w+j*b^(h+1)) : i=j := by
  rcases Nat.lt_trichotomy i j with left|same|right
  · have := Nat.mul_le_mul_right (b^(h+1)) (Nat.le_of_lt left)
    exact (conflict hb left r first second (by rw [Nat.sub_mul];omega)).elim
  · exact same
  have := Nat.mul_le_mul_right (b^(h+1)) (Nat.le_of_lt right)
  exact (conflict hb right l second first (by rw [Nat.sub_mul];omega)).elim

end Classification.General.PreFast.Sync
