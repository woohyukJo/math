import Classification.General.PreWrapDistinct

/-! Replay the comparison from a marked point after removing the preceding clock and height prefixes. Its remaining duration and the mark determine its final relative value. -/
namespace Classification.General.PreFast.Sync
open Matched
open Physical.Pre.Outer (Cost)
variable {b g k h n l m i j J V K L d w t lo hi u v R M H s q a T W C e B N U P Y X Z I J' Y' F G : Nat}
  {allow : Int → Prop} {p π A : Int} {x y : Nat → Nat} {f : Nat → Nat → Nat}

open PreTerminal (Mark Seen)
variable {c : Mark}

def Response (b h g t : Nat) (c : Mark) (v : Nat) :=
  ∃ f : Nat → Nat, f (b^h-c.lead)+c.miss=b^(h+1)+c.gain ∧
    ExactPortion b (g+1:Nat) (b^h-c.lead) ((t+1)*b^h) f ∧ f ((t+1)*b^h)=v

theorem Response.unique (one : Response b h g t c v) (two : Response b h g t c w) :
    v=w := by
  obtain ⟨x,start,run,rfl⟩ := one
  obtain ⟨y,init,path,rfl⟩ := two
  have le := Nat.le_mul_of_pos_left (b^h) (show 0<t+1 by omega)
  exact PreTerminal.agree run path (by omega) (by omega) (Nat.le_refl _)

def Located (b h i lo hi : Nat) (x : Nat → Nat) (c : Mark) :=
  c.lead≤b^h ∧ 4*c.miss≤b^(h+1) ∧ ∃ j, lo≤j ∧ j≤hi ∧ Seen b h i x j c

theorem Passage.below (a : Passage b h g n allow p lo x)
    (hb : 128≤b) (keep : PreUnitLift.Retain b 0 4 (h+1))
    (small : n≤b) (positive : 1≤n)
    (short : x (n*b^h)+b^(h+1)<n*b^(h+1))
    (l : lo≤i) (r : i≤n*b^h) :
    x i<n*b^(h+1) := by
  apply Nat.lt_of_not_ge
  intro high
  have stop : n*b^h≤b^(h+1) := by rw [Nat.pow_succ'];exact Nat.mul_le_mul_right _ small
  have := saved hb keep r stop (Nat.le_mul_of_pos_left _ positive)
    (Nat.mul_le_mul_right _ small) (by omega : n*b^(h+1)≤x i+b^(h+1)/4)
    (a.path.restrict l (Nat.le_refl _))
  omega

theorem Passage.outcome (a : Passage b h g n allow p lo x)
    (hb : 128≤b) (keep : PreUnitLift.Retain b 0 4 (h+1))
    (pos : 1≤i) (le : i≤n) (small : n≤b)
    (short : x (n*b^h)+b^(h+1)<n*b^(h+1))
    (whereAt : Located b h i lo (n*b^h) x c) :
    ∃ v, Response b h g (n-i) c v ∧ x (n*b^h)=(i-1)*b^(h+1)+v := by
  obtain ⟨early,cost,j,l,r,time,state⟩ := whereAt
  have step (m : Nat) : (i-1)*b^m+b^m=i*b^m := by
    rw [← Nat.succ_mul,show (i-1).succ=i by omega]
  have stop : n*b^h≤b^(h+1) := by rw [Nat.pow_succ'];exact Nat.mul_le_mul_right _ small
  have start : (i-1)*b^h≤j := by have := step h;omega
  have bounds := Nat.le_trans le small
  have up (s : Nat) (u : j≤s) (v : s≤n*b^h) : (i-1)*b^(h+1)≤x s := by
    have high := Nat.mul_le_mul_right (b^(h+1)) bounds
    have := saved hb keep u (Nat.le_trans v stop) (Nat.le_mul_of_pos_left _ pos)
      high (by omega : i*b^(h+1)≤x j+b^(h+1)/4)
      (a.path.restrict l v)
    have := step (h+1)
    omega
  have low (s : Nat) (u : j≤s) (v : s<n*b^h) : x s<b^(h+2) := by
    rw [Nat.pow_succ' (n:=h+1)]
    exact Nat.lt_of_lt_of_le (a.below hb keep small (by omega) short (by omega) (by omega))
      (Nat.mul_le_mul_right _ small)
  have seg := PreTerminal.shift (by omega : 2≤b) (a.path.restrict l (Nat.le_refl _))
    start stop up low
  have left : j-(i-1)*b^h=b^h-c.lead := by have := step h;omega
  have right : n*b^h-(i-1)*b^h=(n-i+1)*b^h := by rw [← Nat.sub_mul,show n-(i-1)=n-i+1 by omega]
  refine ⟨x (n*b^h)-(i-1)*b^(h+1),⟨drop ((i-1)*b^h) ((i-1)*b^(h+1)) x,?_,by rwa [left,right] at seg,?_⟩,?_⟩
  · rw [← left,drop_eval _ _ start]
    have := step (h+1)
    have := up j (Nat.le_refl _) r;omega
  · rw [← right,drop_eval _ _ (Nat.le_trans start r)]
  exact (Nat.add_sub_of_le (up _ r (Nat.le_refl _))).symm

end Classification.General.PreFast.Sync
