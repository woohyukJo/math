import Classification.General.WideMove

/-!
Control through the second clock boundary. Write R = b^k and T = bR.
Remove T from the clock first. The coefficient drops from a to a-1.
If the state reaches T, at least 2R clock steps have elapsed. Removing
R from the remaining clock and T from the state preserves a-1 and
leaves at least R steps of delay.
-/
namespace Classification.General.WidePrice

open Matched Projection CutGap

variable {b k lo hi U L : Nat} {a d p : Int} {x : Nat → Nat} {allow : Int → Prop}

theorem digits_low (hb : 2 ≤ b) {t : Nat} (start : b^k ≤ t) (stop : t < b^(k+1)) :
    digits b t = digits b (b^k)+digits b (t-b^k) := by
  have add := digits_top (h:=k+1) (q:=1) (t:=t-b^k) hb (by omega)
    (by rw [Nat.add_sub_cancel,Nat.one_mul,Nat.add_sub_of_le start]; exact stop)
  rwa [Nat.add_sub_cancel,Nat.one_mul,Nat.add_sub_of_le start,← digit_one hb k] at add

theorem double_lt (hb : 3 ≤ b) (k : Nat) : 2*b^k < b^(k+1) := by
  rw [Nat.pow_succ']
  exact Nat.mul_lt_mul_of_pos_right hb (Nat.pow_pos (by omega))

theorem late (hb : 3 ≤ b) (first : DigitBand.Excludes b d allow 0 2 2 0 k)
    (seg : ExactPortion b d lo hi x) (ok : allow p) (phase : PortionPhase b d lo hi x p)
    (order : lo ≤ hi) (stop : hi ≤ b^(k+1)) (init : x lo ≤ 2*b^k)
    (hit : b^(k+1) ≤ x hi) : 2*b^k < hi := by
  obtain ⟨s,ls,sh,above,under⟩ := crossing order
    (Nat.lt_of_le_of_lt init (double_lt hb k)) hit
  have firstHit : PortionHit b d (b^(k+1)) lo s x (b^(k+1)-s) (x s-b^(k+1)) :=
    ⟨ls,seg.restrict (Nat.le_refl _) sh,under,by omega,by omega⟩
  exact Nat.lt_of_not_ge fun early => first firstHit ok
    (phase.restrict (Nat.le_refl _) sh) (by simp) (by omega) (by simpa using init)

theorem after_delay (hb : 3 ≤ b) (large : d.toNat ≤ k+2)
    (first : DigitBand.Excludes b d allow 0 2 2 0 k)
    (rot : Rotates (b^k) allow) (wait : Delay b d allow U L)
    (enough : U*(b*(k+2)+1)^2 ≤ b^k)
    (seg : BeforeTop b d (2*b^(k+1)) lo hi x)
    (ok : allow p) (phase : PortionPhase b d lo hi x p)
    (order : lo ≤ hi) (stop : hi ≤ b^(k+1)) (init : x lo ≤ 2*b^k) :
    x hi ≤ b^(k+1)+L*(b*(k+2)+1) := by
  by_cases hit : b^(k+1) ≤ x hi
  · have top : BeforeTop b d (b^(k+2)) lo hi x :=
      ⟨seg.portion,fun t l u => Nat.lt_trans (seg.below t l u) (double_lt hb (k+1))⟩
    have small : (b-1)*(k+2)+d.toNat ≤ b*(k+2) := by
      have := Nat.succ_mul (b-1) (k+2)
      rw [show (b-1).succ = b by omega] at this
      omega
    have := double_lt hb k
    obtain ⟨i,l,u,bound,above⟩ := top.excess_start (by omega) (Nat.le_refl _) order
      (Nat.le_refl hi) (by omega : x lo ≤ b^(k+1)+b*(k+2)) small hit
    have delay := late hb first (seg.portion.restrict (Nat.le_refl _) u) ok
      (phase.restrict (Nat.le_refl _) u) l (by omega) init (above i (Nat.le_refl _) u)
    obtain ⟨path,tag⟩ := strip (T:=b^k) (by omega : 2 ≤ b)
      (seg.portion.restrict l (Nat.le_refl _)) (phase.restrict l (Nat.le_refl _))
      (by omega) (by omega) above
      (fun t lt ht => digits_low (by omega) (by omega) (by omega))
      (fun t lt ht => digits_remove (by omega) (Nat.dvd_refl (b^(k+1)))
        (above t lt (Nat.le_of_lt ht)) (by have := seg.below t (by omega) ht; omega))
    have coeff : coefficient b d (b^k) (b^(k+1)) = d := by
      rw [coefficient,digit_one (by omega),digit_one (by omega)]; omega
    rw [coeff] at path tag
    have small' : drop (b^k) (b^(k+1)) x (i-b^k) ≤ b*(k+2) := by
      rw [drop_eval _ _ (by omega : b^k ≤ i)]
      omega
    have le := wait (by omega : U*(b*(k+2)+1)^2 ≤ i-b^k) (by omega : i-b^k ≤ hi-b^k)
      small' path (rot _ (Nat.dvd_refl _) p ok) tag
    rw [drop_eval _ _ (by omega : b^k ≤ hi)] at le
    omega
  omega

theorem first_half (hb : 3 ≤ b) (large : a.toNat ≤ k+2)
    (first : DigitBand.Excludes b (a-1) allow 0 2 2 0 k)
    (rot : Rotates (b^k) allow) (wait : Delay b (a-1) allow U L)
    (enough : U*(b*(k+2)+1)^2 ≤ b^k)
    (seg : BeforeTop b a (2*b^(k+1)) lo hi x) (ok : allow p)
    (phase : PortionPhase b a lo hi x p)
    (start : b^(k+1) ≤ lo) (order : lo ≤ hi) (stop : hi ≤ 2*b^(k+1))
    (init : x lo ≤ 2*b^k) :
    x hi ≤ b^(k+1)+L*(b*(k+2)+1) := by
  let T := b^(k+1)
  have ht : T ≤ hi := by unfold T; omega
  obtain ⟨path,tag⟩ := strip (T:=T) (Y:=0) (by omega : 2 ≤ b)
    seg.portion phase start ht (fun _ _ _ => Nat.zero_le _)
    (fun t lt ut => digits_remove (by omega) (Nat.dvd_refl (b^(k+1)))
      (by omega) (by omega))
    (fun t _ _ => by simp [digits_zero])
  have coeff : coefficient b a T 0 = a-1 := by
    unfold T
    rw [coefficient,digit_one (by omega),digits_zero]; omega
  rw [coeff] at path tag
  have bound : BeforeTop b (a-1) (2*b^(k+1)) (lo-T) (hi-T) (drop T 0 x) := by
    refine ⟨path,?_⟩
    intro t lt ut
    rw [drop,Nat.sub_zero]
    exact seg.below _ (by omega) (by omega)
  have small : drop T 0 x (lo-T) ≤ 2*b^k := by
    rw [drop_eval _ _ start,Nat.sub_zero]
    exact init
  have est := after_delay hb (by omega) first rot wait enough bound
    (rot T (by unfold T; rw [Nat.pow_succ]; exact Nat.dvd_mul_right _ _) _ ok)
    tag (by omega) (by unfold T; omega) small
  rwa [drop_eval _ _ ht,Nat.sub_zero] at est

end Classification.General.WidePrice
