import Classification.General.RadixCrossClock

/-! Move the start of an actual crossing past subcritical clock cells. The entry allowance is multiplied by a fixed factor, independent of the order. -/
namespace Classification.General.Radix
namespace Crossing
open Matched

variable {b k h j i m n t r u z w y F K H E L M R Q U W V N a d s p q l lo hi : Nat}
  {D A π : Int} {allow : Int → Prop} {x : Nat → Nat}

def cellPrice (b i j : Nat) (A : Int) := A+i-↑(j/b+j%b:Nat)

def Starts (b k i : Nat) (A D : Int) (t : Nat) := D≤cellPrice b i (tick b k t) A

def launchBound (b K : Nat) (E : Nat) := (K+1)^(b*b)*(E+1)

namespace Stretch
variable (seg : Stretch b k i A π x lo hi)
include seg

theorem cut (hb : 2≤b) (small : i<b) (left : lo≤l) (ord : l≤r) (right : r≤hi)
    (start : j*b^k≤l) (stop : r≤(j/b+1)*b^(k+1)) (cap : j<b*b) :
    let T := j*b^k
    let Y := i*b^(k+1)
    ExactPortion b (cellPrice b i j A) (l-T) (r-T) (drop T Y x) ∧
      PortionPhase b (cellPrice b i j A) (l-T) (r-T) (drop T Y x) ((2:Int)^T*π) := by
  have e := seg.translated hb small (leading hb cap) (Nat.mod_lt j (by omega))
    left ord right (by rwa [offset_tick]) stop
  rw [offset_tick] at e;exact e

theorem slow (hb : 2≤b) (small : i<b) (rot : Rotates (b^k) allow)
    (peak : LinearPeak b D K allow) (ok : allow π)
    (left : lo≤l) (ord : l≤r) (right : r≤hi) (start : j*b^k≤l)
    (stop : r≤(j+1)*b^k) (cap : j<b*b) (cheap : cellPrice b i j A<D) :
    x r-i*b^(k+1)+1 ≤ (K+1)*(x l-i*b^(k+1)+1) := by
  obtain ⟨path,tag⟩ := seg.cut hb small left ord right start
    (Nat.le_trans stop (boundary hb j k)) cap
  have val := peak (by omega : cellPrice b i j A≤D-1) (Nat.sub_le_sub_right ord _) path
    (rot _ (Nat.dvd_mul_left _ _) _ ok) tag
  rw [drop_eval _ _ start,drop_eval _ _ (Nat.le_trans start ord)] at val
  rw [Nat.succ_mul];omega

theorem active (hb : 2≤b) (small : i<b) (rot : Rotates (b^k) allow)
    (peak : LinearPeak b D K allow) (ok : allow π)
    (init : x lo≤i*b^(k+1)+E) (room : launchBound b K E<b^(k+1)) :
    ∃ l, lo≤l ∧ l<hi ∧ Starts b k i A D l ∧ x l-i*b^(k+1)≤launchBound b K E := by
  have found (t : Nat) (l : lo≤t) (r : t≤hi)
      (cap : x t-i*b^(k+1)+1≤(K+1)^(tick b k t)*(E+1) ∨
        t=hi ∧ x t-i*b^(k+1)+1≤launchBound b K E) :
      ∃ s, lo≤s ∧ s<hi ∧ Starts b k i A D s ∧ x s-i*b^(k+1)≤launchBound b K E := by
    generalize eq : hi-t=n
    induction n using Nat.strongRecOn generalizing t with
    | ind n ih =>
      have full := seg.top
      have finish := seg.hit
      rw [Nat.succ_mul] at finish
      have size : tick b k t≤b*b := by
        have power : b*b*b^k=b^(k+2) := by rw [← Nat.pow_two,← Nat.pow_add,Nat.add_comm]
        have := time_order (k:=k) hb (by omega : t≤b*b*b^k)
        rwa [next_tick hb] at this
      have bound := Nat.mul_le_mul_right (E+1)
        (Nat.pow_le_pow_right (Nat.succ_pos K) size)
      have endAt : x t-i*b^(k+1)+1≤launchBound b K E := by
        rcases cap with h|h
        · exact Nat.le_trans h bound
        exact h.2
      have lt : t<hi := by
        by_cases e : t=hi
        · subst t;omega
        omega
      by_cases first : Starts b k i A D t
      · exact ⟨t,l,lt,first,by omega⟩
      let j := tick b k t
      let v := min hi ((j+1)*b^k)
      have live : t<v := by have := (times hb t k).2;unfold v j;omega
      have stop : v≤hi := Nat.min_le_left _ _
      have debit := seg.slow hb small rot peak ok l (Nat.le_of_lt live) stop
        (times hb t k).1 (Nat.min_le_right _ _) (clock_width hb (by omega : t<b^(k+2)))
        (Int.lt_of_not_ge first)
      have pay := Nat.le_trans debit (Nat.mul_le_mul_left _ (cap.resolve_right (by omega)))
      rw [← Nat.mul_assoc,← Nat.pow_succ',Nat.succ_eq_add_one] at pay
      have le : j+1≤b*b := clock_width hb (by omega : t<b^(k+2))
      apply ih (hi-v) (by omega) v (by omega) stop _ rfl
      by_cases end' : v=hi
      · exact .inr ⟨end',Nat.le_trans pay (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by omega) le))⟩
      left
      have ev : v=(j+1)*b^k := by unfold v at *;omega
      rw [ev] at pay ⊢
      rw [next_tick hb];exact pay
  apply found lo (Nat.le_refl _) seg.order
  exact .inl (Nat.le_trans (by omega : x lo-i*b^(k+1)+1≤E+1)
    (Nat.le_mul_of_pos_left _ (Nat.pow_pos (Nat.succ_pos K))))
end Stretch
end Crossing

end Classification.General.Radix
