import Classification.General.RadixRunTail
import Classification.General.RadixRunWeight

/-! A nonrepeating segment has length strictly below the triangular sum plus eleven times the digit budget. No closing transition or cyclic slope is assumed. -/
namespace Classification.General.Radix

variable {b D e m α i j k n p h l x y u v t S E H R f z d w q r g J N M L i' s : Nat}

variable {c : Orbit b} {V : Nat → Nat}

variable {G : Nat → Nat}

namespace Run
variable {P : Nat → Prop}

def threshold (R : Nat) := amount R (limit R)+11*R

theorem threshold_eq (R : Nat) :
    threshold R=limit R*R-limit R*(limit R+1)/2+11*R := by
  have := total (by unfold limit;omega : limit R≤R)
  unfold threshold;omega

theorem initial (wide : 8≤R) (long : 2≤d) :
    reserve R d 1≤R+amount R (limit R) := by
  unfold reserve
  split
  · rename_i h
    have le := amount_mono R (by omega : 1≤d-1)
    rw [amount,amount] at le
    have := amount_mono R (by unfold limit;omega : d-1≤limit R)
    omega
  omega

namespace Context
variable (a : Context c G S E R)
include a

theorem spend (bound : E≤i+n) (s : Step c S E i d) (credit : Credit c i d e) :
    E≤i+reserve R d e+8*R := by
  induction n generalizing i d e with
  | zero => have := s.endAt;omega
  | succ n ih =>
    have := s.left
    have := s.long
    rcases a.tail (by omega) (a.last s) with ending|⟨t,next⟩
    · have := a.length s.gap
      unfold reserve;omega
    obtain ⟨j,pay,cost⟩ := a.next_credit s next credit
    have := ih (by omega) next pay;omega

theorem short : E<S+threshold R := by
  obtain ⟨i,left,fit,last⟩ := first_last c a.radix S
  unfold threshold
  rcases a.tail left last with ending|⟨d,s⟩
  · omega
  have := a.spend (n:=E) (by omega) s (a.first_credit s)
  have := initial a.wide.1 s.long;omega
end Context
end Run

end Classification.General.Radix
