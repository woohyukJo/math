import Classification.General.RadixShift
import Classification.General.RadixProject

/-! At every matched cell a miss can be tracked from below. After an earlier hit, the reverse estimate controls the new deficit. -/
namespace Classification.General.Radix

variable {b D e m α i j k n p h l x y u v t S E H R f z d w r g J N M L i' s : Nat}

variable {c : Orbit b} {V : Nat → Nat}

variable {G : Nat → Nat}

variable {A C : Int} {Y B W T U d0 : Nat}
open FiniteEntrance

open Matched
variable {q F M' : Nat} {d p : Int} {σ : Chart.State}

variable {plan : Plan} {t' u' : Nat}
open PreTag PreTerminal LinePortion
variable {P : Mark → Prop}

namespace Forward
variable {a : Nat} {v : Nat → Nat}

def level (b h : Nat) := (b-1)*(h+1)

def Safe (b h q : Nat) (v : Nat → Nat) :=
  -(3:Int)*↑(level b h)≤2*localHeight b h q v 0

structure Room (b h : Nat) : Prop where
  size : 5*PreTrack.reserve b+26≤h+1
  reverse : Reverse.Bounded b 0 (level b h) (level b h+level b h/2)
  small : level b h+level b h/2≤b^(h+1)

theorem adjacent_phase (hpos : c.len≤h) (ok : c.Group i p) (q : Nat) :
    c.Group (Price.next c i) ((2:Int)^(q*b^h+1)*p) := by
  have rise : c.Group (Price.next c i) ((2:Int)*p) := by
    obtain ⟨j,hj,rfl⟩ := ok
    refine ⟨j+1,by rw [Price.next,← hj,Nat.mod_add_mod],?_⟩
    rw [Nat.pow_succ',Nat.mul_assoc,Int.ofNat_mul 2,Int.ofNat_two]
  have shifted := c.rotates _ hpos (q*b^h) (Nat.dvd_mul_left _ _) _ rise
  rw [show (2:Int)^(q*b^h+1)*p=(2:Int)^(q*b^h)*(2*p) by
    rw [← Int.ofNat_two,← Int.natCast_pow,← Int.natCast_pow,Nat.pow_succ,Int.ofNat_mul,
      Int.mul_assoc]]
  exact shifted

theorem cell (price : PreTrack.Price b g a)
    (words : PreMesh.Words b g (c.Group (Price.next c i)))
    (path : PreFast.Path b (a+1) p 0 v) (ok : c.Group i p)
    (long : c.len≤h) (room : Room b h) (small : q<b)
    (safe : Safe b h q v) : Safe b h (q+1) v := by
  have hb := price.hb
  have endAt : localHeight b h (q+1) v 0=localHeight b h q v (b^h)-↑(b^(h+1):Nat) := by
    rw [localHeight,localHeight,Nat.succ_mul,Nat.succ_mul,Nat.add_zero];omega
  unfold Safe
  rw [endAt]
  by_cases some : ∃ t<b^h, ↑(b^(h+1):Nat)≤localHeight b h q v t
  · obtain ⟨t,lt,hit⟩ := some
    have guard := after hb path small h t
    have := guard.safe hb room.reverse room.small (by omega)
      (Nat.le_refl _) (Nat.le_of_lt lt) (Nat.le_refl _)
    unfold level;omega
  have near := PreTrack.bounded_of_step_le (x:=localHeight b h q v)
    price words (c.meshRotate _) room.size (.inl rfl) (adjacent_phase long ok q)
    (fun t _ => phase hb path q h t) safe
    (fun t lt => step hb path small lt (Int.lt_of_not_ge (fun bad => some ⟨t,lt,bad⟩)))
    (fun t lt => Int.lt_of_not_ge (fun bad => some ⟨t,lt,bad⟩))
  rw [Nat.add_sub_cancel] at near
  have := room.size
  have wide : h+1≤level b h := Nat.le_mul_of_pos_left _ (by omega : 0<b-1)
  omega
end Forward

end Classification.General.Radix
