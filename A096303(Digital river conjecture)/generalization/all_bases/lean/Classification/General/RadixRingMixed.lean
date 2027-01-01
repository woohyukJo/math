import Classification.General.RadixRingSplit

/-! The two mixed pairs of small summands contradict the unit bound on the decrease of the prices. All estimates are uniform for D at least 256. -/
namespace Classification.General.Radix

variable {b D e m α i j k n p h l x y u v t R f z d w q r g J N M L i' s : Nat}

variable {c : Orbit b} {V : Nat → Nat}

variable {G : Nat → Nat}

theorem Orbit.value (c : Orbit b) (i j : Nat) :
    c.atIndex (i+j)=2^j*c.atIndex i%(b-1) := by rw [Nat.add_comm,c.shift]

theorem complement (D x y : Nat) (pos : 0<x)
    (large : 0<x*y) (small : x*y≤D) :
    x*(D-y)%D=D-x*y := by
  have rearrange : x*(D-y)=(D-x*y)+(x-1)*D := by
    rw [Nat.mul_sub,Nat.sub_mul,Nat.one_mul]
    have := Nat.le_mul_of_pos_left D pos;omega
  rw [rearrange,Nat.add_mul_mod_self_right,Nat.mod_eq_of_lt (by omega)]

namespace Prices
variable (price : Prices c L G)
include price

theorem three_one (large : 7≤k) (eq : b-1=2^k*3+1) (lo : Low c 1) : False := by
  obtain ⟨⟨i,atOne⟩,_⟩ := lo
  let j := i+c.len-1
  have pos := c.period.pos
  have base : c.atIndex (j+1)=1 := by
    rw [show j+1=i+c.len by unfold j;omega,c.add_len,atOne]
  have before := c.step j
  have := (c.bounds j).1
  have prev : b-1<2*c.atIndex j := by omega
  have cap := (price.small (i:=j) (by omega) prev).2
  have size : 2*k+4<2^k := by
    obtain ⟨v,rfl⟩ := Nat.exists_eq_add_of_le large
    clear large eq
    induction v with
    | zero => decide
    | succ v ih => rw [show 7+v.succ=7+v+1 by omega,Nat.pow_succ];omega
  let t := j+1+(k+1)
  have high : c.atIndex t=2*2^k := by
    unfold t
    rw [c.value (j+1),base,Nat.mul_one,Nat.pow_succ',Nat.mod_eq_of_lt (by omega)]
  have next := c.step t
  have low := price.transition (i:=t) (by omega) (by omega)
  have fall := price.drift j (k+2)
  rw [show j+(k+2)=t by unfold t;omega] at fall
  omega

theorem one_three (large : 7≤k) (eq : b-1=2^k*1+3) (lo : Low c 3) : False := by
  obtain ⟨⟨i,atThree⟩,_⟩ := lo
  have hb := price.base
  have k8 : 8≤k := by
    by_cases e : k=7
    · rw [e,show 2^7=128 by rfl] at eq;omega
    omega
  obtain ⟨v,rfl⟩ := Nat.exists_eq_add_of_le k8
  let y := 2^(v+3)
  have big : v+6<y := by
    unfold y;clear large k8 eq
    induction v with
    | zero => decide
    | succ v ih =>
      rw [show v.succ+3=v+3+1 by omega,Nat.pow_succ];omega
  have total : b-1=32*y+3 := by
    rw [eq,show 8+v=5+(v+3) by omega,Nat.pow_add,show 2^5=32 by rfl,Nat.mul_one]
  have high : c.atIndex (i+(v+6))=24*y := by
    rw [c.value i,atThree,show v+6=3+(v+3) by omega,Nat.pow_add,
      show 2^3=8 by rfl,Nat.mod_eq_of_lt (by unfold y at *;omega)]
    unfold y;omega
  let s := i+(v+6)+1
  have first : c.atIndex s=16*y-3 := by
    have := c.step (i+(v+6));unfold s;omega
  have charge := price.assigned (by omega : 2*c.atIndex s<b-1)
  have next : c.atIndex (s+1)=b-1-9 := by have := c.step s;omega
  let t := s+1+(v+3)
  have last : c.atIndex t=b-1-y*9 := by
    unfold t
    rw [c.value (s+1),next]
    exact complement _ y _ (by omega) (by omega) (by omega)
  have head := c.step t
  have low := price.transition (i:=t) (by omega) (by omega)
  have fall := price.drift s (v+4)
  rw [show s+(v+4)=t by unfold t;omega] at fall
  omega
end Prices

end Classification.General.Radix
