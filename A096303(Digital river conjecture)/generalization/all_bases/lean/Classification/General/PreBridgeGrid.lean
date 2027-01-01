import Classification.General.PreBridgeSequence

/-! Choosing the sign and the order congruence simultaneously. One block of maximal digits suffices. -/
namespace Classification.General.PreBridge
open PreUnitRecord PreUnitLift PreTerminal PreTag Matched

variable {b k L U N M w j n t s u lo hi z : Nat} {allow : Int → Prop} {a p : Int}
  {P : Mark → Prop} {c d : Mark} {x : Nat → Nat}

open PreNearby
variable {m v : Nat}

open Spread
variable {r e H D i : Nat} {T : Model b n} {f : Nat → Int}

theorem shift_mod (hb : 2≤b) (x r : Nat) :
    (x*b^r)%(b-1)=x%(b-1) := by
  rw [← digits_mod hb, digits_shift hb,digits_mod hb]

private theorem residue (hb : 2≤b) (z : Int) :
    ∃ l : Nat, (↑l+z)%↑(b-1)=0 := by
  let r := (-z)%↑(b-1)
  have hr : 0≤r := Int.emod_nonneg _ (by omega)
  refine ⟨r.toNat,?_⟩
  rw [Int.toNat_of_nonneg hr,show r+z=r-(-z) by omega,
    ← Int.emod_eq_emod_iff_emod_sub_eq_zero]
  exact Int.emod_emod _ _

theorem grid (hb : 2≤b) (z : Int) (r : Nat) :
    ∃ N, ∀ v : Nat, ∃ y, v≤y ∧ y≤v+N ∧ r≤digits b y ∧ (↑y+z)%↑(b-1)=0 := by
  obtain ⟨l,ok⟩ := residue hb z
  let M := (b-1)*b^r
  have p := Nat.pow_pos (n:=r) (by omega : 0<b)
  have pos : 0<M := Nat.mul_pos (by omega) p
  refine ⟨M+l*b^r+(b^r-1),?_⟩
  intro v
  let j := v/M+1
  let u := j*(b-1)+l
  let y := u*b^r+(b^r-1)
  have e : y=v/M*M+(M+l*b^r+(b^r-1)) := by
    unfold y u j
    rw [Nat.add_mul,Nat.mul_assoc,Nat.succ_mul]
    unfold M
    omega
  have w := Nat.mod_lt v pos
  have g := Nat.div_add_mod v M
  rw [Nat.mul_comm] at g
  refine ⟨y,by omega,by omega,?_,?_⟩
  · have dig := digits_complement hb r 0 p
    rw [Nat.sub_zero,digits_zero] at dig
    have := Nat.le_mul_of_pos_left r (by omega : 0<b-1)
    unfold y
    rw [digits_prefix hb _ _ _ (by omega)];omega
  have eq : y%(b-1)=l%(b-1) := by
    have eq := shift_mod hb (u+1) r
    rw [Nat.succ_mul,show u*b^r+b^r=y+1 by unfold y;omega] at eq
    have le : (u+1)%(b-1)=(l+1)%(b-1) := by
      unfold u
      rw [Nat.add_assoc,Nat.add_comm (j*(b-1)),Nat.add_mul_mod_self_right]
    rw [le] at eq
    have h : (↑(y+1:Nat):Int)%↑(b-1)=↑(l+1:Nat)%↑(b-1) := by
      rw [← Int.ofNat_emod,← Int.ofNat_emod,eq]
    rw [Int.emod_eq_emod_iff_emod_sub_eq_zero,
      show (↑(y+1:Nat):Int)-↑(l+1:Nat)=↑y-↑l by omega,
      ← Int.emod_eq_emod_iff_emod_sub_eq_zero,← Int.ofNat_emod,← Int.ofNat_emod] at h
    omega
  rw [Int.add_emod,← Int.ofNat_emod,eq,Int.ofNat_emod,← Int.add_emod,ok]

theorem nonnegative (f : Nat → Nat) (n : Nat) : 0≤total (fun i => (f i:Int)) n := by
  induction n with
  | zero => exact Int.le_refl _
  | succ n ih => rw [total];omega

theorem sparse_grid (hb : 2≤b) (T : Model b n) (z : Int) (H : Nat) :
    ∃ N, ∀ v : Nat, ∃ j≤N, H≤v+j ∧ T.lower≤v+j ∧
      0≤T.R (v+j) ∧ (↑(v+j:Nat)+z)%↑(b-1)=0 := by
  obtain ⟨N,span⟩ := grid hb z (T.a+total T.shift (n+1)).natAbs
  refine ⟨H+T.lower+N,?_⟩
  intro v
  obtain ⟨y,l,r,wide,eq⟩ := span (v+H+T.lower)
  refine ⟨y-v,by omega,by omega,by omega,?_⟩
  rw [show v+(y-v)=y by omega]
  refine ⟨?_,eq⟩
  rw [T.identity (by omega)]
  have := nonnegative (fun i => digits b (T.V (i+1) y)) n
  omega

end Classification.General.PreBridge
