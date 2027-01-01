import Classification.General.PreFamilyRange

/-! Advance the time and space prefixes together. The spatial prefix is q units ahead, so the new price is g+q throughout a cell, on both sides of the position cut. -/
namespace Classification.General.PreFast
open Matched PreTag
variable {b g k n l m i j J V K L d w t lo u v R M H s r q a T W S f : Nat}
  {allow : Int → Prop} {p π : Int} {x y : Nat → Nat}

namespace March

def z (b k j q : Nat) (x : Nat → Nat) (t : Nat) :=
  (x (j*b^k+t):Int)-↑((j+q)*b^(k+1):Nat)

structure Segment (b k g j q : Nat) (p : Int) (x : Nat → Nat) : Prop where
  hb : 2≤b
  cost : 1≤g+q
  digit : j+q≤b
  clock : j<b
  norm : Chart.Normal b g ⟨j*b^k,x (j*b^k)⟩ p
  path : ExactPortion b g (j*b^k) ((j+1)*b^k) x

namespace Segment
variable (h : Segment b k g j q p x)
include h

theorem norm0 : Chart.Normal b (g+q:Nat) ⟨0,z b k j q x 0⟩ ((2:Int)^(j*b^k)*p) := by
  have e := h.norm
  unfold Chart.Normal at e ⊢
  simp only [Int.pow_zero,Int.one_mul,z,Nat.add_zero]
  rw [← e,Int.emod_eq_emod_iff_emod_sub_eq_zero]
  apply Int.emod_eq_zero_of_dvd
  have shift (d m : Nat) : (↑(b-1:Nat):Int) ∣ ↑(d*b^m:Nat)-(d:Int) := by
    apply Int.dvd_of_emod_eq_zero
    rw [← Int.emod_eq_emod_iff_emod_sub_eq_zero,← Int.ofNat_emod,← Int.ofNat_emod,
      ← digits_mod h.hb,digits_shift h.hb,digits_mod h.hb]
  have w := Int.dvd_sub (shift j k) (shift (j+q) (k+1))
  simp only [Chart.phase]
  rwa [show (x (j*b^k):Int)-↑((j+q)*b^(k+1):Nat)-↑(0:Nat)+↑(g+q:Nat)-1-
    (↑(x (j*b^k))-↑(j*b^k:Nat)+↑g-1)=(↑(j*b^k:Nat):Int)-↑j-
    (↑((j+q)*b^(k+1):Nat)-↑(j+q:Nat)) by omega]

theorem update (tlt : t<b^k) :
    z b k j q x (t+1)=z b k j q x t+↑(digits b (x (j*b^k+t)))+g-j-↑(digits b t) := by
  have small := h.clock
  have digits' := digits_prefix h.hb j k t tlt
  rw [digits_small h.hb j (by omega)] at digits'
  have step := h.path (j*b^k+t) (by omega) (by rw [Nat.succ_mul];omega)
  rw [Chart.positive,digits'] at step
  unfold z
  rw [← Nat.add_assoc];omega

theorem below (floor : -↑(b^(k+1):Nat) ≤ z b k j q x t)
    (low : z b k j q x t<0) :
    digits b (x (j*b^k+t))+digits b (-1-z b k j q x t).toNat+1=
      (j+q)+(b-1)*(k+1) := by
  let v := (-1-z b k j q x t).toNat
  have e : x (j*b^k+t)+1+v=(j+q)*b^(k+1) := by unfold v;unfold z at low ⊢;omega
  have pos : 0<j+q := by
    by_cases zero : j+q=0
    · rw [zero,Nat.zero_mul] at e;omega
    omega
  have split : (j+q)*b^(k+1)=(j+q-1)*b^(k+1)+b^(k+1) := by
    rw [← Nat.succ_mul,Nat.succ_eq_add_one,Nat.sub_add_cancel pos]
  have lt : v<b^(k+1) := by unfold v;omega
  have hi := digits_prefix h.hb (j+q-1) (k+1) (b^(k+1)-1-v) (by omega)
  rw [digits_small h.hb (j+q-1) (by have := h.digit;omega),
    show (j+q-1)*b^(k+1)+(b^(k+1)-1-v)=x (j*b^k+t) by omega] at hi
  have := digits_complement h.hb (k+1) v lt
  change digits b (x (j*b^k+t))+digits b v+1=_
  omega
end Segment
end March

end Classification.General.PreFast
