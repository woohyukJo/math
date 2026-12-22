import Classification.OctalEarlyLocal
import Classification.OctalEarlyTransfer

namespace Classification.Octal.High
open Ascend Envelope

/-- A unit change in the clock weight replaces coefficient two
    by three, with no change to any position, including a dip. -/
private theorem reclock {B C T i x j y : Nat}
    (eq : ∀ t<T, O.s (C+t)=O.s (B+t)+1)
    (trace : Path 2 i x j y) (lo : B≤i) (hi : j≤B+T) :
    Path 3 (C+(i-B)) x (C+(j-B)) y := by
  induction trace with
  | refl => exact .refl _ _
  | @step i x z j y e next ih =>
    have := next.order
    have g := eq (i-B) (by omega)
    rw [Nat.add_sub_of_le lo] at g
    have tail := ih (by omega) hi
    rw [show C+(i+1-B)=C+(i-B)+1 by omega] at tail
    exact .step (by omega) tail

/-- Run the auxiliary comparison with both origins at q*8^m.
    This gives an actual positive boundary for recovery at clock two. -/
theorem localTwo {m p q i x : Nat} (hm : 3≤m)
    (pair : p=2 ∧ q=64 ∨ p=3 ∧ q=16 ∨ p=2 ∧ q=8)
    (time : i≤2) (top : q*8^m≤x) (tag : Envelope.Tagged 2 3 0 (p*8^m+i) x) :
    ∃ j y, j≤8*8^m ∧ (q+(8-p))*8^m≤y ∧ Ascend.Path 3 (p*8^m+i) x j y := by
  let C := p*8^m
  let B := q*8^m
  let T := (8-p)*8^m
  have big : 512≤8^m := O.pow_mono hm
  have bounds : p<8 ∧ 8≤q ∧ q%8=0 ∧ O.s q≤2 ∧ O.s p=O.s q+1 := by
    rcases pair with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;>
      rw [digEq _ (by decide),digEq _ (by decide)] <;> decide +kernel
  obtain ⟨hp,hq,dvd,weightQ,rel⟩ := bounds
  have digits (n : Nat) : O.s (n*8^m)=O.s n := by
    have g : O.s (n*8^m+0)=O.s n+O.s 0 := O.prefixSum _ m _ (O.pow_pos m)
    simpa only [Nat.add_zero,O.s_zero] using g
  have weight : O.s C=O.s B+1 := by unfold B C;rw [digits,digits];exact rel
  have base : Case 2 2 := ⟨.inr rfl,.inl rfl⟩
  have ph : allowed 2 2 (B+i) x=true := by
    have := residue C
    have := residue B
    have e : phase 2 0 (B+i) x=phase 3 0 (C+i) x := by unfold phase;omega
    rw [Ascend.label base]
    change octLabel (phase 2 0 (B+i) x)=1
    rw [e];exact tag
  have div : 64 ∣ 8^m := Nat.pow_dvd_pow 8 (by omega : 2≤m)
  have bdiv : 64 ∣ B := Nat.dvd_mul_left_of_dvd div q
  have tdiv : 64 ∣ T := Nat.dvd_mul_left_of_dvd div _
  have room : 64≤T := by
    have := Nat.le_mul_of_pos_left (8^m) (by omega : 0<8-p)
    unfold T;omega
  have bpos : 0<B := Nat.mul_pos (by omega : 0<q) (O.pow_pos m)
  let K := O.s (B-1)+1-O.s B
  have carry : 14≤K := by
    have d : 8^3 ∣ B := Nat.dvd_mul_left_of_dvd (Nat.pow_dvd_pow 8 (by omega : 3≤m)) q
    have e := leftDigits d bpos (by decide : 511<8^3)
    rw [digEq 511 (by decide),show dig 511=21 by decide] at e
    have : O.s B=O.s q := digits q
    unfold K;omega
  have bd : Boundary B K := boundary bdiv bpos (by unfold K at *;omega)
  have ready : Ready B (B+i) x :=
    ⟨bdiv,top,.inr ⟨K,bd,carry,by omega,by omega⟩⟩
  obtain ⟨j,y,lim,high,trace⟩ := fromReady base (Nat.dvd_add bdiv tdiv) (by omega) ready ph
  have eq (t : Nat) (lt : t<T) : O.s (C+t)=O.s (B+t)+1 := by
    have lp : t<(8-p%8)*8^m := by rw [Nat.mod_eq_of_lt hp];exact lt
    have lq : t<(8-q%8)*8^m := by
      have := Nat.mul_le_mul_right (8^m) (show 8-p≤8-q%8 by omega)
      unfold T at lt;omega
    have u : O.s (C+t)=O.s p+O.s t := Early.prefixRoom lp
    have v : O.s (B+t)=O.s q+O.s t := Early.prefixRoom lq
    rw [u,v,rel];omega
  have translated := reclock eq trace (by omega) lim
  rw [show B+i-B=i by omega] at translated
  have endClock : C+T=8*8^m := by unfold C T;rw [← Nat.add_mul,Nat.add_sub_of_le (Nat.le_of_lt hp)]
  rw [Nat.add_mul q]
  exact ⟨C+(j-B),y,by omega,high,translated⟩

theorem legTwo {m p q i x : Nat} (hm : 3≤m)
    (pair : p=2 ∧ q=64 ∨ p=3 ∧ q=16 ∨ p=2 ∧ q=8)
    (time : i≤p*8^m) (top : q*8^m≤x) (tag : Envelope.Tagged 2 3 0 i x) :
    ∃ j y, j≤8*8^m ∧ (q+(8-p))*8^m≤y ∧ Ascend.Path 3 i x j y := by
  have since : p/8*8*8^m≤i := by rw [show p/8=0 by omega,Nat.zero_mul];omega
  obtain ⟨t,z,lim,high,past⟩ := Early.transferTwo hm (p:=p) (q:=q)
    (.inr (.inr (.inr (.inr (.inr pair))))) time since top
  obtain ⟨j,y,stop,reach,path⟩ := localTwo hm pair lim high ((fromPath past).tagged tag)
  exact ⟨j,y,stop,reach,past.trans path⟩

end Classification.Octal.High
