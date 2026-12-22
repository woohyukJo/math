import Classification.OctalNoMiddle

namespace Classification.Octal.Early
open Ascend Envelope

/-- The prefix contributes its full digit sum until the next multiple
    of eight in that prefix. -/
theorem prefixRoom {p m t : Nat} (lt : t<(8-p%8)*8^m) :
    O.s (p*8^m+t)=O.s p+O.s t := by
  let b := t/8^m
  have small : b<8-p%8 := (Nat.div_lt_iff_lt_mul (O.pow_pos m)).mpr lt
  have low : p%8+b<8 := by omega
  have add : O.s (p+b)=O.s p+b := by
    have e : O.s p=O.s (p/8)+p%8 := O.s_div _
    have digit : O.s (8*(p/8)+(p%8+b))=O.s (p/8)+(p%8+b) := O.digit _ _ low
    rw [show p+b=8*(p/8)+(p%8+b) by omega,digit,e,Nat.add_assoc]
  have split : O.s t=O.s b+O.s (t%8^m) := O.splitDigit t m
  have part : O.s ((p+b)*8^m+t%8^m)=O.s (p+b)+O.s (t%8^m) :=
    O.prefixSum _ m _ (Nat.mod_lt _ (O.pow_pos _))
  have id : (p+b)*8^m+t%8^m=p*8^m+t := by
    unfold b
    rw [Nat.add_mul,Nat.mul_comm (t/8^m),Nat.add_assoc,Nat.div_add_mod]
  rw [id,add] at part
  rw [part,split,O.small b (by change b<8;omega),Nat.add_assoc]

/-- Replace the clock origin B by C while retaining all positions.
    This includes any temporary position below B. -/
private theorem reclock {B C T i x j y : Nat}
    (eq : ∀ t<T, O.s (C+t)=O.s (B+t)+2)
    (trace : Path 1 i x j y) (lo : B≤i) (hi : j≤B+T) :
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

/-- On the common clock and position origin B, the 64-step lemma
    handles a dip and its repair, then the aligned lower bound applies. -/
private theorem onBoundary {B T i x : Nat} (div : 64 ∣ B) (big : 0<B)
    (carry : O.s B+14≤O.s (B-1)+1)
    (align : 64 ∣ T) (room : 64≤T)
    (time : i≤3) (top : B≤x) (ph : allowed 1 1 (B+i) x=true) :
    ∃ j y, j≤B+T ∧ B+T≤y ∧ Path 1 (B+i) x j y := by
  let K := O.s (B-1)+1-O.s B
  have bd : Boundary B K := boundary div big (by unfold K;omega)
  have base : Case 1 1 := ⟨.inl rfl,.inl rfl⟩
  have localTag : allowed 1 1 i (x-B)=true :=
    Ascend.shift (C:=B) (by rw [Nat.add_sub_of_le top];exact ph)
  obtain ⟨k,z,lim,high,beginPath⟩ := Ascend.aligned base bd (by unfold K;omega)
    (by omega) (by intro;omega) localTag
  rw [Nat.add_sub_of_le top] at beginPath
  have now : Ready (B+64) k z :=
    ⟨Nat.dvd_add div (Nat.dvd_refl _),high,.inl lim⟩
  obtain ⟨j,y,t,h,p⟩ := fromReady base (Nat.dvd_add div align)
    (by omega) now (beginPath.phase base ph)
  exact ⟨j,y,t,h,beginPath.trans p⟩

theorem localOne {m p q i x : Nat} (hm : 4≤m)
    (pair : p=3 ∧ q=8 ∨ p=12 ∧ q=24 ∨ p=4 ∧ q=16)
    (time : i≤3) (top : q*8^m≤x) (tag : Tagged 1 3 0 (p*8^m+i) x) :
    ∃ j y, j≤(p+(8-p%8))*8^m ∧ (q+(8-p%8))*8^m≤y ∧ Path 3 (p*8^m+i) x j y := by
  let C := p*8^m
  let B := q*8^m
  let T := (8-p%8)*8^m
  have big : 4096≤8^m := O.pow_mono hm
  have bounds : 8≤q ∧ q%8=0 ∧ O.s q≤3 ∧ O.s p=O.s q+2 := by
    rcases pair with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;>
      rw [digEq _ (by decide),digEq _ (by decide)] <;> decide +kernel
  have digits (n : Nat) : O.s (n*8^m)=O.s n := by
    have g : O.s (n*8^m+0)=O.s n+O.s 0 := O.prefixSum _ m _ (O.pow_pos m)
    simpa only [Nat.add_zero,O.s_zero] using g
  have weight : O.s C=O.s B+2 := by unfold B C;rw [digits,digits];exact bounds.2.2.2
  have ph : allowed 1 1 (B+i) x=true := by
    have := residue C
    have := residue B
    have e : phase 1 0 (B+i) x=phase 3 0 (C+i) x := by unfold phase;omega
    rw [Ascend.label (show Case 1 1 from ⟨.inl rfl,.inl rfl⟩)]
    change octLabel (phase 1 0 (B+i) x)=3
    rw [e];exact tag
  have div : 64 ∣ 8^m := Nat.pow_dvd_pow 8 (by omega : 2≤m)
  have bdiv : 64 ∣ B := Nat.dvd_mul_left_of_dvd div q
  have tdiv : 64 ∣ T := Nat.dvd_mul_left_of_dvd div _
  have room : 64≤T := by
    have := Nat.le_mul_of_pos_left (8^m) (by omega : 0<8-p%8)
    unfold T;omega
  have bpos : 0<B := Nat.mul_pos (by omega : 0<q) (O.pow_pos m)
  have carry : O.s B+14≤O.s (B-1)+1 := by
    have d : 8^3 ∣ B := Nat.dvd_mul_left_of_dvd (Nat.pow_dvd_pow 8 (by omega : 3≤m)) q
    have e := leftDigits d bpos (by decide : 511<8^3)
    rw [digEq 511 (by decide),show dig 511=21 by decide] at e
    have : O.s B=O.s q := digits q
    omega
  obtain ⟨j,y,lim,high,trace⟩ := onBoundary bdiv bpos carry tdiv room time top ph
  have eq (t : Nat) (lt : t<T) : O.s (C+t)=O.s (B+t)+2 := by
    have lq : t<(8-q%8)*8^m := by
      have := Nat.mul_le_mul_right (8^m) (show 8-p%8≤8-q%8 by omega)
      unfold T at lt;omega
    have u : O.s (C+t)=O.s p+O.s t := prefixRoom lt
    have v : O.s (B+t)=O.s q+O.s t := prefixRoom lq
    rw [u,v,bounds.2.2.2];omega
  have translated := reclock eq trace (by omega) lim
  rw [show B+i-B=i by omega] at translated
  rw [Nat.add_mul p,Nat.add_mul q]
  exact ⟨C+(j-B),y,by change _≤C+T;omega,high,translated⟩

end Classification.Octal.Early
