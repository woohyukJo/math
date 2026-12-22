import Classification.OctalEarlyLocal
import Classification.OctalEarlyHold
import Classification.OctalEarlyTransfer
import Classification.OctalEarlyBase
import Classification.OctalFourth

namespace Classification.Octal.Early
open Ascend Envelope

variable {m p q i x c : Nat}

theorem pref (p m : Nat) : O.s (p*8^m)=O.s p := by
  have g : O.s (p*8^m+0)=O.s p+O.s 0 := O.prefixSum p m _ (O.pow_pos m)
  simpa only [Nat.add_zero,O.s_zero] using g

theorem translated {I B : Nat} (eq : c+O.s I=3+O.s B)
    (top : B≤x) (tag : Tagged 1 3 0 (I+i) x) :
    Tagged 1 c 0 i (x-B) := by
  have := residue I
  have := residue B
  have e : phase 3 0 (I+i) x=phase c 0 i (x-B) := by unfold phase;omega
  unfold Tagged at *
  rw [← e];exact tag

theorem quick (hm : 4≤m) (pair : p=8 ∧ q=9 ∨ p=2 ∧ q=3 ∨ p=1 ∧ q=2)
    (top : q*8^m≤x) (tag : Tagged 1 3 0 (p*8^m) x) :
    ∃ j y, j≤(p+1)*8^m ∧ (q+(8-q%8))*8^m≤y ∧ Path 3 (p*8^m) x j y := by
  have price : 4+O.s (p*8^m)=3+O.s (q*8^m) := by
    rw [pref,pref,digit (x:=p) (by omega),digit (x:=q) (by omega),sum,sum];omega
  have localTag := translated (i:=0) price top tag
  let H := (8-q%8)*8^(m-1)
  have div : 64 ∣ H := Nat.dvd_mul_left_of_dvd
    (Nat.pow_dvd_pow 8 (by omega : 2≤m-1)) _
  obtain ⟨j,y,lim,high,path⟩ := Fast.speed (.inl rfl) div (by decide : 0≤Fast.delay 1) localTag
  have size : 512≤8^(m-1) := O.pow_mono (by omega : 3≤m-1)
  have r : 8*8^(m-1)=8^m := by rw [← Nat.pow_succ',show (m-1).succ=m by omega]
  have cap := Nat.mul_le_mul_right (8^(m-1)) (by omega : 8-q%8≤7)
  change j≤H+4 at lim
  have stop : j≤8^m := by unfold H at lim;omega
  unfold H at high
  rw [Nat.mul_left_comm 8,r] at high
  have useTime (t : Nat) (lt : t<8^m) : O.s (p*8^m+t)=O.s (p*8^m)+O.s t :=
    Speed.prefixDigits (Nat.dvd_mul_left _ _) lt
  have usePos (z : Nat) (lt : z<(8-q%8)*8^m) :
      O.s (q*8^m+z)=O.s (q*8^m)+O.s z := by rw [prefixRoom lt,pref]
  obtain ⟨k,w,t,u,b⟩ := Speed.translate price useTime usePos path stop high
  rw [Nat.add_zero,Nat.add_sub_of_le top] at b
  rw [Nat.succ_mul p,Nat.add_mul q]
  exact ⟨k,w,t,u,b⟩

def Claim (m : Nat) := ∀ i x, i≤3 → Tagged 1 3 0 i x →
  ∃ j y, j≤3*8^(m-1) ∧ 8^m≤y ∧ Path 3 i x j y

theorem copy (pair : p=9 ∧ q=16 ∨ p=1 ∧ q=8) (old : Claim (m+1))
    (time : i≤3) (top : q*8^m≤x) (tag : Tagged 1 3 0 (p*8^m+i) x) :
    ∃ j y, j≤(p+3)*8^m ∧ (q+8)*8^m≤y ∧ Path 3 (p*8^m+i) x j y := by
  have price : 3+O.s (p*8^m)=3+O.s (q*8^m) := by
    rw [pref,pref,digit (x:=p) (by omega),digit (x:=q) (by omega),sum,sum];omega
  obtain ⟨j,y,lim,high,path⟩ := old _ _ time (translated price top tag)
  rw [show m+1-1=m by omega] at lim
  rw [Nat.pow_succ'] at high
  have useTime (t : Nat) (lt : t<3*8^m) : O.s (p*8^m+t)=O.s (p*8^m)+O.s t := by
    rw [prefixRoom (p:=p) (m:=m) (t:=t) (by rw [show 8-p%8=7 by omega];omega),pref]
  have usePos (z : Nat) (lt : z<8*8^m) :
      O.s (q*8^m+z)=O.s (q*8^m)+O.s z := by
    rw [prefixRoom (p:=q) (m:=m) (t:=z) (by rw [show 8-q%8=8 by omega];exact lt),pref]
  obtain ⟨k,w,t,u,b⟩ := Speed.translate price useTime usePos path lim high
  rw [Nat.add_sub_of_le top] at b
  rw [Nat.add_mul p,Nat.add_mul q]
  exact ⟨k,w,t,u,b⟩

end Classification.Octal.Early
