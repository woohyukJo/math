import Classification.OctalHighHold
import Classification.OctalDoubleSpeed
import Classification.OctalEarlyCopy

namespace Classification.Octal.High
open Ascend Speed Envelope
variable {m x : Nat}

theorem recover (hm : 4≤m) (near : Near m (6*8^m) x) :
    ∃ j y, j≤9 ∧ 6*8^m≤y ∧ Path 3 0 x j y := by
  let B := 6*8^m
  obtain ⟨V,S,b,size,digits,slack⟩ := near
  have big : 4096≤8^m := O.pow_mono hm
  let gain := 7*m-S
  have dec : S+gain=7*m ∧ V<9*gain := by unfold gain;omega
  have db : O.s (B-1)=5+7*m := by
    rw [boundaryDigits 6 m (by decide),O.small 5 (by decide)]
  suffices run : ∀ n i z, i+n=9 → B≤z+1+V → B≤z+n*gain →
      ∃ j y, j≤9 ∧ B≤y ∧ Path 3 i z j y from
    run 9 0 x rfl b (by unfold B;omega)
  intro n
  induction n with
  | zero =>
    intro i z time _ low
    rw [Nat.zero_mul] at low
    exact ⟨_,_,by omega,by omega,.refl _ _⟩
  | succ n ih =>
    intro i z time low budget
    by_cases done : B≤z
    · exact ⟨_,_,by omega,done,.refl _ _⟩
    rw [Nat.succ_mul] at budget
    let r := B-1-z
    have le : r≤V := by unfold r;omega
    have d := leftDigits (Nat.dvd_mul_left (8^m) 6) (by omega) (show r<8^m by omega)
    change O.s (B-1-r)+O.s r=O.s (B-1) at d
    rw [show B-1-r=z by unfold r;omega] at d
    have := digits r le
    have : O.s i≤7 := O.lowInclusive (u:=1) (by decide) (by change i≤8;omega)
    let w := z+O.s z+3-O.s i
    have eq : w+O.s i=z+O.s z+3 := by unfold w;omega
    obtain ⟨j,y,h,t,p⟩ := ih (i+1) w (by omega) (by omega) (by omega)
    exact ⟨_,_,h,t,.step eq p⟩

theorem start (hm : 3≤m) (near : Near (m+1) (6*8^(m+1)) x) :
    ∃ j y, j≤2*8^m ∧ 64*8^m≤y ∧ Path 3 0 x j y := by
  obtain ⟨i,v,lim,high,g⟩ := recover (by omega) near
  let B := 6*8^(m+1)
  obtain ⟨j,w,t,u,path⟩ := twice (by decide : 8≤9) (by omega : 3≤m) lim (v-B)
  have pos (z : Nat) (lt : z<8*(2*8^m)) : O.s (B+z)=O.s B+O.s z := by
    have sz : z<(8-6%8)*8^(m+1) := by rw [Nat.pow_succ',show 8-6%8=2 by decide];omega
    rw [Early.pref 6 (m+1)];exact Early.prefixRoom sz
  have price : 9+O.s 0=3+O.s B := by
    rw [Early.pref 6 (m+1),O.small 6 (by decide),O.s_zero]
  obtain ⟨l,z,stop,hit,r⟩ := Speed.translate price (by intros;simp [O.s_zero]) pos path t u
  rw [Nat.zero_add,Nat.add_sub_of_le high] at r
  unfold B at hit
  rw [Nat.pow_succ'] at hit
  exact ⟨l,z,by omega,by omega,g.trans r⟩

end Classification.Octal.High
