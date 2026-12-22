import Classification.OctalFast

namespace Classification.Octal.Early
open Ascend Envelope

/-- For the first three clocks the complement contributes at least
    6m-2 units of net gain as long as the point remains below R. -/
private theorem nearPower {m x : Nat} (hm : 62≤m) (near : 8^m≤x+14*(m+2)) :
    ∃ i z, i≤3 ∧ 8^m≤z ∧ Path 3 0 x i z := by
  suffices go : ∀ n i z, i+n=3 → 8^m≤z+14*(m+2) → 8^m≤z+n*(6*m-2) →
      ∃ j y, j≤3 ∧ 8^m≤y ∧ Path 3 i z j y from go 3 0 x rfl near (by omega)
  intro n
  induction n with
  | zero =>
    intro i z time _ enough
    rw [Nat.zero_mul] at enough
    exact ⟨i,z,by omega,by omega,.refl _ _⟩
  | succ n ih =>
    intro i z time close enough
    rw [Nat.succ_mul n] at enough
    by_cases hit : 8^m≤z
    · exact ⟨i,z,by omega,hit,.refl _ _⟩
    let r := 8^m-1-z
    have hr : r≤49*(m+2) := by unfold r;omega
    have d := Speed.shortDigits (by omega : 64≤m+2) hr
    have g : O.s r+O.s z=7*m := O.complement m z (by change z<8^m;omega)
    have low : O.s i=i := O.small i (by change i<8;omega)
    let w := z+O.s z+3-O.s i
    have eq : w+O.s i=z+O.s z+3 := by unfold w;omega
    have : z+(6*m-2)≤w := by omega
    obtain ⟨j,y,lim,high,p⟩ := ih (i+1) w (by omega) (by omega) (by omega)
    exact ⟨j,y,lim,high,.step eq p⟩

/-- Removing the position prefix R raises the coefficient to four.
    The last hit may carry out of the seven available suffix blocks. -/
theorem nearStart {m x : Nat} (hm : 62≤m) (near : 8^m≤x+14*(m+2))
    (tag : Tagged 1 3 0 0 x) :
    ∃ i y, i≤8^m ∧ 8*8^m≤y ∧ Path 3 0 x i y := by
  obtain ⟨i,z,t,top,path⟩ := nearPower hm near
  have phaseTag := (fromPath path).tagged tag
  have price : 4+O.s 0=3+O.s (8^m) := by
    rw [O.s_zero,show O.s (8^m)=1 from O.powSum m]
  have shifted : Tagged 1 4 0 i (z-8^m) := by
    unfold Tagged at *
    rw [← excessPhase price top,O.s_zero];exact phaseTag
  have div : 64 ∣ 7*8^(m-1) :=
    Nat.dvd_mul_left_of_dvd (Nat.pow_dvd_pow 8 (by omega : 2≤m-1)) 7
  obtain ⟨j,y,b,g,p⟩ := Fast.speed (.inl rfl) div
    (show i≤Fast.delay 1 by change i≤4;omega) shifted
  have eq : 8^m=8*8^(m-1) := by rw [← Nat.pow_succ',show (m-1).succ=m by omega]
  have size : 8≤8^(m-1) := O.pow_mono (by omega : 1≤m-1)
  change j≤7*8^(m-1)+4 at b
  obtain ⟨k,w,lim,high,q⟩ := Speed.translate price
    (by intro u _;simp only [Nat.zero_add,O.s_zero]) (fun _ => GateBound.sevenClock)
    p (show j≤8^m by omega) (show 7*8^m≤y by omega)
  rw [Nat.zero_add] at lim
  rw [Nat.zero_add,Nat.add_sub_of_le top] at q
  exact ⟨k,w,lim,by omega,path.trans q⟩

end Classification.Octal.Early
