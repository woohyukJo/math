import Classification.Six.Signed.Frame
import Classification.Six.Signed.Digits

namespace Classification.Six.Signed

variable {k K e : Nat} {y : Nat → Int}

/-- On the first two steps an excess z above 5N gains s(z)+s(i)−5k.
    The frame confines z to a suffix with digit sum at most k/4. -/
private theorem highStep (hk : 259≤k)
    (g : Frame K e (5*6^k) (5*k+k/2) (11*6^k) y)
    {i : Nat} (time : i≤1) (hi : ((5*6^k:Nat):Int)≤y (6*6^k-i)) :
    ((5*6^k:Nat):Int)≤y (6*6^k-(i+1))+(5*k:Nat) ∧
    y (6*6^k-(i+1))+(5*k:Nat)≤y (6*6^k-i)+(k/4:Nat)+1 := by
  have big : 300*k+600<6^k := Reverse.growth R _ (by omega)
  have bound := g.high (6*6^k-i) (by omega)
  let z := (y (6*6^k-i)-(5*6^k:Nat)).toNat
  have size : z≤5*k+k/2 := by unfold z;omega
  have value : (y (6*6^k-i)).toNat=5*6^k+z := by unfold z;omega
  have short : 300*(k/20)+600<6^(k/20) := Reverse.growth R _ (by omega)
  have digits : R.s z≤5*(k/20) := R.lowDigits _ _ (by change z<6^(k/20);omega)
  have split : R.s (5*6^k+z)=R.s 5+R.s z := R.prefixSum _ k _ (by change z<6^k;omega)
  rw [R.small 5 (by decide)] at split
  have clock := wordDigit (.inr ⟨rfl,.inl rfl⟩) (by omega : i<5*6^k)
  rw [R.small i (by change i<6;omega)] at clock
  have stepEq := g.tick (6*6^k-(i+1)) (by omega)
  rw [step,Nat.add_sub_cancel,show 6*6^k-(i+1)+1=6*6^k-i by omega,
    if_pos (by omega : 0≤y (6*6^k-i)),value,split,show 6*6^k-(i+1)=6*6^k-1-i by omega] at stepEq
  rw [show 6*6^k-(i+1)=6*6^k-1-i by omega]
  omega

private theorem resetStep (hk : 259≤k)
    (par : (K=5*6^k-1 ∧ e=0) ∨ (K=5*6^k+55 ∧ e=1))
    (g : Frame K e (5*6^k) (5*k+k/2) (11*6^k) y) (neg : y (6*6^k) = -1) :
    ((5*6^k:Nat):Int)≤y (6*6^k-1)+(5*k+7:Nat) ∧
    y (6*6^k-1)≤((5*6^k+k:Nat):Int) := by
  have big : 300*k+600<6^k := Reverse.growth R _ (by omega)
  have h := g.tick (6*6^k-1) (by omega)
  rw [step,show 6*6^k-1+1=6*6^k by omega,neg,if_neg (by decide : ¬0≤(-1:Int)),
    show (-1-(-1:Int)).toNat=0 by decide,R.s_zero] at h
  rcases par with ⟨eq,rfl⟩|⟨eq,rfl⟩
  · have cost := wordDigit (.inr ⟨rfl,.inl rfl⟩) (by omega : 0<5*6^k)
    rw [Nat.sub_zero,R.s_zero] at cost
    rw [Nat.add_zero (6*6^k-1)] at h
    omega
  have cost : R.s (6*6^k)=1 := by rw [← Nat.pow_succ'];exact R.powSum _
  rw [show 6*6^k-1+1=6*6^k by omega,cost] at h
  omega

theorem checkpoint (hk : 259≤k)
    (par : (K=5*6^k-1 ∧ e=0) ∨ (K=5*6^k+55 ∧ e=1))
    (g : Frame K e (5*6^k) (5*k+k/2) (11*6^k) y)
    (gap : y (6*6^k) = -1 ∨ (3*6^(k-2):Nat) ≤ y (6*6^k)+1) :
    ∃ i x : Nat, i≤2 ∧ i≤x ∧ x+3*6^(k-2)≤5*6^k ∧
      y (6*6^k-i)+(x:Int)+1=(5*6^k:Nat) := by
  have big : 300*k+600<6^k := Reverse.growth R _ (by omega)
  have pow : 6^k=36*6^(k-2) := by
    change _=6^2*6^(k-2)
    rw [← Nat.pow_add,Nat.add_sub_of_le (by omega : 2≤k)]
  by_cases early : y (6*6^k)<((5*6^k:Nat):Int) ∧ y (6*6^k)≠-1
  · let x := ((5*6^k:Nat)-1-y (6*6^k):Int).toNat
    refine ⟨0,x,by decide,Nat.zero_le _,by unfold x;omega,?_⟩
    rw [Nat.sub_zero];unfold x;omega
  have first : ((5*6^k:Nat):Int)≤y (6*6^k-1)+(5*k+7:Nat) ∧
      y (6*6^k-1)≤((5*6^k+k:Nat):Int) := by
    by_cases neg : y (6*6^k) = -1
    · exact resetStep hk par g neg
    have high := highStep hk g (by decide : 0≤1) (by rw [Nat.sub_zero];omega)
    rw [Nat.sub_zero,show 0+1=1 by decide] at high
    have := g.high (6*6^k) (by omega)
    omega
  by_cases mid : y (6*6^k-1)<((5*6^k:Nat):Int)
  · let x := ((5*6^k:Nat)-1-y (6*6^k-1):Int).toNat
    have eq : y (6*6^k-1)+(x:Int)+1=(5*6^k:Nat) := by unfold x;omega
    have ph : Tagged 1 1 0 1 x := wordPhase (by omega : 2≤k)
      (by omega : 6*6^k-1+1=6*6^k) eq (by decide) (g.stamp _ (by omega))
    have pos : 1≤x := by
      by_cases zero : x=0
      · rw [zero] at ph
        exact False.elim ((by unfold Tagged Six.phase side;decide : ¬Tagged 1 1 0 1 0) ph)
      omega
    exact ⟨1,x,by decide,pos,by omega,eq⟩
  have second := highStep hk g (by decide : 1≤1) (by omega)
  rw [show 1+1=2 by decide] at second
  let x := ((5*6^k:Nat)-1-y (6*6^k-2):Int).toNat
  exact ⟨2,x,by decide,by unfold x;omega,by unfold x;omega,by unfold x;omega⟩

end Classification.Six.Signed
