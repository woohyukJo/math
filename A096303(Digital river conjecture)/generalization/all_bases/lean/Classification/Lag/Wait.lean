import Classification.Lag.Power

namespace Classification.Octal.Lag
open Ascend Envelope Grid

def allowance (k : Nat) := if k≤14 then 140 else 512

variable {k Y Z U i x j y q : Nat}

/-- The leading prefix has at most three digits. Its predecessor
    gains at most thirteen digit units, including a double carry. -/
private theorem predecessor (lim : Y≤440) : O.s (Y-1)≤O.s Y+13 := by
  have g (v : Nat) (small : v≤440) : O.s v=v/64+((v%64)%8+(v%64)/8) := by
    have e : O.s v=O.s (v/64)+O.s (v%64) := O.splitDigit v 2
    rw [e,O.small (v/64) (by change _<8;omega),digit (x:=v%64) (by omega),sum]
  rw [g (Y-1) (by omega),g Y lim];omega

private theorem inject (hi : k≤64) (lim : Y≤440) (cost : O.s Y+2≤O.s q)
    {z : Nat} (lt : z<Y*8^(k+4)) :
    z+O.s z+3≤Y*8^(k+4)+allowance k+(0+O.s q) := by
  have far : z<8^(k+7) := by
    have v := Nat.mul_le_mul_right (8^(k+4)) (by omega : Y≤512)
    rw [show 8^(k+7)=512*8^(k+4) by
      rw [show k+7=3+(k+4) by omega,Nat.pow_add 8 3]]
    omega
  have d : O.s z≤7*(k+7) := O.lowDigits _ _ far
  unfold allowance
  split
  next short =>
    by_cases near : z+10≤Y*8^(k+4)
    · omega
    have positive : 0<Y := by
      by_cases eq : Y=0
      · rw [eq,Nat.zero_mul] at lt;omega
      omega
    have wide : 4096≤8^(k+4) := O.pow_mono (by omega : 4≤k+4)
    have base : Y*8^(k+4)=(Y-1)*8^(k+4)+8^(k+4) := by
      rw [← Nat.succ_mul,show (Y-1).succ=Y by omega]
    let v := z-(Y-1)*8^(k+4)
    have small : v<8^(k+4) := by unfold v;omega
    have e : O.s ((Y-1)*8^(k+4)+v)=O.s (Y-1)+O.s v := O.prefixSum _ _ _ small
    rw [show (Y-1)*8^(k+4)+v=z by unfold v;omega] at e
    have := predecessor lim
    have : O.s v≤7*(k+4) := O.lowDigits _ _ small
    omega
  omega

/-- Each clock block pays at least two more digit units than the
    position prefix. Thus its excess has effective coefficient at most one. -/
theorem wait (lo : 2≤k) (hi : k≤64) (lim : Y≤440)
    (cost : ∀ q, Z≤q → q<U → O.s Y+2≤O.s q)
    (early : Z*8^(k+2)≤i) (late : j≤U*8^(k+2))
    (small : x≤Y*8^(k+4)) (tag : Tagged 2 3 0 i x) (p : Track 3 0 i x j y)
    (last : j=U*8^(k+2)) : y≤Y*8^(k+4)+allowance k := by
  have ordered := p.time
  by_cases empty : U≤Z
  · have := Nat.mul_le_mul_right (8^(k+2)) empty
    rw [p.same (by omega)];omega
  let n := U-Z-1
  let V := if k≤14 then 1206 else 2*8^7
  have weakWord (d : Nat) : Bound 2 1 d (8^(k+2)) (allowance k) V (allowance k) := by
    by_cases short : k≤14
    · unfold V allowance
      rw [if_pos short,if_pos short]
      exact extendPower (by omega : 4≤k+2) (weak (a:=2) (.inr rfl))
    unfold V allowance
    rw [if_neg short,if_neg short]
    exact longFloor (a:=2) (.inr rfl) (by decide : 3≤3) (by omega : 2*3+10≤k+2) d
  have blocks (t : Nat) (ht : t≤n) :
      Block 2 3 0 (Z*8^(k+2)+t*8^(k+2)) (8^(k+2)) (Y*8^(k+4)+t*0)
        (allowance k) V (allowance k) := by
    rw [← Nat.add_mul,Nat.mul_zero,Nat.add_zero]
    have charge := cost (Z+t) (by omega) (by unfold n at ht;omega)
    have digits : O.s (Y*8^(k+4))=O.s Y := by
      have g : O.s (Y*8^(k+4)+0)=O.s Y+O.s 0 := O.prefixSum _ _ _ (O.pow_pos _)
      simpa only [Nat.add_zero,O.s_zero] using g
    apply Envelope.translate (c':=1) (d':=O.s (Z+t)-(O.s Y+2))
      _ (fun z lt => inject hi lim charge lt) (weakWord _)
    omega
  have b := Envelope.concat (R:=0) (by omega) blocks
  have e : Z*8^(k+2)+(n+1)*8^(k+2)=U*8^(k+2) := by
    rw [← Nat.add_mul,show Z+(n+1)=U by unfold n;omega]
  have endpoint := (b early (Nat.le_trans late (Nat.le_of_eq e.symm)) (Nat.le_trans small (Nat.le_add_right _ _))
    tag p).2 (last.trans e.symm)
  rw [Nat.mul_zero,Nat.zero_add] at endpoint
  exact endpoint

end Classification.Octal.Lag
