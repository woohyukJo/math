import Classification.General.RadixCrossPotential

/-! A failure of a uniform cubic delay gives cofinal polynomial-entry hits. Thus any potential beating the endpoint budget proves the physical exclusion. -/
namespace Classification.General.Radix
namespace Crossing
open Matched

variable {b k h j i m n t r u z w y F K H E L M R Q U W V N d s p q l lo hi : Nat}
  {D A π : Int} {allow : Int → Prop} {x : Nat → Nat}

theorem reaches_of_no_delay (hb : 2≤b)
    (bad : ¬∃ H, ∀ h≥H, SiteTiming.Delay b A allow W M h (h^3+1)) :
    Reaches b W M A allow := by
  obtain ⟨N,small⟩ := SiteTiming.cubic_small hb (b*2)
  refine ⟨2,?_⟩
  intro H
  apply Classical.byContradiction;intro none
  apply bad
  refine ⟨N+H+1,?_⟩
  rintro (_|k) deep
  · omega
  intro l t x τ e π hit low ok phase
  apply Nat.lt_of_not_ge;intro fast
  rw [Nat.add_sub_cancel] at low fast
  have fit := small (k+1) (by omega)
  dsimp only at fit
  rw [Nat.mul_assoc,show b^(k+1)=b*b^k from Nat.pow_succ'] at fit
  have width := Nat.le_of_mul_le_mul_left fit (by omega : 0<b)
  have pos := Nat.pow_pos (n:=3) (by omega : 0<k+1)
  exact none ⟨k,by omega,⟨l,t,x,π,τ,e,hit,ok,phase,by omega,by rw [Nat.succ_mul];omega⟩⟩

theorem Potential.delay {φ : Nat → Nat} (pot : Potential b D allow R φ)
    (hb : 2≤b) (rotate : ∀ k, N≤k → Rotates (b^k) allow) (peak : LinearPeak b D K allow)
    (base : D≤A) (short : W<b)
    (gap : φ ((A-D).toNat+b-1-M)+(M+1)*R<φ ((A-D).toNat+W)) :
    ∃ H, ∀ h≥H, SiteTiming.Delay b A allow W M h (h^3+1) := by
  apply Classical.byContradiction;intro no
  exact Nat.not_le_of_gt gap ((reaches_of_no_delay hb no).total hb rotate peak base short pot)
end Crossing

end Classification.General.Radix
