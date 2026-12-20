import ZeroCycle.Bridge
namespace ZeroCycle.Radix
variable (R : Radix)
local notation "D" => R.D
local notation "b" => R.b

def scale : Nat → Nat
  | 0 => R.k₂
  | r+1 => b^(scale r)

theorem taller (k : Nat) : k<b^k := R.grows k

theorem wide : R.B < R.k₁-1 ∧ 2^(D+5)+4 ≤ R.k₁ := by
  have a := R.k₀_bounds
  have e : b^(R.k₀-1) ≤ R.k₁ := R.scaleGrowth _ (by omega)
  have t : 2*R.B < b^(R.k₀-1) := R.double (by omega : 3<R.k₀-1)

  have m := Nat.pow_le_pow_left (show 2^4 ≤ b by have := R.large;omega) (R.k₀-2)
  have d := R.low
  rw [← Nat.pow_mul] at m
  have u := Nat.pow_le_pow_right (by decide : 0<2) (by unfold k₀;omega : D+1≤4*(R.k₀-2))
  have g := Nat.mul_le_mul_left (b^(R.k₀-2)) R.large
  rw [← Nat.pow_succ,show (R.k₀-2).succ=R.k₀-1 by omega] at g
  have v : 4≤2^(D+1) := Nat.pow_le_pow_right (by decide : 0<2) (by omega : 2≤D+1)
  rw [show D+5=D+1+4 by omega,Nat.pow_add]
  have := R.squareLarge
  have := R.Blarge
  omega

theorem scaleBig (r : Nat) : b^R.B < R.scale r ∧ 100+r ≤ R.scale r := by
  induction r with
  | zero =>
    have h := R.wide
    have u := R.k₁big
    have a : b^(R.k₁-1)≤R.k₂ := R.scaleGrowth _ (by omega)
    have t := R.powStrict h.1
    have := R.linearGrowth (R.k₁-1) (by omega)
    rw [scale]
    omega
  | succ r ih =>
    have := R.grows (R.scale r)
    rw [scale]
    omega

theorem unphasedExp (a : Nat) (ha : b^R.B ≤ a) :
    ∃ V, 2*V≤b^a ∧ R.Rev (2*D) (D*a+2*D) V false := by
  have d := R.low
  have g := Nat.le_mul_of_pos_left a R.dPos
  obtain ⟨j,l,h⟩ := R.unalignedLarge (by omega : b^R.B ≤ D*a+2*D)
  rw [Nat.mul_assoc,show 2*D=D*2 by omega,← Nat.mul_add] at l
  have z : D*(20*j) ≤ D*(a+2) := by rw [Nat.mul_left_comm]; exact l
  have t := Nat.le_of_mul_le_mul_left z R.dPos
  have p := R.pow_pos R.B
  exact ⟨_,Nat.le_of_lt (R.double (by omega)),h⟩

theorem exitExp (a : Nat) (ha : b^R.B ≤ a) :
    ∃ V, 2*V≤b^a ∧ R.Rev (2*D) (D*a+2*D) V true := by
  obtain ⟨v,u,g⟩ := R.unphasedExp a ha
  refine ⟨v,u,?_⟩
  intro c hc
  obtain ⟨f,hf⟩ := g c hc
  exact ⟨f,fun i => ⟨(hf i).1,(hf i).2.1,
    fun x hx _ => (hf i).2.2 _ hx (by intro; contradiction)⟩⟩

theorem bottomSize :
    2*(1+b^R.k₀+b^(2^(D+5))) ≤ R.k₂ := by
  have a := R.k₁big
  have w := R.wide
  have l : b^(R.k₁-1)≤R.k₂ := R.scaleGrowth _ (by omega)
  have p := R.pow_mono (by omega : R.k₀≤R.k₁-2)
  have q := R.pow_mono (by omega : 2^(D+5)≤R.k₁-2)
  have g := Nat.mul_le_mul_left (b^(R.k₁-2)) R.large
  rw [← Nat.pow_succ,show (R.k₁-2).succ=R.k₁-1 by omega] at g
  have := R.pow_pos (R.k₁-2)
  omega

theorem bottomBound :
    ∃ V, 2*V≤2*(D*R.k₂)+R.k₂ ∧ R.Rev D (D*R.k₂+D) V true := by
  have a := R.k₀_bounds
  have d := R.low
  have e := R.square
  have m := Nat.mul_le_mul_left D a.2.1
  rw [Nat.mul_add] at m
  have t : D*R.k₁+1=b^R.k₀ := R.scaleEq _
  have u : D*R.k₂+1=b^R.k₁ := R.scaleEq _
  have p := R.powPivot (C:=(D:Int)+1) (H:=D*R.k₁+D) R.k₀
    (by omega : D*R.k₁+D ≤ b^R.k₀+R.M) (by omega)
    (R.revMono R.bigAligned (by omega) (Nat.le_refl _) (Nat.le_refl _))
  have q := R.powPivot (C:=(D:Int)) (H:=D*R.k₂+D) R.k₁
    (by omega : D*R.k₂+D ≤ b^R.k₁+(D*R.k₁+D)) (by omega) p
  exact ⟨_,by have := R.bottomSize;omega,q⟩

theorem special (r : Nat) :
    ∃ V, 2*V ≤ 2*(D*R.scale r)+R.scale r ∧ R.Rev D (D*R.scale r+D) V true := by
  cases r with
  | zero => exact R.bottomBound
  | succ r =>
    rw [scale]
    let a := R.scale r
    obtain ⟨v,u,g⟩ := R.exitExp a (Nat.le_of_lt (R.scaleBig _).1)
    have d := R.low
    have p := R.base
    have e : R.s (D*b^a)=D := by
      simpa [R.small D (by omega),R.s_zero] using R.prefixSum D a 0 (R.pow_pos a)
    have t := R.pivotRev (C:=(D:Int)) (P:=D*b^a) (H:=D*b^a+D)
      (by omega : D*b^a+D≤D*b^a+(D*a+2*D)) (by
        intro x hx
        have := R.digitUnder (by omega : D≤b) hx
        unfold F
        omega) (by rw [e];exact R.revMono g (by omega) (Nat.le_refl _) (Nat.le_refl _))
    exact ⟨_,by unfold a at *;omega,t⟩

end ZeroCycle.Radix
