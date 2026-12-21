import Classification.Reverse

namespace Classification.Reverse
open ZeroCycle.Short
variable (R : Radix)
local notation "b" => R.b
local notation "D" => R.D

/-- Split H after the first r digits, rounding down. Only the high
    digits of the pivot increase the coefficient. -/
theorem truncate {H C t r : Nat} (size : H<b^(t+r))
    (room : D*(t+r)+C≤b^t) (bound : R.Rev ((C+D*r:Nat):Int) (b^t) (b^(t+1)) false) :
    R.Rev C H (H+b^(t+1)) false := by
  let q := H/b^t
  let K := q*b^t
  have qsmall : q<b^r := by
    apply (Nat.div_lt_iff_lt_mul (R.pow_pos _)).mpr
    rw [← Nat.pow_add,Nat.add_comm r];exact size
  have g : R.s K≤D*r := by
    have e : R.s K=R.s q := by
      simpa only [Nat.add_zero,R.s_zero] using R.prefixSum q t 0 (R.pow_pos _)
    rw [e];exact R.lowDigits _ _ qsmall
  have sum : K+H%b^t=H := by
    unfold K q
    rw [Nat.mul_comm,Nat.div_add_mod]
  have below : K≤H := Nat.le_trans (Nat.le_add_right _ _) (Nat.le_of_eq sum)
  have := Nat.mod_lt H (R.pow_pos t)
  have cap : R.Rev ((C:Int)+R.s K) (b^t) (b^(t+1)) false :=
    R.revMono bound (by omega) (by omega) (by omega)
  have cover : ∀ x<K, (R.F x:Int)+C≤(K:Int)+(b^t:Nat) := by
    intro x hx
    have := R.lowDigits (t+r) x (by omega)
    unfold Radix.F;omega
  have pivot := R.pivotRev (H:=H) (by omega) cover cap
  exact R.revMono pivot (by omega) (by omega) (by omega)

/-- For every fixed coefficient bound and precision, the excess
    is at most H/b^q once H is sufficiently large. -/
theorem sharp (C q : Nat) :
    ∃ H₀, ∀ H≥H₀, ∃ E, b^q*E≤H ∧ R.Rev C H (H+E) false := by
  let r := q+2
  obtain ⟨T,power⟩ := powerBound R (C+D*r)
  refine ⟨b^(T+C+2*r+6),?_⟩
  intro H hH
  obtain ⟨m,lo,hi⟩ := R.ilog H (Nat.lt_of_lt_of_le (R.pow_pos _) hH)
  have long : T+C+2*r+6≤m := by
    by_cases small : m<T+C+2*r+6
    · have := R.pow_mono (show m+1≤T+C+2*r+6 from small);omega
    omega
  let t := m+1-r
  have big : T+C+r+6≤t := by unfold t;omega
  have eq : t+r=m+1 := by unfold t;omega
  have room : D*(t+r)+C≤b^t := by
    have := growth R t (by omega)
    have := Nat.mul_le_mul_right (t+r) R.maxD
    omega
  refine ⟨b^(t+1),?_,truncate R (r:=r) (by rw [eq];exact hi) room (power t (by omega))⟩
  rw [← Nat.pow_add,show q+(t+1)=m by unfold r at eq;omega]
  exact lo

/-- Uniform version of the signed lower bound on every row before
    leaving the physical block. The negative magnitude is -1-w. -/
theorem signed (q : Nat) : ∃ h₀, ∀ h≥h₀, ∃ E, b^q*E≤D*h ∧
    ∀ a u i r w, D*h+a≤b^h → u≤b^h+D*h → i<b^h →
    Clock.Run R h a u i r w → -1-w≤(D*h+E:Nat) := by
  obtain ⟨T,g⟩ := sharp R (2*D) q
  refine ⟨T,?_⟩
  intro h ht
  obtain ⟨E,lim,rev⟩ := g (D*h) (Nat.le_trans ht (Nat.le_mul_of_pos_left _ R.dPos))
  exact ⟨E,lim,fun _ _ _ _ _ fit init hi p =>
    Clock.below R fit init (R.revMono rev (by omega) (by omega) (Nat.le_refl _)) p hi⟩

end Classification.Reverse
