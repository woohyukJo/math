import Classification.OctalTrack

namespace Classification.Octal.Envelope

variable {a c d i j x y k : Nat}

/-- Reduce the extra clock cost d by translating the position by d mod 7.
    A path ending above the translation has stayed above it throughout. -/
theorem shiftPhase (le : d%7≤x) :
    phase c (k+d) i x=phase c k i (x-d%7) := by
  unfold phase;omega

theorem shiftPath (hc : c≤1) (p : Track c (k+d) i x j y) (last : d%7≤y) :
    d%7≤x ∧ Track c k i (x-d%7) j (y-d%7) := by
  induction p with
  | start => exact ⟨last,.start⟩
  | @step t v w prev le e ih =>
    have below : d%7≤d := Nat.mod_le _ _
    have input : d%7≤v := by have := O.s_self v;omega
    have digits := O.addSmall (v-d%7) (d%7)
    rw [Nat.sub_add_cancel input] at digits
    obtain ⟨bound,path⟩ := ih input
    rw [shiftPhase last,shiftPhase input] at e
    exact ⟨bound,.step path (by omega) e⟩

theorem previous {n : Nat} (p : Track c d i x n y) (eq : n=j+1) (lt : i<n) :
    ∃ z, Track c d i x j z ∧ y+O.s j+d≤z+O.s z+c ∧
      phase c d (j+1) y=2*phase c d j z%7 := by
  cases p with
  | start => omega
  | step t h q =>
    cases Nat.succ.inj eq
    exact ⟨_,t,h,q⟩

theorem originPhase (Q n d c i x : Nat) :
    phase c d (Q*8^n+i) x=phase c (d+O.s Q) i x := by
  have r := multiple Q n 0
  rw [Nat.pow_zero,Nat.mul_one] at r
  unfold phase;omega

/-- A prefix removed from the clock contributes only its digit sum.
    Here j is the local output clock. -/
theorem removeClock {Q n : Nat}
    (p : Track c d (Q*8^n+i) x (Q*8^n+j) y) (lim : j≤8^n) :
    Track c (d+O.s Q) i x j y := by
  induction j generalizing y with
  | zero =>
    have := p.time
    have t : i=0 := by omega
    subst i
    rw [p.same rfl]
    exact .start
  | succ j ih =>
    by_cases eq : i=j+1
    · subst i;rw [p.same rfl];exact .start
    rw [← Nat.add_assoc] at p
    have := p.time
    obtain ⟨v,past,le,e⟩ := previous p rfl (by omega)
    have g : O.s (Q*8^n+j)=O.s Q+O.s j := O.prefixSum Q n j lim
    rw [g] at le
    rw [Nat.add_assoc (Q*8^n) j 1,originPhase,originPhase] at e
    exact .step (ih past (by omega)) (by omega) e

end Classification.Octal.Envelope
