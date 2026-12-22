import Classification.Lag.Dictionary
import Classification.Lag.Local

namespace Classification.Octal.Lag
open Envelope

def trail (Y W : Nat) : Nat → Nat → Nat → Bool
  | 0,_,H => decide (H≤W)
  | n+1,t,H =>
    let b := 31+dig Y-dig t
    let w := lookup H b
    decide (dig t≤31+dig Y) && (input w==H) && (coeff w==b) &&
      trail Y W n (t+1) (result w)

theorem along {Y W n t H i x y : Nat} (lim : Y<4096)
    (stop : t+n<32768) (low : 64≤H) (check : trail Y W n t H=true)
    (lo : t*64≤i) (entry : x≤4096*Y+64 ∨ i=t*64 ∧ x≤4096*Y+H)
    (tag : Tagged 2 3 0 i x) (path : Track 3 0 i x ((t+n)*64) y) :
    y≤4096*Y+W := by
  induction n generalizing t H i x with
  | zero =>
    rw [trail,decide_eq_true_eq] at check
    have := path.time
    rw [path.same (by omega)]
    omega
  | succ n ih =>
    simp only [trail,Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq] at check
    obtain ⟨⟨⟨small,e⟩,f⟩,next⟩ := check
    let b := 31+dig Y-dig t
    have price : b+O.s t=3+O.s Y+28 := by
      rw [digEq t (by omega),digEq Y (by omega)];unfold b;omega
    obtain ⟨size,g⟩ := lookupWord price low e f
    rw [show t+n.succ=t+1+n by omega] at path
    by_cases late : (t+1)*64≤i
    · exact ih (by omega) size next late (.inl (by omega)) tag path
    obtain ⟨z,p,q⟩ := path.cutAt (by omega : i≤(t+1)*64) (by omega)
    have a := localWord lim low size g lo (by omega : (t+1)*64=t*64+64) entry tag p
    exact ih (by omega) size next (Nat.le_refl _) (.inr ⟨rfl,a⟩) (p.tagged tag) q

end Classification.Octal.Lag
