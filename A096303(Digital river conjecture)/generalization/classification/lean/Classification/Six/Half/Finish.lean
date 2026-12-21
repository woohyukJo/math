import Classification.Six.Half.Checkpoint
import Classification.Six.Half.Turn
import Classification.Six.Exit

namespace Classification.Six.Half

variable {n c a d q i x l : Nat}

/-- A return within six local steps, followed by a possible short
    lag, gives an ordinary unit-speed exit in the translated word. -/
theorem finish (hn : 2≤n) (tag : One.Mark c i x)
    (p : Turn c i x (d*6^n) (q*6^n) 6 0)
    (co : balanced c a d q=true) (mode : a=1 ∨ a=2)
    (clk : clean d l=true) (space : clean q l=true) (pos : 0<l)
    (g : 0<q ∧ q<100 ∧ d<100 ∧ dig d+10≤dig (q-1)+c) :
    Hit c i x (d*6^n+l*6^n) (q*6^n+l*6^n) := by
  obtain ⟨j,v,time,_,r⟩ := p
  have gain : R.s (d*6^n)+20≤R.s (q*6^n-1)+c := by
    rw [prior g.1,scaled,digEq d (by omega),digEq (q-1) (by omega)]
    omega
  have sd := div36 d hn
  have sz : 36≤6^n := R.pow_mono hn
  obtain ⟨t,w,lim,hi,b⟩ := checkpoint mode (Nat.dvd_trans (by decide : 4 ∣ 36) sd)
    sd (div36 q hn) (Nat.mul_pos g.1 (by omega)) (scaleEq n co) gain time (pathMark r tag)
  have h := r.trans b
  apply Hit.pre _ h
  apply transfer hn co clk space (Nat.le_refl _) (Nat.le_refl _) (pathMark h tag)
  intro m
  have : 36≤l*6^n := Nat.le_trans sz (Nat.le_mul_of_pos_left _ pos)
  exact Six.exit (by unfold Mode;omega) (tagged m) (div36 l hn) (by omega) hi

end Classification.Six.Half
