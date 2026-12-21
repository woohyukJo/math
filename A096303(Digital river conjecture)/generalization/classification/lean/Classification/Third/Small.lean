import Classification.Third.Prefix
import Classification.Third.Base
import Classification.Third.Tail

namespace Classification.Octal.Third
open Ascend Envelope

variable {i x y n : Nat}

theorem firstWord (small : x≤140) (tag : Tagged 1 1 0 i x)
    (path : Path 1 i x 4096 y) (avoid : Avoid 4096 i x) : y≤140 := by
  by_cases late : 512≤i
  · exact tail late small tag path
  obtain ⟨z,p,q⟩ := Timing.cutPath path (by omega : i≤512) (by decide)
  have g := base small tag p (restrict avoid (by decide))
  exact tail (Nat.le_refl _) g ((fromPath p).tagged tag) q

theorem later (hn : 5≤n) (time : 4096≤i) (small : x≤140)
    (tag : Tagged 1 1 0 i x) (path : Path 1 i x (8^n) y) : y≤140 := by
  let t := 8^(n-4)-2
  have size : 8≤8^(n-4) := O.pow_mono (by omega : 1≤n-4)
  have eq : 4096+(t+1)*4096=8^n := by
    rw [Nat.add_comm,← Nat.succ_mul,show (t+1).succ=8^(n-4) by unfold t;omega,
      show (4096:Nat)=8^4 by decide,← Nat.pow_add,Nat.sub_add_cancel (by omega : 4≤n)]
  have blocks (u : Nat) (_ : u≤t) :
      Block 1 1 0 (4096+u*4096) 4096 (0+u*0) 140 1206 140 := by
    rw [Nat.mul_zero,Nat.zero_add,Nat.add_comm 4096,← Nat.succ_mul]
    have := O.s_pos (u+1) (by omega)
    apply translate (n:=4) (c':=0) (d':=O.s (u+1)-1) _ _ (weak (a:=1) (.inl rfl) _)
    · rw [O.s_zero,Nat.succ_eq_add_one];omega
    intro;omega
  have b := concat (R:=0) (by omega) blocks
  rw [Nat.mul_zero,Nat.zero_add,Nat.zero_add] at b
  exact (b time (Nat.le_of_eq eq.symm) small tag (fromPath path)).2 eq.symm

theorem flat (hn : 5≤n) : Slow n 140 := by
  intro i x y low tag p avoid
  have big : 4096≤8^n := O.pow_mono (by omega : 4≤n)
  by_cases late : 4096≤i
  · have := later hn late low tag p
    omega
  obtain ⟨z,a,b⟩ := Timing.cutPath p (by omega : i≤4096) big
  have g := firstWord low tag a (restrict avoid big)
  have := later hn (Nat.le_refl _) g ((fromPath a).tagged tag) b
  omega

end Classification.Octal.Third
