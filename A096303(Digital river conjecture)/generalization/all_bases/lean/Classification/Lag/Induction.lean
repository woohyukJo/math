import Classification.Lag.Prefix
import Classification.Lag.Delayed
import Classification.Lag.Power

namespace Classification.Octal.Lag
open Ascend Envelope GateBound

theorem step {n : Nat} (hn : 100≤n) (old : Timing.Lag n) : Timing.Lag (n+2) := by
  intro i x y low tag p avoid
  have a : 8^(n+1)=8*8^n := Nat.pow_succ'
  have b : 8^(n+2)=8*8^(n+1) := Nat.pow_succ'
  have last {t z : Nat} (lo : 8^(n+1)≤t) (small : z≤63*8^n)
      (lab : Tagged 2 4 0 t z) (q : Path 4 t z (8^(n+2)) y) : y≤7*8^(n+2) := by
    by_cases top : 64*8^n≤y
    · have tg := (shiftOne (c:=3) lo (Nat.le_of_eq b) lab (fromPath q)).1
      have r := shiftExact (c:=3) lo (Nat.le_of_eq b) q
      rw [show 8^(n+2)-8^(n+1)=7*8^(n+1) by omega] at r
      obtain ⟨k,v,time,sz,ph,t⟩ := delayed hn small tg r top
      have := latePeak hn time sz ph t
      omega
    omega
  by_cases late : 8^(n+1)≤i
  · have : 16*n+16<8^n := O.linearGrowth n (by omega)
    exact last late (by omega) tag p
  obtain ⟨z,r,q⟩ := Timing.cutPath p (by omega : i≤8^(n+1)) (by omega)
  have first := r
  rw [a] at first
  have small := prefixBound hn old low tag first
    (fun C d f j v t => avoid C d (by omega) j v (by omega))
  exact last (Nat.le_refl _) small ((fromPath r).tagged tag) q

def ShortRange := ∀ m, 3≤m → m<70 → ShortPeak m

theorem uniform {m : Nat} (initial : Uniform 3) (short : ShortRange) (hm : 3≤m) :
    Uniform m := by
  induction m with
  | zero => omega
  | succ m ih =>
    by_cases lo : 3≤m
    · apply next lo (ih lo)
      by_cases large : 70≤m
      · intro i x y low tag path
        have := Grid.lagPeak large (Nat.le_refl _) low tag (fromPath path)
        omega
      exact short m lo (by omega)
    rw [show m+1=3 by omega]
    exact initial

theorem all {m : Nat} (initial : Uniform 3) (short : ShortRange) (hm : 3≤m) :
    Timing.Lag m := by
  induction m using Nat.strongRecOn with
  | ind m ih =>
    by_cases small : m≤101
    · intro i x y b
      exact uniform initial short hm i x y (by omega)
    have t := step (by omega : 100≤m-2) (ih (m-2) (by omega) (by omega))
    rw [Nat.sub_add_cancel (by omega : 2≤m)] at t
    exact t

end Classification.Octal.Lag
