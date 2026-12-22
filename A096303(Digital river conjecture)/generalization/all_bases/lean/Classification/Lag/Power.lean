import Classification.OctalTimingLag

namespace Classification.Octal.Lag
open Timing GateBound Envelope Ascend

variable {n m i j x y : Nat}

theorem word (hm : 70≤m) (lo : 8^m≤i) (hi : j≤8*8^m) (low : x≤7*8^m)
    (tag : Tagged 2 4 0 i x) (path : Track 4 0 i x j y) : y<28*8^m := by
  obtain ⟨ph,t⟩ := shiftOne (c:=3) lo hi tag path
  exact Grid.lagPeak hm (by omega) low ph t

theorem climb (hn : 70≤n) (le : n≤m) (lo : 8^n≤i) (hi : j≤8*8^m)
    (low : x≤7*8^n) (tag : Tagged 2 4 0 i x) (path : Track 4 0 i x j y) :
    y<28*8^m := by
  induction m generalizing j y with
  | zero => omega
  | succ m ih =>
    by_cases late : 8^(m+1)≤i
    · have : 8^n≤8^(m+1) := O.pow_mono le
      exact word (by omega) late hi (by omega) tag path
    have smaller : n≤m := by
      by_cases eq : n=m+1
      · rw [eq] at lo;omega
      omega
    have scale : 8^(m+1)=8*8^m := Nat.pow_succ'
    by_cases short : j≤8^(m+1)
    · have := ih smaller (by omega) path
      omega
    obtain ⟨z,p,q⟩ := path.cutAt (by omega : i≤8^(m+1)) (by omega)
    have := ih smaller (by omega) p
    exact word (by omega) (Nat.le_refl _) hi (by omega) (p.tagged tag) q

theorem latePeak (hn : 100≤n) (lo : 8^(n/2+22)≤i) (low : x≤7*(n+2)+4)
    (tag : Tagged 2 4 0 i x) (p : Track 4 0 i x (7*8^(n+1)) y) :
    y<28*8^(n+1) := by
  have big : 300*(n/2+22)+600<8^(n/2+22) := Reverse.growth O _ (by omega)
  exact climb (by omega) (by omega : n/2+22≤n+1) lo (by omega) (by omega) tag p

def ShortPeak (m : Nat) := ∀ i x y, x≤7*8^m → Tagged 2 3 0 i x →
    Path 3 i x (7*8^m) y → y≤56*8^m

def Uniform (m : Nat) := ∀ i x y, x≤1024 → Tagged 2 4 0 i x →
    Path 4 i x (8^m) y → Avoid (8^m) i x → y≤7*8^m

theorem next (hm : 3≤m) (old : Uniform m) (cost : ShortPeak m) : Uniform (m+1) := by
  intro i x y low tag path avoid
  have pow : 8^(m+1)=8*8^m := Nat.pow_succ'
  have last {t z : Nat} (lo : 8^m≤t) (small : z≤7*8^m)
      (lab : Tagged 2 4 0 t z) (q : Path 4 t z (8^(m+1)) y) : y≤7*8^(m+1) := by
    have tg := (shiftOne (c:=3) lo (Nat.le_of_eq pow) lab (fromPath q)).1
    have p := shiftExact (c:=3) lo (Nat.le_of_eq pow) q
    rw [show 8^(m+1)-8^m=7*8^m by omega] at p
    have := cost _ _ _ small tg p
    omega
  by_cases late : 8^m≤i
  · have : 512≤8^m := O.pow_mono hm
    exact last late (by omega) tag path
  obtain ⟨z,p,q⟩ := cutPath path (by omega : i≤8^m) (by omega)
  have small := old i x z low tag p (fun C a b j y t => avoid C a (by omega) j y (by omega))
  exact last (Nat.le_refl _) small ((fromPath p).tagged tag) q

end Classification.Octal.Lag
