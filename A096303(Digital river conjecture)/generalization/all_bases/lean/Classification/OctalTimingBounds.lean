import Classification.OctalTimingForce
import Classification.OctalTimingHigh
import Classification.Quartic.Timing

namespace Classification.Octal.Timing
open GateBound Ascend Clock Envelope

variable {h u i r j y : Nat} {w : Int}

theorem block (hh : 80≤h) {x : Nat}
    (lo : 8^(h-1)≤i) (hi : j≤cut h+8^(h-8)) (low : x≤4*8^(h-1))
    (tag : Tagged 2 5 0 i x) (path : Path 5 i x j y) : y<8^h := by
  have qr : 8^(h-1)=8*8^(h-2) := by rw [← Nat.pow_succ',show (h-2).succ=h-1 by omega]
  have : 8^(h-8)≤8^(h-2) := O.pow_mono (by omega : h-8≤h-2)
  have : 0<8^(h-8) := O.pow_pos _
  unfold cut at hi
  obtain ⟨ph,t⟩ := shiftOne (c:=4) lo (by omega : j≤8*8^(h-1)) tag (fromPath path)
  exact Quartic.timing hh (by omega) low ph t

theorem bounds (hh : 80≤h) (s : Scene h 2 3 u)
    (lo : cut h≤i) (hi : i<cut h+8^(h-8)) (rep : RepeatAt h 5 u i)
    (p : Run O h 5 u (8^(h-1)) r w) :
    ((4*8^(h-1):Nat):Int)<w ∧ w+((35*h:Nat):Int)<((6*8^(h-1):Nat):Int) := by
  have qr : 8^(h-1)=8*8^(h-2) := by rw [← Nat.pow_succ',show (h-2).succ=h-1 by omega]
  have pow : 8^h=8*8^(h-1) := by rw [← Nat.pow_succ',show (h-1).succ=h by omega]
  have big : 300*(h-2)+600<8^(h-2) := Reverse.growth O _ (by omega)
  have : 8^(h-8)≤8^(h-2) := O.pow_mono (by omega : h-8≤h-2)
  have e := cutEq (by omega : 2≤h)
  have under : i<8^h := by omega
  have quiet (k : Nat) (a : 8^(h-1)≤k) (b : k<cut h) : ¬RepeatAt h 5 u k := by
    intro f
    obtain ⟨m,z,t,hit⟩ := rep
    obtain ⟨j,x,y,late,small,top,tag,path⟩ := portion s f (by omega : k<i) under t hit
    have := block hh (by omega : 8^(h-1)≤j) (by omega : i+1≤cut h+8^(h-8))
      (by omega : x≤4*8^(h-1)) tag path
    omega
  constructor
  · by_cases good : ((4*8^(h-1):Nat):Int)<w
    · exact good
    have ready : trial O h 5 (8^(h-1)) w<((8^h:Nat):Int) := by
      by_cases lt : trial O h 5 (8^(h-1)) w<((8^h:Nat):Int)
      · exact lt
      exact False.elim (quiet _ (Nat.le_refl _) (by omega) ⟨r,w,p,by omega⟩)
    have small (n : Nat) (z : Int) (t : Run O h 5 u (8^(h-1)) n z)
        (b : trial O h 5 (8^(h-1)) z<((8^h:Nat):Int)) : z≤((4*8^(h-1):Nat):Int) := by
      have := (RunOrder.readyUnique s.setup (by omega) p ready t b).2
      omega
    obtain ⟨n,z,t,hit⟩ := rep
    have ok := (safe O s.setup.large (fits O s.setup) s.setup.init t under).1
    have pos := (repeatSmall O (fits O s.setup) ok hit).1
    obtain ⟨j,x,a,b,g,path⟩ := lastPortion s (by omega) small t (by omega) pos (by intro;omega)
    have step : (trial O h 5 i z).toNat+O.s i=z.toNat+O.s z.toNat+5 := by
      rw [trial,if_pos pos] at hit ⊢;omega
    have := block hh a (by omega : i+1≤cut h+8^(h-8)) b g (path.trans (.step step (.refl _ _)))
    omega
  by_cases good : w+((35*h:Nat):Int)<((6*8^(h-1):Nat):Int)
  · exact good
  obtain ⟨k,a,b,f⟩ := timingHigh hh s p (by omega)
  exact False.elim (quiet k a b f)

end Classification.Octal.Timing
