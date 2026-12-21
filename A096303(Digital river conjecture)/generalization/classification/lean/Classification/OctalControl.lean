import Classification.OctalGateTasks

namespace Classification.Octal.Speed
open Ascend

/-- A reverse ceiling together with enough slack for a return
    in nine steps. At order two we need a one-step return. -/
structure Control (m V S : Nat) (f : Nat → Nat) : Prop where
  cap : Ceiling (7*m) (8^m) V f
  room : V<8^m
  digits : ∀ r≤V, O.s r≤S
  nine : V+9*S<9*(7*m)
  two : m=2 → V+S<28

theorem control (m : Nat) (order : 2≤m) :
    ∃ V S f, Control m V S f := by
  by_cases short : m≤3
  · rcases (show m=2 ∨ m=3 by omega) with rfl|rfl
    · obtain ⟨f,h⟩ := smallOrders.1
      refine ⟨18,9,f,h,by decide,?_,by decide,by intro;decide⟩
      intro r hr
      rw [digit (by omega)]
      unfold sum;omega
    obtain ⟨f,h⟩ := smallOrders.2
    exact ⟨49,14,f,h,by decide,fun r hr => O.lowDigits 2 r (by change r<64;omega),
      by decide,by omega⟩
  by_cases medium : m≤73
  · obtain ⟨g₁,g₂,g₃,g₄,_⟩ := groups
    have useRange (lo hi V S : Nat) (b : 7*m≤hi) (u : hi≤V) (v : V<1024)
        (test : group lo hi V=true) (digits : ∀ r≤V, O.s r≤S) (endBound : V+9*S<9*(7*m)) :
        ∃ V S f, Control m V S f := by
      rw [group,Bool.and_eq_true] at test
      have big : 4096≤8^m := O.pow_mono (by omega : 4≤m)
      have rev : O.Rev (-1) hi V false := cyclic v u test.1
      obtain ⟨f,h⟩ := ceilingOfRev (8^m) (O.revMono rev (by omega : (-1:Int)≤ -1) b (Nat.le_refl _))
      exact ⟨V,S,f,h,by omega,digits,endBound,by omega⟩
    rcases (show m≤9 ∨ (10≤m ∧ m≤18) ∨ (19≤m ∧ m≤50) ∨ 51≤m by omega) with h|h|h|h
    · exact useRange _ _ _ 15 (by omega) (by decide) (by decide) g₁
        (fun r hr => shortSum (p:=2) (by omega)) (by omega)
    · exact useRange _ _ _ 21 (by omega) (by decide) (by decide) g₂
        (fun r hr => O.lowDigits 3 r (by change r<512;omega)) (by omega)
    · exact useRange _ _ _ 22 (by omega) (by decide) (by decide) g₃
        (fun r hr => shortSum (p:=3) (by omega)) (by omega)
    exact useRange _ _ _ 22 (by omega) (by decide) (by decide) g₄
      (fun r hr => shortSum (p:=3) (by omega)) (by omega)
  obtain ⟨p,V,rev,lim,budget⟩ := longCeiling (7*m) (by omega)
  have big : 300*m+600<8^m := Reverse.growth O m (by omega)
  obtain ⟨f,h⟩ := ceilingOfRev (8^m) rev
  exact ⟨V,7*p+1,f,h,by omega,fun r hr => shortSum (by omega),by omega,by omega⟩

end Classification.Octal.Speed
