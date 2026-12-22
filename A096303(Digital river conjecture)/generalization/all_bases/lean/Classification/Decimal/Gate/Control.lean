import Classification.Decimal.Bands

namespace Classification.Decimal.Speed
open Ascend

/-- A reverse ceiling together with enough slack for a return
    in eleven steps. At order two we need a one-step return. -/
structure Control (m V S : Nat) (f : Nat → Nat) : Prop where
  cap : Ceiling (9*m) (10^m) V f
  room : V<10^m
  digits : ∀ r≤V, D.s r≤S
  eleven : V+11*S<11*(9*m)
  two : m=2 → V+S<36
  three : m=3 → V≤58
  wide : 3≤m → ∃ g, Ceiling (9*m) (10^(m+1)) V g

/- Repeat a short decreasing word, using the extra digit cost of
    every higher prefix only to strengthen the bound. -/
set_option maxRecDepth 4096 in
theorem repeat58 (N : Nat) : ∃ g, Ceiling 27 N 58 g := by
  obtain ⟨f,g,e⟩ := scanSound (by decide : 58<100) (by decide : 1000≤1000)
    (by decide +kernel : scan 27 58 1000 58=true)
  refine ⟨fun t => f (t%1000),?_,?_,?_⟩
  · intro i _;exact g.bound (i%1000) (by omega)
  · intro i _
    have := g.fall (i%1000) (by omega)
    have : D.s i=D.s (i/1000)+D.s (i%1000) := D.splitDigit i 3
    omega
  intro i _ r hr
  have le : r≤f (i%1000+1) := by
    by_cases last : i%1000+1=1000
    · rw [last,e];exact Nat.le_trans hr (g.bound ((i+1)%1000) (by omega))
    rw [show i%1000+1=(i+1)%1000 by omega];exact hr
  have := g.stay (i%1000) (by omega) r le
  have : D.s i=D.s (i/1000)+D.s (i%1000) := D.splitDigit i 3
  omega

theorem control (m : Nat) (order : 2≤m) :
    ∃ V S f, Control m V S f := by
  by_cases short : m≤3
  · rcases (show m=2 ∨ m=3 by omega) with rfl|rfl
    · obtain ⟨f,h⟩ := smallOrders.1
      refine ⟨21,10,f,h,by decide,?_,by decide,by intro;decide,by omega,by intro;omega⟩
      intro r hr
      rw [digit (by omega)]
      unfold sum;omega
    obtain ⟨f,h⟩ := smallOrders.2
    refine ⟨58,14,f,h,by decide,?_,by decide,by omega,by omega,fun _ => repeat58 _⟩
    intro r hr
    rw [digit (by omega)]
    unfold sum;omega
  obtain ⟨p,V,rev,room,lim,fit,budget⟩ := profile (by omega : 4≤m)
  obtain ⟨f,h⟩ := ceilingOfRev (10^m) rev
  exact ⟨V,9*p+1,f,h,room,fun _ b => shortSum (by omega),by omega,by omega,by omega,
    fun _ => ceilingOfRev _ rev⟩

end Classification.Decimal.Speed
