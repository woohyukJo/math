import Classification.Seven.Rows.End
import Classification.Seven.Rows.Cross
import Classification.Seven.Rows.Build

namespace Classification.Seven.Rows

variable {h : Nat} {f : Nat → Nat}

theorem four (s : Scale h f) : Feeds h 4 := by
  intro u size label
  change u≤7^h+6*h at size
  have hh := s.big
  have len : 7^h=7*7^(h-1) := by rw [← Nat.pow_succ',show (h-1).succ=h by omega]
  obtain ⟨v,g,_,walk⟩ := build s (by decide : 2≤4 ∧ 4≤4) (by omega : u≤7^h+7*h) label
  obtain ⟨z,p,r⟩ := cross g (by omega) walk
  refine ⟨z,p,?_⟩
  change Domain h 3 z
  obtain ⟨j,a,b,small⟩ := blockFour s g
  have y := endUpper (b:=3) (d:=1) s g (by decide) (by rw [Nat.one_mul];exact a) b small
  have := g.low (7^h) (Nat.le_refl _)
  rw [show 7-3=4 by decide] at y
  simp only [Domain]
  omega

theorem three (s : Scale h f) : Feeds h 3 := by
  intro u size label
  have hh := s.big
  have len : 7^h=7*7^(h-1) := by rw [← Nat.pow_succ',show (h-1).succ=h by omega]
  have bound : u≤7^h+7*h := by simp only [Domain] at size;omega
  obtain ⟨v,g,init,walk⟩ := build s (by decide : 2≤3 ∧ 3≤4) bound label
  obtain ⟨z,p,r⟩ := cross g bound walk
  refine ⟨z,p,?_⟩
  obtain ⟨j,b,small⟩ := blockThree g init size
  have y := endUpper (b:=1) (d:=0) s g (by decide) (by rw [Nat.zero_mul];omega)
    (by rw [Nat.one_mul];exact b) small
  have := g.low (7^h) (Nat.le_refl _)
  rw [show 7-1=6 by decide] at y
  change Domain h 2 z
  simp only [Domain]
  omega

theorem two (s : Scale h f) : Feeds h 2 := by
  intro u size label
  have hh := s.big
  have len : 7^h=7*7^(h-1) := by rw [← Nat.pow_succ',show (h-1).succ=h by omega]
  have big : 300*(h-1)+600<7^(h-1) := Reverse.growth R _ (by omega)
  have bound : u≤7^h+7*h := by simp only [Domain] at size;omega
  obtain ⟨v,g,init,walk⟩ := build s (by decide : 2≤2 ∧ 2≤4) bound label
  obtain ⟨z,p,r⟩ := cross g bound walk
  refine ⟨z,p,?_⟩
  have y := endTwo g init size
  have := g.low (7^h) (Nat.le_refl _)
  change Terminal.Range h z
  unfold Terminal.Range
  omega

theorem transfers : Transfers := by
  obtain ⟨L,large⟩ := scales
  refine ⟨L,fun h hh => ?_⟩
  obtain ⟨f,s⟩ := large h hh
  exact ⟨four s,three s,two s⟩

end Classification.Seven.Rows
