import Classification.Decimal.Transition

namespace Classification.Decimal

def Hit (s : Scale) (u t w : Nat) :=
  D.Reaches (Clock.drift D s.h 2) u (Terminal.mark D s.h t w)

def Marks (s : Scale) (u : Nat) :=
  Hit s u 672 0 ∨
  Hit s u 742 3 ∨
  Hit s u 744 10 ∨
  Hit s u 746 16 ∨
  Hit s u 747 3 ∨
  Hit s u 762 6

theorem Scale.terminal (s : Scale) {t w z k u : Nat} (g : test t w z k=true)
    (hit : Hit s u t w) : Gate.Chain D s.h 2 s.d 1 u s.target := by
  simp only [test,Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq] at g
  obtain ⟨⟨⟨⟨ht,early⟩,small⟩,eq⟩,next⟩ := g
  have room := s.xRoom
  have := s.aLow
  apply Terminal.fromMark D s.large (by change t<10^s.h;omega) ht
    (by change w<10^s.h;omega) _ hit (s.initialSpec (by omega) next)
  rw [digEq w small,digEq t early,pos,show s.origin 0=s.X from rfl]
  have e : 9*s.h=s.X+206 := s.height
  change _=9*s.h
  omega

theorem merge (s : Scale) {u : Nat} (hit : Marks s u) : Gate.Chain D s.h 2 s.d 1 u s.target := by
  obtain ⟨a,b,c,d,e,f⟩ := checks
  rcases hit with h|h|h|h|h|h
  · exact s.terminal a h
  · exact s.terminal b h
  · exact s.terminal c h
  · exact s.terminal d h
  · exact s.terminal e h
  · exact s.terminal f h

end Classification.Decimal
