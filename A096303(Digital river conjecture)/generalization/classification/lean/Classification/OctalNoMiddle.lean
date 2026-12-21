import Classification.OctalQuietTransfer

namespace Classification.Octal.GateBound
open Clock

/-- After one complete physical block, the second block needs
    control only on the short indicated range of assigned row indices. -/
def NoMiddleRepeats (p : Data) (c : Nat) :=
  ∃ L, ∀ s : Scale p, L≤s.l → ∀ u v,
    Entry s c 3 u → Transfer s c 2 u v → Quiet s.h p.a v

theorem firstTwoOfQuiet {p : Data} {c : Nat} (base : p=first ∧ c=3 ∨ p=second ∧ c=1)
    (condition : NoMiddleRepeats p c) : InitialTransfer p c := by
  obtain ⟨L,g⟩ := condition
  obtain ⟨T,neg⟩ := eventually
  obtain ⟨U,sp⟩ := sparsity
  obtain ⟨V,t⟩ := tight
  refine ⟨L+T+U+V+O.b^O.B+64,?_⟩
  intro s level u v w x one two
  have := scaleSize s
  have c1 : p.a=1 ∨ p.a=2 := by
    rcases base with ⟨rfl,_⟩|⟨rfl,_⟩ <;> decide
  have lab : label p.a=c := by
    rcases base with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> decide
  have ready : Admits O 7 octLabel (label p.a) s.h (p.a+2) v := by rw [lab];exact one.2
  have setup : Setup O s.h (p.a+2) v :=
    ⟨by omega,by change p.a+2≤2*7;omega,ready.1⟩
  have ctx : Scene s.h p.a 2 v := ⟨c1,by decide,by omega,setup,ready,neg s.h (by omega)⟩
  obtain ⟨n,hit⟩ := two.1
  exact quietTransfer ctx (sp _ (by omega)) (t _ (by omega)) (g s (by omega) u v x one) hit

theorem fromQuiet (one : NoMiddleRepeats second 1) (three : NoMiddleRepeats first 3)
    (e : Nat) : ExactCycles 8 7 e :=
  fromFirstTwo (firstTwoOfQuiet (.inr ⟨rfl,rfl⟩) one) (firstTwoOfQuiet (.inl ⟨rfl,rfl⟩) three) e

end Classification.Octal.GateBound
