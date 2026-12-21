import Classification.Six.One.Route

namespace Classification.Six.Half

/-- Translate only the prefix through the first hit. Digit separation
    is required strictly before the target in each coordinate. -/
theorem lift {c a I B T N i x j y : Nat}
    (clock : ∀ t<T, R.s (I+t)=R.s I+R.s t)
    (space : ∀ v<N, R.s (B+v)=R.s B+R.s v)
    (balance : c+R.s B=a+R.s I) (time : j≤T) (hit : N≤y) (p : Path a i x j y) :
    ∃ t v, t≤I+T ∧ B+N≤v ∧ Path c (I+i) (B+x) t v := by
  induction p with
  | refl => exact ⟨_,_,by omega,by omega,.refl _ _⟩
  | @step i x z j y eq past ih =>
    have := past.order
    by_cases reached : N≤x
    · exact ⟨_,_,by omega,by omega,.refl _ _⟩
    obtain ⟨t,v,lim,high,path⟩ := ih time hit
    refine ⟨t,v,lim,high,.step (y:=B+z) ?_ path⟩
    rw [clock i (by omega),space x (by omega)]
    omega

theorem mark {c a I B i x : Nat} (div : 4 ∣ I) (balance : c+R.s B=a+R.s I)
    (tag : One.Mark c (I+i) (B+x)) : One.Mark a i x := by
  have := residue B
  have := residue I
  have same : phase c 0 (I+i) (B+x)=phase a 0 i x := by unfold phase;omega
  unfold One.Mark One.code at tag ⊢
  rw [same,show (36-(I+i)%36)%4=(36-i%36)%4 by omega] at tag
  exact tag

theorem tagged {a i x : Nat} (tag : One.Mark a i x) : Tagged 1 a 0 i x := by
  refine ⟨.inl rfl,?_⟩
  unfold One.Mark One.code at tag
  unfold side
  have cases4 : (36-i%36)%4=0 ∨ (36-i%36)%4=1 ∨ (36-i%36)%4=2 ∨ (36-i%36)%4=3 := by omega
  rcases cases4 with t|t|t|t <;> rw [t] at tag <;> simp at tag <;> split <;> omega

theorem pathMark {c i x j y : Nat} (p : Path c i x j y) (tag : One.Mark c i x) :
    One.Mark c j y := (One.ofPath p).mark tag

end Classification.Six.Half
