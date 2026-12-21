import Classification.Decimal.Cascade
import Classification.Decimal.Cell.Certified

namespace Classification.Decimal

theorem arrival {s : Scale} {u : Nat} (hh : 40≤s.h)
    (entry : Entry s 0 u) (near : Near s.h (10^(s.h-4)) u) : Marks s u := by
  have g : 300*(s.h-4)+600<10^(s.h-4) := Reverse.growth D _ (by omega)
  have fit : 10^(s.h-4)<10^s.h := D.powStrict (by omega : s.h-4<s.h)
  exact fromNear hh (by omega) fit (Envelope.upper Cell.certified (by omega) (Nat.le_refl _)) entry near

theorem unitLabelOf {x : Nat} (unit : ¬3 ∣ x) : decLabel (x%9)=1 := by
  have a : ∀ r : Fin 9, r.val%3≠0 → decLabel r.val=1 := by decide
  exact a ⟨x%9,Nat.mod_lt _ (by decide)⟩ (by
    change x%9%3≠0
    rw [Nat.mod_mod_of_dvd _ (by decide : 3 ∣ 9)]
    exact fun h => unit (Nat.dvd_of_mod_eq_zero h))

theorem doubled (u : Nat) : Gate.Doubled 10 u :=
  ⟨5*u,by change u%9=2*(5*u)%9;omega⟩

/-- The same point works on two distant subintervals of the final
    block. Both the length of the first and the length of the second
    are unbounded along the placements. -/
theorem bands (e n : Nat) :
    ∃ a h z, n<a ∧ n≤h ∧ (a+e)%9=8 ∧
      ∀ u, u≤10^h+9*h → Near h (10^(h-4)) u → ¬3 ∣ a+u+e →
        ∃ k, term 10 e (a+u) k=z := by
  obtain ⟨s,l,big,τ,place⟩ := scales e (n+e+40) (by omega) (by omega)
  obtain ⟨M,high,_,post,coeff⟩ := Gate.place D (by omega : n≤s.h) place
  let a := M*D.b^(s.h+s.h)
  have size : s.h+s.h<D.b^(s.h+s.h) := D.grows _
  have bound : D.b^(s.h+s.h)≤a := Nat.le_mul_of_pos_left _ (by omega)
  have drift : e+D.s M=Clock.drift D s.h 2 := by
    have h := coeff 0 (by decide)
    rw [Nat.sub_zero] at h
    unfold Clock.drift;omega
  have modulo (u : Nat) : (a+u+e)%9=(u+Clock.drift D s.h 2)%9 := by
    rw [← drift]
    exact Gate.labelPrefix D (by decide) _ _ _ _
  have label : (a+e)%9=8 := by
    have g := modulo 0
    rw [Nat.add_zero,Nat.zero_add] at g
    have := power s.h
    have := s.large
    change (a+e)%9=(10^s.h-9*s.h-2)%9 at g
    omega
  refine ⟨a,s.h,(M+1)*D.b^(s.h+s.h)+s.target,by omega,by omega,label,?_⟩
  intro u small near unit
  have lab := unitLabelOf unit
  rw [modulo] at lab
  have entry : Entry s 0 u := ⟨small,lab,doubled _⟩
  have marks := arrival (by omega) entry near
  have full := Gate.chainLift D high post coeff (by decide : 1≤4) (merge s marks)
  rw [Nat.add_sub_cancel] at full
  obtain ⟨k,r⟩ := full
  exact ⟨k,by change term D.b e _ k=_;rw [Gate.termIter];exact r⟩

theorem longIntervals (e n : Nat) :
    ∃ a z, n<a ∧ 9 ∣ a+e ∧ ∀ t≤n, ¬3 ∣ t → ∃ k, term 10 e (a+t) k=z := by
  obtain ⟨a,h,z,l,b,q,all⟩ := bands e (n+1)
  refine ⟨a+1,z,by omega,by omega,?_⟩
  intro t limit unit
  rw [Nat.add_assoc]
  have : 0<10^h := D.pow_pos _
  exact all (1+t) (by omega) (.inl (by omega)) (by omega)

def EntryLaw := ∃ L, ∀ s : Scale, L≤s.l → Earlier s (10^(s.h-4))

theorem marksOfEntries (law : EntryLaw) : ToMarks := by
  obtain ⟨L,f⟩ := law
  refine ⟨L+40,?_⟩
  intro s level u v w z input a b c
  have hh : 40≤s.h := by
    have : s.l<10^s.l := D.grows _
    have := s.wide
    have := s.room
    have := s.gap
    have := s.gap'
    have := s.fit
    have e : s.l<s.n := by
      by_cases lo : s.n≤s.l
      · have : 10^s.n≤10^s.l := D.pow_mono lo;omega
      omega
    omega
  exact arrival hh c.2 (f s (by omega) u v w z input a b c)

theorem fromEntries (law : EntryLaw) {e : Nat} (other : OneLabel 10 e 9 decLabel 3) :
    ExactCycles 10 9 e :=
  fromMarks (marksOfEntries law) other

end Classification.Decimal
