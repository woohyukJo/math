import Quaternary.Stride.Join
namespace Quaternary.Stride

theorem ordinaryInput (r : Nat) {h P d x : Nat} (hr : h=scale (r+1))
    (he : Bridge h d P) (hx : 0<d ∨ 0<x) (hu : x ≤ P*4^(2*h+2)) :
    ∃ j<3, MeetD d x (anchor h P+j) := by
  have hh : 250≤h := by have := scaleLower (r+1);omega
  have a := linear h (by omega)
  have bound (i : Nat) (hi : i<P*4^(2*h+2)) : s i+d ≤ 3*width h+1 := by
    have q : i < 4^(2*drift h+(2*h+2)) := by
      rw [Nat.pow_add]
      exact Nat.lt_of_lt_of_le hi (Nat.mul_le_mul_right _ (Nat.le_of_lt he.length))
    have := s_le_of_lt_pow _ _ q
    have t := Nat.mul_le_mul_right (4^h) (by omega : 4≤4^h)
    have := he.ordinary
    unfold drift width at *
    omega
  obtain ⟨z,hz,f⟩ := entry hx hu bound
  rw [hr] at hz
  obtain ⟨j,hj,v,hv,p,q⟩ := localTargets r z hz
  rw [← hr] at p q hv
  rw [← he.ordinary] at p q
  obtain ⟨i,hi⟩ := reaches_trans f (reaches_prefix p hv)
  obtain ⟨m,hm⟩ := reaches_prefix q hv
  refine ⟨j,hj,i,m,?_⟩
  have e : anchor h P+j=P*4^(2*h+2)+(5*width h+j) := by
    unfold anchor width
    rw [Nat.pow_add,Nat.two_mul,Nat.pow_add,Nat.add_mul]
    rw [Nat.mul_comm (4^h*4^h) (4^2),← Nat.mul_assoc P,Nat.mul_comm P,show 4^2=16 by decide]
    omega
  rw [e]
  exact hi.trans hm.symm

theorem commonTargets (d n : Nat) :
    ∃ X, (X+d)%3=1 ∧ ∀ x≤n, 0<d ∨ 0<x → MeetD d x X ∨ MeetD d x (X+2) := by
  let r := d+n+1
  let h := scale (r+1)
  have a : 250+(r+1)≤h := scaleLower (r+1)
  have b : 4^40 ≤ scale r := powMono (by have := scaleLower (d+n);omega : 40≤scale (d+n))
  have m : 250≤h := by omega
  have t := gridSize m
  have hd : d<D h := by unfold D r at *;omega
  obtain ⟨P,he⟩ := bridge m hd
  have e := joinPair r (h:=h) rfl b he
  have pair : MeetD d (anchor h P) (anchor h P+1) := ⟨_,_,e⟩
  refine ⟨anchor h P,startResidue m he,?_⟩
  intro x hx hp
  have := grows (2*h+2)
  have := Nat.le_mul_of_pos_left (4^(2*h+2)) he.positive
  obtain ⟨j,l,q⟩ := ordinaryInput (h:=h) r rfl he hp (by unfold r at *;omega)
  rcases (show j=0 ∨ j=1 ∨ j=2 by omega) with v|v|v
  · subst j;exact .inl q
  · subst j;exact .inl (q.trans pair.symm)
  subst j;exact .inr q

end Quaternary.Stride

namespace Quaternary

theorem driftStatement (d x y : Nat) (hx : 0<d ∨ 0<x) (hy : 0<d ∨ 0<y) :
    MeetD d x y ↔ ((x+d)%3=0 ↔ (y+d)%3=0) := by
  constructor
  · intro e;have := e.labels;omega
  intro c
  obtain ⟨X,h,f⟩ := Stride.commonTargets d (x+y)
  rcases f x (by omega) hx with p|p <;> rcases f y (by omega) hy with q|q
  · exact p.trans q.symm
  · have := p.labels;have := q.labels;omega
  · have := p.labels;have := q.labels;omega
  exact p.trans q.symm

theorem driftCompatible (d x y : Nat) (hx : 0<d ∨ 0<x) (hy : 0<d ∨ 0<y) :
    MeetD d x y ↔ Compatible (x+d) (y+d) := by
  rw [driftStatement _ _ _ hx hy,labels]

theorem statement : GDRC4 := by
  intro x y hx hy
  have h := driftCompatible 0 x y (.inr hx) (.inr hy)
  have e : T 0=F := by funext n;rfl
  unfold MeetD at h
  rw [e,Nat.add_zero,Nat.add_zero] at h
  exact h

theorem twoCover : TwoCover := by
  refine ⟨1,3,by decide,by decide,?_⟩
  intro x hx
  by_cases l : x%3=0
  · exact .inr ((statement x 3 hx (by decide)).mpr ((labels _ _).mpr (by omega)))
  exact .inl ((statement x 1 hx (by decide)).mpr ((labels _ _).mpr (by omega)))

theorem exactClasses : (¬ Meet 1 3) ∧ TwoCover := ⟨lower,twoCover⟩

end Quaternary
