import Classification.Six.Rows.Defs

namespace Classification.Six.Rows
open Clock

variable {h c p i : Nat} {w : Int} {f : Nat → Nat}

private theorem stampTrial (tag : Stamp c p i w) :
    Stamp c p (i+1) (trial R h c i w) := by
  unfold Stamp at tag ⊢
  rw [One.rotate,Nat.mul_mod_mod,Nat.mul_left_comm p 2,trial]
  split
  · have := residue w.toNat
    have := residue i
    omega
  change (((i+1:Nat):Int)+1-(w+(5*h:Nat)+c-R.s (-1-w).toNat-R.s (i+1))-c)%5=_
  have := residue (-1-w).toNat
  have := residue (i+1)
  omega

/-- For negative inputs the digit sum charged to the step is that
    of i+1, so the complementary clock is indexed by P−1−(i+1).
    The very last step is estimated separately. -/
private theorem floorTrial (s : Six.Sort.Scale h f) (g : State h f c p i w) (lt : i<6^h) :
    -1-trial R h c i w≤(f (6^h-1-(i+1)):Int) ∧
    (i+1=6^h → -1-trial R h c i w≤((5*h+10:Nat):Int)) := by
  have low := s.low (6^h-1-(i+1))
  by_cases pos : 0≤w
  · rw [trial,if_pos pos]
    have : R.s i≤5*h := R.lowDigits h _ lt
    omega
  have bound := g.floor
  let x := (-1-w).toNat
  have hx : x≤f (6^h-1-i) := by unfold x;omega
  have eq : -1-trial R h c i w=(x:Int)+R.s x+R.s (i+1)-(5*h:Nat)-c := by
    rw [trial,if_neg pos]
    change -1-(w+(5*h:Nat)+c-R.s x-R.s (i+1))=_
    unfold x;omega
  rw [eq]
  by_cases last : i+1=6^h
  · have := s.high (6^h-1-i)
    have small := Six.Sort.shortDigits s.big (by omega : x≤50*h)
    have cost : R.s (i+1)=1 := by rw [last];exact R.powSum _
    omega
  let t := 6^h-1-(i+1)
  have clock : R.s t+R.s (i+1)=5*h := R.complement h _ (by change i+1<6^h;omega)
  rw [show 6^h-1-i=t+1 by unfold t;omega] at hx
  have := s.next t x hx
  change _≤(f t:Int) ∧ _
  omega

theorem advance (s : Six.Sort.Scale h f) (g : State h f c p i w) (lt : i<6^h)
    (small : trial R h c i w<((6^h:Nat):Int)) :
    State h f c p (i+1) (trial R h c i w) := by
  have b := floorTrial s g lt
  exact ⟨g.coeff,lt,small,b.1,b.2,stampTrial g.tag⟩

theorem repeatRow (s : Six.Sort.Scale h f) (g : State h f c p i w) (lt : i<6^h)
    (hit : (6^h:Nat)≤trial R h c i w) :
    ∃ x≤5*h+4, trial R h c i w=(6^h:Nat)+(x:Int) ∧ State h f c (2*p%5) i x := by
  have big : 300*h+600<6^h := Reverse.growth R _ (by have := s.big;omega)
  have coeff := g.coeff
  have fit : 5*h+c≤6^h := by omega
  let x := (trial R h c i w-(6^h:Nat)).toNat
  have small : trial R h c i w-(6^h:Nat)<((5*h+c:Nat):Int) :=
    (repeatSmall R fit (State.valid s g) hit).2.2.1
  have eq : trial R h c i w=(6^h:Nat)+(x:Int) := by unfold x;omega
  refine ⟨x,by omega,eq,coeff,g.time,by omega,by omega,by intro;omega,?_⟩
  have tag := stampTrial (h:=h) g.tag
  have := power h
  unfold Stamp at tag ⊢
  rw [eq,One.rotate,Nat.mul_mod_mod,Nat.mul_left_comm p 2] at tag
  rw [Nat.mod_mul_mod,Nat.mul_assoc]
  omega

theorem switch (s : Six.Sort.Scale h f) (g : State h f c p (6^h) w) (pos : 0<c) :
    State h f (c-1) p 0 w := by
  have endp := g.endFloor rfl
  have := s.low (6^h-1-0)
  have big : 0<6^h := R.pow_pos _
  have coeff := g.coeff
  refine ⟨by omega,Nat.zero_le _,g.top,by omega,by intro;omega,?_⟩
  have align : 36 ∣ 6^h := Nat.pow_dvd_pow 6 (by have := s.big;omega : 2≤h)
  have tag := g.tag
  unfold Stamp at tag ⊢
  rw [Nat.mod_eq_zero_of_dvd align] at tag
  rw [Nat.zero_mod]
  have := power h
  omega

end Classification.Six.Rows
