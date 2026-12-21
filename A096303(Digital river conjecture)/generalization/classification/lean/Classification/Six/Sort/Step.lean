import Classification.Six.Sort.Defs

namespace Classification.Six.Sort
open Clock

variable {h c p i : Nat} {w : Int} {f : Nat → Nat}

/-- The tentative output doubles the signed comparison phase, including
    a step whose input lies below the boundary. -/
private theorem signedTrial (tag : Signed c p i w) :
    Signed c p (i+1) (trial R h c i w) := by
  have e : (trial R h c i w-((i+1:Nat):Int)+c-1)%5=
      2*((w-i+c-1)%5)%5 := by
    rw [trial]
    split
    · have := residue w.toNat
      have := residue i
      omega
    change (w+(5*h:Nat)+c-R.s (-1-w).toNat-R.s (i+1)-((i+1:Nat):Int)+c-1)%5=_
    have := residue (-1-w).toNat
    have := residue (i+1)
    omega
  obtain ⟨mode,a⟩ := tag
  refine ⟨mode,?_⟩
  rw [e]
  unfold side at a ⊢
  split at a <;> split <;> omega

/-- For negative inputs the digit sum charged to the step is that
    of i+1, so the complementary clock is indexed by P−1−(i+1).
    The very last step is estimated separately. -/
private theorem floorTrial (s : Scale h f) (g : State h f c p i w) (lt : i<6^h) :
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
    have small := shortDigits s.big (by omega : x≤50*h)
    have cost : R.s (i+1)=1 := by rw [last];exact R.powSum _
    omega
  let t := 6^h-1-(i+1)
  have clock : R.s t+R.s (i+1)=5*h := R.complement h _ (by change i+1<6^h;omega)
  rw [show 6^h-1-i=t+1 by unfold t;omega] at hx
  have := s.next t x hx
  change _≤(f t:Int) ∧ _
  omega

theorem advance (s : Scale h f) (g : State h f c p i w) (lt : i<6^h)
    (small : trial R h c i w<((6^h:Nat):Int)) :
    State h f c p (i+1) (trial R h c i w) := by
  have b := floorTrial s g lt
  exact ⟨g.coeff,lt,small,b.1,b.2,signedTrial g.tag⟩

theorem repeatRow (s : Scale h f) (g : State h f c p i w) (lt : i<6^h)
    (hit : (6^h:Nat)≤trial R h c i w) :
    State h f c (3-p) i (trial R h c i w-(6^h:Nat)) := by
  have big : 300*h+600<6^h := Reverse.growth R _ (by have := s.big;omega)
  have fit : 5*h+c≤6^h := by have := g.coeff;omega
  have small := (repeatSmall R fit (State.valid s g) hit).2.2.2.2
  refine ⟨g.coeff,g.time,small,by omega,by intro;omega,?_⟩
  obtain ⟨a,b⟩ := signedTrial (h:=h) g.tag
  have := power h
  refine ⟨by omega,?_⟩
  unfold side at b ⊢
  split at b <;> split <;> omega

theorem switch {h p : Nat} {w : Int} {f : Nat → Nat} (s : Scale h f)
    (g : State h f 2 p (6^h) w) : State h f 1 p 0 w := by
  have endp := g.endFloor rfl
  have := s.low (6^h-1-0)
  have pos : 0<6^h := R.pow_pos _
  refine ⟨by decide,Nat.zero_le _,g.top,by omega,by intro;omega,?_⟩
  have even : 6^h%2=0 := by
    rw [show 6^h=6*6^(h-1) by rw [← Nat.pow_succ',show (h-1).succ=h by have := s.big;omega]]
    omega
  obtain ⟨a,b⟩ := g.tag
  refine ⟨a,?_⟩
  unfold side at b ⊢
  rw [if_pos even] at b
  rw [if_pos (by decide : 0%2=0)]
  have := power h
  omega

end Classification.Six.Sort
