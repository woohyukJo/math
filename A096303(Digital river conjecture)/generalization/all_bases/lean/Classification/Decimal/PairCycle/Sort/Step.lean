import Classification.Decimal.PairCycle.Sort.Defs

namespace Classification.Decimal.PairCycle.Sort
open Clock

variable {h c p i : Nat} {w : Int} {f : Nat → Nat}

/-- The tentative output doubles the signed comparison phase, including
    a step whose input lies below the boundary. -/
private theorem signedTrial (tag : Signed c p i w) :
    Signed c p (i+1) (trial D h c i w) := by
  have e : (trial D h c i w-((i+1:Nat):Int)+c-1)%9=
      2*((w-i+c-1)%9)%9 := by
    rw [trial]
    split
    · have := residue w.toNat
      have := residue i
      omega
    change (w+(9*h:Nat)+c-D.s (-1-w).toNat-D.s (i+1)-((i+1:Nat):Int)+c-1)%9=_
    have := residue (-1-w).toNat
    have := residue (i+1)
    omega
  obtain ⟨mode,a⟩ := tag
  refine ⟨mode,?_⟩
  rw [e,a]
  split <;> split <;> omega

/-- For negative inputs the digit sum charged to the step is that
    of i+1, so the complementary clock is indexed by P−1−(i+1).
    The very last step is estimated separately. -/
private theorem floorTrial (s : Scale h f) (g : State h f c p i w) (lt : i<10^h) :
    -1-trial D h c i w≤(f (10^h-1-(i+1)):Int) ∧
    (i+1=10^h → -1-trial D h c i w≤((9*h+7:Nat):Int)) := by
  have low := s.low (10^h-1-(i+1))
  by_cases pos : 0≤w
  · rw [trial,if_pos pos]
    have : D.s i≤9*h := D.lowDigits h _ lt
    omega
  have bound := g.floor
  let x := (-1-w).toNat
  have hx : x≤f (10^h-1-i) := by unfold x;omega
  have eq : -1-trial D h c i w=(x:Int)+D.s x+D.s (i+1)-(9*h:Nat)-c := by
    rw [trial,if_neg pos]
    change -1-(w+(9*h:Nat)+c-D.s x-D.s (i+1))=_
    unfold x;omega
  rw [eq]
  by_cases last : i+1=10^h
  · have := s.high (10^h-1-i)
    have small := Speed.shortDigits (by have := s.big;omega : 64≤h) (by omega : x≤81*h)
    have cost : D.s (i+1)=1 := by rw [last];exact D.powSum _
    omega
  let t := 10^h-1-(i+1)
  have clock : D.s t+D.s (i+1)=9*h := D.complement h _ (by change i+1<10^h;omega)
  rw [show 10^h-1-i=t+1 by unfold t;omega] at hx
  have := s.next t x hx
  change _≤(f t:Int) ∧ _
  omega

theorem advance (s : Scale h f) (g : State h f c p i w) (lt : i<10^h)
    (small : trial D h c i w<((10^h:Nat):Int)) :
    State h f c p (i+1) (trial D h c i w) := by
  have b := floorTrial s g lt
  exact ⟨g.coeff,lt,small,b.1,b.2,signedTrial g.tag⟩

theorem repeatRow (s : Scale h f) (g : State h f c p i w) (lt : i<10^h)
    (hit : (10^h:Nat)≤trial D h c i w) :
    State h f c (9-p) i (trial D h c i w-(10^h:Nat)) := by
  have big : 300*h+600<10^h := Reverse.growth D _ (by have := s.big;omega)
  have fit : 9*h+c≤10^h := by have := g.coeff;omega
  have small := (repeatSmall D fit (State.valid s g) hit).2.2.2.2
  refine ⟨g.coeff,g.time,small,by omega,by intro;omega,?_⟩
  obtain ⟨a,b⟩ := signedTrial (h:=h) g.tag
  have := power h
  refine ⟨by omega,?_⟩
  split at b <;> split <;> omega

theorem switch {h p : Nat} {w : Int} {f : Nat → Nat} (s : Scale h f)
    (g : State h f 1 p (10^h) w) : State h f 0 p 0 w := by
  have endp := g.endFloor rfl
  have := s.low (10^h-1-0)
  have pos : 0<10^h := D.pow_pos _
  refine ⟨by decide,Nat.zero_le _,g.top,by omega,by intro;omega,?_⟩
  have even : 10^h%2=0 := by
    rw [show 10^h=10*10^(h-1) by rw [← Nat.pow_succ',show (h-1).succ=h by have := s.big;omega]]
    omega
  obtain ⟨a,b⟩ := g.tag
  rw [if_pos even] at b
  have := power h
  exact ⟨a,by rw [if_pos (by decide : 0%2=0)];omega⟩

end Classification.Decimal.PairCycle.Sort
