import Classification.Seven.Rows.Defs

namespace Classification.Seven.Rows
open Clock

variable {h c i u : Nat} {f : Nat → Nat} {w : Int}

private def row (h c u : Nat) : Nat → Int
  | 0 => ((7^h:Nat):Int)-1-u
  | i+1 => trial R h c i (current h c i (row h c u i))

/-- Only the initial row is allowed a deficit outside the comparison f. -/
private structure Limits (h : Nat) (f : Nat → Nat) (i : Nat) (w : Int) : Prop where
  high : w<((7^h:Nat):Int)
  low : -1-w≤((7*h:Nat):Int)
  sharp : 0<i → -1-w≤(f (7^h-1-i):Int)

private theorem Limits.valid (s : Scale h f) (l : Limits h f i w) : Valid R h w := by
  have : 300*h+600<7^h := Reverse.growth R _ (by have := s.big;omega)
  have := l.low
  exact ⟨by change -((7^h:Nat):Int)≤w;omega,l.high⟩

private theorem shortDigits (s : Scale h f) {x : Nat} (le : x≤7*h) : R.s x≤h := by
  have : 300*(h/6)+600<7^(h/6) := Reverse.growth R _ (by have := s.big;omega)
  have : R.s x≤6*(h/6) := R.lowDigits _ _ (by change x<7^(h/6);omega)
  omega

private theorem nextFloor (s : Scale h f) (l : Limits h f i w) (time : i<7^h) :
    -1-trial R h c i w≤(f (7^h-1-(i+1)):Int) := by
  have low := s.low (7^h-1-(i+1))
  by_cases pos : 0≤w
  · rw [trial,if_pos pos]
    have : R.s i≤6*h := R.lowDigits h _ time
    omega
  let x := (-1-w).toNat
  have eq : -1-trial R h c i w=(x:Int)+R.s x+R.s (i+1)-(6*h:Nat)-c := by
    rw [trial,if_neg pos]
    change -1-(w+(6*h:Nat)+c-R.s x-R.s (i+1))=_
    unfold x;omega
  rw [eq]
  have size : x≤7*h := by have := l.low;unfold x;omega
  by_cases edge : i=0 ∨ i+1=7^h
  · have := shortDigits s size
    have fee : R.s (i+1)=1 := by
      rcases edge with rfl|e
      · exact R.small _ R.nontriv
      rw [e];exact R.powSum _
    omega
  let t := 7^h-1-(i+1)
  have clock : R.s t+R.s (i+1)=6*h := R.complement h _ (by change i+1<7^h;omega)
  have bound := l.sharp (by omega)
  rw [show 7^h-1-i=t+1 by unfold t;omega] at bound
  have hx : x≤f (t+1) := by unfold x;omega
  have := s.next t x hx
  change _≤(f t:Int)
  omega

/-- On a repeat the reset is nonnegative and below 6h+c, so it
    advances on the next physical step of this same row. -/
private theorem prepare (s : Scale h f) (co : 2≤c ∧ c≤4) (l : Limits h f i w) :
    Limits h f i (current h c i w) ∧
    trial R h c i (current h c i w)<((7^h:Nat):Int) ∧
    R.Reaches (drift R h c) (pos R h i w) (pos R h i (current h c i w)) := by
  have big : 300*h+600<7^h := Reverse.growth R _ (by have := s.big;omega)
  have fit : 6*h+c≤7^h := by omega
  unfold current
  split
  next hit =>
    have ok := l.valid s
    have resetInfo := repeatSmall R fit ok hit
    let z := trial R h c i w-(7^h:Nat)
    have pos : 0≤z := resetInfo.2.1
    have small : z<((6*h+c:Nat):Int) := resetInfo.2.2.1
    have bound : Limits h f i z := ⟨by omega,by omega,by intro;omega⟩
    refine ⟨bound,?_,?_⟩
    · change trial R h c i z<_
      rw [trial,if_pos pos]
      have : R.s z.toNat≤6*h := R.lowDigits h _ (by change _<7^h;omega)
      omega
    rw [show Clock.pos R h i (trial R h c i w-(7^h:Nat))=
      Clock.pos R h (i+1) (trial R h c i w) from Clock.reset R h i _]
    exact ⟨1,Clock.step R fit ok i⟩
  exact ⟨l,by omega,R.reachRefl _ _⟩

private theorem mark (fit : 6*h+c≤7^h) (l : Limits h f i w)
    (aligned : Aligned h c (pos R h i w)) : Code c i w := by
  have eq : (pos R h i w:Int)=((i+1)*7^h:Nat)-1-w := posEq R i l.high
  have m := Nat.mul_mod (i+1) (7^h) 6
  have hp := power h
  rw [hp,Nat.mul_one,Nat.mod_mod] at m
  unfold Aligned at aligned
  rw [show drift R h c=7^h-6*h-c from rfl] at aligned
  unfold Code
  omega

theorem build {h c u : Nat} {f : Nat → Nat} (s : Scale h f) (co : 2≤c ∧ c≤4)
    (size : u≤7^h+7*h) (tag : Aligned h c u) :
    ∃ v, Flow h c v ∧ v 0=((7^h:Nat):Int)-1-u ∧
      ∀ i≤7^h, R.Reaches (drift R h c) u (pos R h i (v i)) := by
  have big : 300*h+600<7^h := Reverse.growth R _ (by have := s.big;omega)
  have fit : 6*h+c≤7^h := by omega
  let v := row h c u
  have ok (i : Nat) (hi : i≤7^h) :
      Limits h f i (v i) ∧ R.Reaches (drift R h c) u (pos R h i (v i)) := by
    induction i with
    | zero =>
      unfold v
      rw [row]
      refine ⟨⟨by omega,by omega,by intro;omega⟩,?_⟩
      rw [show pos R h 0 (((7^h:Nat):Int)-1-u)=u from Clock.start R h u]
      exact R.reachRefl _ _
    | succ i ih =>
      obtain ⟨l,r⟩ := ih (by omega)
      obtain ⟨b,small,mid⟩ := prepare s co l
      have low := nextFloor (c:=c) s b hi
      have := s.high (7^h-1-(i+1))
      rw [show v (i+1)=trial R h c i (current h c i (v i)) from rfl]
      exact ⟨⟨small,by omega,fun _ => low⟩,
        R.reachTrans (R.reachTrans r mid) ⟨1,Clock.step R fit (b.valid s) i⟩⟩
  refine ⟨v,⟨s.big,co,?_,?_,?_,fun _ _ => rfl⟩,rfl,fun i hi => (ok i hi).2⟩
  · exact fun i hi => (ok i hi).1.low
  · exact fun i hi => (ok i hi).1.high
  exact fun i hi => mark fit (ok i hi).1 (tag.reach (ok i hi).2)

end Classification.Seven.Rows
