import Classification.Six.Sort.Carry

namespace Classification.Six.Sort
open Clock

variable {h d i : Nat} {f : Nat → Nat} {w : Int}

private theorem jumpSign (tag : sign d i w) : sign d (i+1) (jump h d i w) := by
  have e : (jump h d i w-((i+1:Nat):Int)-d)%5=2*((w-i-d)%5)%5 := by
    rw [jump,trial]
    split
    · have := residue w.toNat
      have := residue i
      omega
    change (w+(5*h:Nat)+(1:Nat)-R.s (-1-w).toNat-R.s (i+1)-d-((i+1:Nat):Int)-d)%5=_
    have := residue (-1-w).toNat
    have := residue (i+1)
    omega
  unfold sign side at tag ⊢
  rw [e]
  split at tag <;> split <;> omega

private theorem jumpState (s : Scale h f) (g : Carry h f d i w) (lt : i+1<6^h) :
    Carry h f d (i+1) (jump h d i w) := by
  have c := g.cost
  have tag := jumpSign (h:=h) g.tag
  by_cases pos : 0≤w
  · have eq : jump h d i w=w+R.s w.toNat+1-R.s i-d := by
      rw [jump,trial,if_pos pos];rfl
    have digit : R.s i≤5*h := R.lowDigits h _ g.time
    have := s.low (6^h-1-(i+1))
    refine ⟨c,lt,by omega,tag,?_⟩
    intro high
    obtain ⟨j,x,low,mark,p⟩ := g.trail pos
    refine ⟨j,x,low,mark,.step p (by omega) ?_⟩
    have := residue w.toNat
    have := residue i
    unfold phase;omega
  let x := (-1-w).toNat
  have eq : jump h d i w=w+(5*h:Nat)+1-R.s x-R.s (i+1)-d := by
    rw [jump,trial,if_neg pos];rfl
  have size := ample s
  apply Carry.ofSmall c lt _ tag (by omega)
  let t := 6^h-1-(i+1)
  have hx : x≤f (t+1) := by
    rw [show t+1=6^h-1-i by unfold t;omega]
    have := g.low
    unfold x;omega
  have clock : R.s t+R.s (i+1)=5*h := R.complement h (i+1) lt
  have next := s.next t x hx
  change -1-jump h d i w≤(f t:Int)
  have : (x:Int) = -1-w := by unfold x;omega
  omega

/-- The additional drift d subtracts d from the signed distance.
    The ordinary trial fits the current word before this correction. -/
theorem carryStep (s : Scale h f) (g : Carry h f d i w) (lt : i+1<6^h) :
    Carry h f d (i+1) (jump h d i w) ∧
    R.T (localDrift h d) (pos R h i w)=pos R h (i+1) (jump h d i w) := by
  refine ⟨jumpState s g lt,?_⟩
  have room := ample s
  have high := (g.bound s).1
  have double : 2*6^(h/5)<6^h := R.double (by have := s.big;omega : h/5<h)
  have digits : R.s w.toNat≤5*h := R.lowDigits h _ (by change _<6^h;omega)
  have small : trial R h 1 i w<((6^h:Nat):Int) := by
    rw [trial]
    split
    · omega
    change w+(5*h:Nat)+(1:Nat)-R.s (-1-w).toNat-R.s (i+1)<_
    omega
  have step := Clock.step R (by change 5*h+1≤6^h;omega : R.D*h+1≤R.b^h) (g.valid s) i
  have eq : R.T (localDrift h d) (pos R h i w)=R.T (drift R h 1) (pos R h i w)+d := by
    change R.F _+(drift R h 1+d)=R.F _+drift R h 1+d
    rw [Nat.add_assoc]
  rw [eq,step]
  have a := posEq R (i+1) (h:=h) (w:=trial R h 1 i w) small
  have b := posEq R (i+1) (h:=h) (w:=jump h d i w)
    (by change jump h d i w<((6^h:Nat):Int);unfold jump;omega)
  unfold jump at b ⊢
  omega

theorem introCarry {h d u : Nat} {f : Nat → Nat} (s : Scale h f)
    (cost : d≤6) (low : u≤6*h) (tag : inA (u+localDrift h d)) :
    ∃ w, Carry h f d 0 w ∧ R.T (localDrift h d) u=pos R h 0 w := by
  let v := R.T (localDrift h d) u
  let w : Int := (6^h:Nat)-1-(v:Int)
  have eq : v=u+R.s u+(6^h-5*h-1+d) := rfl
  have size := ample s
  have small := shortDigits s.big (by omega : u≤50*h)
  have bound := s.low (6^h-1-0)
  refine ⟨w,Carry.ofSmall cost (by omega) (by unfold w;omega) ?_ (by unfold w;omega),
    (Clock.start R h v).symm⟩
  have := power h
  have := residue u
  unfold inA localDrift at tag
  unfold sign side w
  rw [if_pos (by decide : 0%2=0)]
  omega

end Classification.Six.Sort
