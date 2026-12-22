import Classification.Six.Sort.Defs

namespace Classification.Six.Sort
open Clock

private theorem initialReady {c p i : Nat} {w : Int} (mode : Mode p c)
    (tag : Signed c p i w) (nonneg : 0≤w) (time : i≤1) :
    i+1≤w.toNat+c := by
  unfold Signed side at tag
  unfold Mode at mode
  split at tag <;> omega

/-- A negative start either becomes nonnegative immediately, or its
    first two recovery gains together dominate the initial deficit. -/
theorem early {h c p : Nat} {w : Int} {f : Nat → Nat} (s : Scale h f)
    (adv : Advance h f) (g : State h f c p 0 w) (mode : Mode p c) :
    ∃ i x : Nat, i≤2 ∧ x≤w.toNat+5*h+2 ∧ State h f c p i (x:Nat) ∧ Walk h c 0 w i (x:Nat) ∧
      i+1≤x+c := by
  by_cases ok : 0≤w
  · refine ⟨0,w.toNat,by decide,by omega,?_,?_,initialReady mode g.tag ok (by decide)⟩
    · rw [Int.toNat_of_nonneg ok];exact g
    rw [Int.toNat_of_nonneg ok];exact Walk.refl _ _ _ _
  have hh := s.big
  have big : 300*h+600<6^h := Reverse.growth R _ (by omega)
  have := g.floor
  have := s.high (6^h-1-0)
  have coeff := g.coeff
  have d := shortDigits hh (by omega : (-1-w).toNat≤50*h)
  let z := trial R h c 0 w
  have eq : z=w+(5*h:Nat)+(c:Nat)-R.s (-1-w).toNat-1 := by
    unfold z
    rw [trial,if_neg ok,show R.s (0+1)=1 from R.small 1 (by decide)]
    rfl
  obtain ⟨gs,path⟩ := adv g (by omega) (by change z<((6^h:Nat):Int);omega)
  by_cases next : 0≤z
  · refine ⟨1,z.toNat,by decide,by omega,?_,?_,initialReady mode gs.tag next (by decide)⟩
    · rw [Int.toNat_of_nonneg next];exact gs
    rw [Int.toNat_of_nonneg next];exact path
  have d' := shortDigits hh (by omega : (-1-z).toNat≤50*h)
  let y := trial R h c 1 z
  have eq' : y=z+(5*h:Nat)+(c:Nat)-R.s (-1-z).toNat-2 := by
    unfold y
    rw [trial,if_neg next,show R.s (1+1)=2 from R.small 2 (by decide)]
    rfl
  obtain ⟨last,past⟩ := adv gs (by omega) (by change y<((6^h:Nat):Int);omega)
  refine ⟨2,y.toNat,by decide,by omega,?_,?_,by omega⟩
  · rw [Int.toNat_of_nonneg (by omega : 0≤y)];exact last
  rw [Int.toNat_of_nonneg (by omega : 0≤y)]
  exact path.trans past

/-- A small physical input lies near the top of the signed clock.
    Complementation gives a large digit sum on each of the first
    two nonnegative rows before a repeat. -/
theorem earlyHit {h v : Nat} {f : Nat → Nat} (s : Scale h f) (adv : Advance h f)
    (g : State h f 2 1 0 ((6^h:Nat)-1-(v:Int))) (small : v≤6*h) :
    ∃ i w, i≤1 ∧ State h f 2 1 i w ∧ Walk h 2 0 ((6^h:Nat)-1-(v:Int)) i w ∧
      (6^h:Nat)≤trial R h 2 i w := by
  have hh := s.big
  have big : 300*h+600<6^h := Reverse.growth R _ (by omega)
  have gain (x : Int) (top : x<((6^h:Nat):Int))
      (near : ((6^h:Nat):Int)≤x+((7*h:Nat):Int)) : 4*h≤R.s x.toNat := by
    let r := 6^h-1-x.toNat
    have d := shortDigits hh (by unfold r;omega : r≤50*h)
    have e : R.s (6^h-1-r)+R.s r=5*h := R.complement h r (by change r<6^h;unfold r;omega)
    rw [show 6^h-1-r=x.toNat by unfold r;omega] at e
    omega
  let w : Int := (6^h:Nat)-1-(v:Int)
  have d := gain w g.top (by unfold w;omega)
  let z := trial R h 2 0 w
  by_cases hit : ((6^h:Nat):Int)≤z
  · exact ⟨0,w,by decide,g,Walk.refl _ _ _ _,hit⟩
  obtain ⟨next,path⟩ := adv g (by omega) (by change z<((6^h:Nat):Int);omega)
  have e : z=w+R.s w.toNat+2 := by
    unfold z
    rw [trial,if_pos (by unfold w;omega),R.s_zero]
    omega
  have upper : z<((6^h:Nat):Int) := by omega
  have near : ((6^h:Nat):Int)≤z+((3*h:Nat):Int) := by unfold w at e d;omega
  have d' := gain z upper (by omega)
  refine ⟨1,z,by decide,next,path,?_⟩
  rw [trial,if_pos (by omega),show R.s 1=1 from R.small 1 (by decide)]
  omega

end Classification.Six.Sort
