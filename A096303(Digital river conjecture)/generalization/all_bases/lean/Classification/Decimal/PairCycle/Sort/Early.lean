import Classification.Decimal.PairCycle.Sort.Defs

namespace Classification.Decimal.PairCycle.Sort
open Clock

def Advance (h : Nat) (f : Nat → Nat) :=
  ∀ {c p i : Nat} {w : Int}, State h f c p i w → i<10^h →
    trial D h c i w<((10^h:Nat):Int) →
    State h f c p (i+1) (trial D h c i w) ∧ Walk h c i w (i+1) (trial D h c i w)

private theorem initialReady {c p i : Nat} {w : Int} (mode : Mode c p)
    (tag : Signed c p i w) (nonneg : 0≤w) (time : i≤1) :
    PairCycle.Ready c p i w.toNat := by
  have t := tag.tag nonneg
  unfold PairCycle.Ready
  unfold Tag at t
  unfold Mode at mode
  split at t <;> omega

/-- A negative start either becomes nonnegative immediately, or its
    first two recovery gains together dominate the initial deficit. -/
theorem early {h c p : Nat} {w : Int} {f : Nat → Nat} (s : Scale h f)
    (adv : Advance h f) (g : State h f c p 0 w) (mode : Mode c p) :
    ∃ i x : Nat, i≤2 ∧ x≤w.toNat+9*h+1 ∧ State h f c p i (x:Nat) ∧ Walk h c 0 w i (x:Nat) ∧
      PairCycle.Ready c p i x := by
  by_cases ok : 0≤w
  · refine ⟨0,w.toNat,by decide,by omega,?_,?_,initialReady mode g.tag ok (by decide)⟩
    · rw [Int.toNat_of_nonneg ok];exact g
    rw [Int.toNat_of_nonneg ok];exact Walk.refl _ _ _ _
  have hh := s.big
  have big : 300*h+600<10^h := Reverse.growth D _ (by omega)
  have := g.floor
  have := s.high (10^h-1-0)
  have coeff := g.coeff
  have d := Speed.shortDigits (by omega : 64≤h) (by omega : (-1-w).toNat≤81*h)
  let z := trial D h c 0 w
  have eq : z=w+(9*h:Nat)+(c:Nat)-D.s (-1-w).toNat-1 := by
    unfold z
    rw [trial,if_neg ok,show D.s (0+1)=1 from D.small 1 (by decide)]
    rfl
  obtain ⟨gs,path⟩ := adv g (by omega) (by change z<((10^h:Nat):Int);omega)
  by_cases next : 0≤z
  · refine ⟨1,z.toNat,by decide,by omega,?_,?_,initialReady mode gs.tag next (by decide)⟩
    · rw [Int.toNat_of_nonneg next];exact gs
    rw [Int.toNat_of_nonneg next];exact path
  have d' := Speed.shortDigits (by omega : 64≤h) (by omega : (-1-z).toNat≤81*h)
  let y := trial D h c 1 z
  have eq' : y=z+(9*h:Nat)+(c:Nat)-D.s (-1-z).toNat-2 := by
    unfold y
    rw [trial,if_neg next,show D.s (1+1)=2 from D.small 2 (by decide)]
    rfl
  obtain ⟨last,past⟩ := adv gs (by omega) (by change y<((10^h:Nat):Int);omega)
  refine ⟨2,y.toNat,by decide,by omega,?_,?_,by unfold PairCycle.Ready;omega⟩
  · rw [Int.toNat_of_nonneg (by omega : 0≤y)];exact last
  rw [Int.toNat_of_nonneg (by omega : 0≤y)]
  exact path.trans past

/-- A small physical input lies near the top of the signed clock.
    Complementation gives a large digit sum on each of the first
    two nonnegative rows before a repeat. -/
theorem earlyHit {h v : Nat} {f : Nat → Nat} (s : Scale h f) (adv : Advance h f)
    (g : State h f 1 6 0 ((10^h:Nat)-1-(v:Int))) (small : v≤11*h) :
    ∃ i w, i≤1 ∧ State h f 1 6 i w ∧ Walk h 1 0 ((10^h:Nat)-1-(v:Int)) i w ∧
      (10^h:Nat)≤trial D h 1 i w := by
  have hh := s.big
  have big : 300*h+600<10^h := Reverse.growth D _ (by omega)
  have gain (x : Int) (top : x<((10^h:Nat):Int))
      (near : ((10^h:Nat):Int)≤x+((12*h:Nat):Int)) : 8*h≤D.s x.toNat := by
    let r := 10^h-1-x.toNat
    have d := Speed.shortDigits (by omega : 64≤h) (by unfold r;omega : r≤81*h)
    have e : D.s (10^h-1-r)+D.s r=9*h := D.complement h r (by change r<10^h;unfold r;omega)
    rw [show 10^h-1-r=x.toNat by unfold r;omega] at e
    omega
  let w : Int := (10^h:Nat)-1-(v:Int)
  have d := gain w g.top (by unfold w;omega)
  let z := trial D h 1 0 w
  by_cases hit : ((10^h:Nat):Int)≤z
  · exact ⟨0,w,by decide,g,Walk.refl _ _ _ _,hit⟩
  obtain ⟨next,path⟩ := adv g (by omega) (by change z<((10^h:Nat):Int);omega)
  have e : z=w+D.s w.toNat+1 := by
    unfold z
    rw [trial,if_pos (by unfold w;omega),D.s_zero]
    omega
  have upper : z<((10^h:Nat):Int) := by omega
  have near : ((10^h:Nat):Int)≤z+((3*h:Nat):Int) := by unfold w at e d;omega
  have d' := gain z upper (by omega)
  refine ⟨1,z,by decide,next,path,?_⟩
  rw [trial,if_pos (by omega),show D.s 1=1 from D.small 1 (by decide)]
  omega

end Classification.Decimal.PairCycle.Sort
