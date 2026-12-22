import Classification.OctalWindow

namespace Classification.Octal

/-- Entry into the last block. The upper end of the right interval
    comes from the uniform passage theorem. -/
def Near (h M u : Nat) := 8*u≤9*(7*h) ∨ 8^h≤u+M

/-- A comparison started at time 0 or 1, or with a large enough
    nonnegative value at time 2. -/
def Early (M i x : Nat) := i≤2 ∧ (i=2 → 10≤x) ∧ x≤M

variable {p : Data} {s : Scale p} {u M i x a h : Nat}

theorem prepareSigned {w : Int}
    (hh : 40≤h) (ha : a≤2) (wide : 2*(7*h)≤M) (fit : M<8^h)
    (low : -(7*h:Nat)-1≤w) (high : w≤M)
    (g : O.Reaches (Clock.drift O h a) u (Clock.pos O h 0 w)) :
    ∃ i x, Early M i x ∧ O.Reaches (Clock.drift O h a) u (Clock.pos O h i x) := by
  by_cases hz : 0≤w
  · exact ⟨0,w.toNat,⟨by decide,by omega,by omega⟩,by rw [Int.toNat_of_nonneg hz];exact g⟩
  have room : O.D*h+a≤O.b^h := by change 7*h+a≤8^h;omega
  have v : Clock.Valid O h w := by
    change -((8^h:Nat):Int)≤w ∧ w<((8^h:Nat):Int);omega
  let z := Clock.trial O h a 0 w
  have r : O.Reaches (Clock.drift O h a) u (Clock.pos O h 1 z) :=
    O.reachTrans g ⟨1,Clock.step O room v 0⟩
  have eq : z=w+(7*h:Nat)+a-O.s (-1-w).toNat-1 := by
    unfold z
    rw [Clock.trial,if_neg hz,show O.s (0+1)=1 from O.small 1 O.nontriv]
    rfl
  have sm : 8*O.s (-1-w).toNat≤7*h :=
    Clock.smallDigits O h _ hh (by change _≤2*(7*h);omega)
  by_cases pos : 0≤z
  · exact ⟨1,z.toNat,⟨by decide,by omega,by omega⟩,by rw [Int.toNat_of_nonneg pos];exact r⟩
  have vz : Clock.Valid O h z := by
    change -((8^h:Nat):Int)≤z ∧ z<((8^h:Nat):Int);omega
  let y := Clock.trial O h a 1 z
  have e : y=z+(7*h:Nat)+a-O.s (-1-z).toNat-2 := by
    unfold y
    rw [Clock.trial,if_neg pos,show O.s (1+1)=2 from O.small 2 (by decide)]
    rfl
  have sz : 8*O.s (-1-z).toNat≤7*h :=
    Clock.smallDigits O h _ hh (by change _≤2*(7*h);omega)
  have large : 10≤y := by omega
  refine ⟨2,y.toNat,⟨by decide,by omega,by omega⟩,?_⟩
  rw [Int.toNat_of_nonneg (by omega : 0≤y)]
  exact O.reachTrans r ⟨1,Clock.step O room vz 1⟩

theorem prepare (hh : 40≤h) (ha : a≤2) (wide : 2*(7*h)≤M) (fit : M<8^h)
    (upper : u≤8^h+7*h) (near : Near h M u) :
    ∃ i x, Early M i x ∧ O.Reaches (Clock.drift O h a) u (Clock.pos O h i x) := by
  rcases near with left|right
  · let y := O.T (Clock.drift O h a) u
    have eq : y=u+O.s u+(8^h-7*h-a) := rfl
    have dig : 8*O.s u≤7*h := Clock.smallDigits O h u hh (by change u≤2*(7*h);omega)
    apply prepareSigned (w:=((8^h:Nat):Int)-1-y) hh ha wide fit (by omega) (by omega)
    rw [show Clock.pos O h 0 (((8^h:Nat):Int)-1-y)=y from Clock.start O h y]
    exact O.reachStep _ _
  apply prepareSigned (w:=((8^h:Nat):Int)-1-u) hh ha wide fit (by omega) (by omega)
  rw [show Clock.pos O h 0 (((8^h:Nat):Int)-1-u)=u from Clock.start O h u]
  exact O.reachRefl _ _

/-- The negative of the comparison phase, using a natural
    representative so it can be read by the physical label table. -/
def physicalLabel (a i x : Nat) := octLabel ((i+1+6*(x+a))%7)

theorem preparedLabel {c : Nat} (entry : Entry s c 0 u) (hx : x<8^s.h)
    (g : O.Reaches (Clock.drift O s.h p.a) u (Clock.pos O s.h i x)) :
    physicalLabel p.a i x=c := by
  have label : octLabel ((Clock.pos O s.h i x+Clock.drift O s.h p.a)%7)=c := by
    obtain ⟨k,eq⟩ := g
    rw [← eq,← Gate.termIter,table8.invariant (by decide : 2≤O.b) (by decide)
        (by decide : 7 ∣ O.b-1)]
    exact entry.2.1
  have pos := Clock.posEq O i (h:=s.h) (w:=x) (by change (x:Int)<((8^s.h:Nat):Int);omega)
  change (Clock.pos O s.h i x:Int)=(((i+1)*8^s.h:Nat):Int)-1-x at pos
  have m := Nat.mul_mod (i+1) (8^s.h) 7
  have hp := power s.h
  rw [hp,Nat.mul_one,Nat.mod_mod] at m
  have fit := s.fits
  unfold physicalLabel
  rw [show (i+1+6*(x+p.a))%7=(Clock.pos O s.h i x+Clock.drift O s.h p.a)%7 by
    change _=(Clock.pos O s.h i x+(8^s.h-7*s.h-p.a))%7;omega]
  exact label

end Classification.Octal
