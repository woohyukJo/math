import Classification.Decimal.Blocks
import Classification.Decimal.Path

namespace Classification.Decimal

/-- Entry into the last block. The upper end of the right interval
    comes from the uniform passage theorem. -/
def Near (h M u : Nat) := 8*u≤9*(9*h) ∨ 10^h≤u+M

/-- A comparison started at time 0 or 1, or with a large enough
    nonnegative value at time 2. -/
def Early (M i x : Nat) := i≤2 ∧ (i=2 → 10≤x) ∧ x≤M

variable {s : Scale} {u M i x h : Nat}

theorem prepareSigned {w : Int}
    (hh : 40≤h) (wide : 2*(9*h)≤M) (fit : M<10^h)
    (low : -(9*h:Nat)-1≤w) (high : w≤M)
    (g : D.Reaches (Clock.drift D h 2) u (Clock.pos D h 0 w)) :
    ∃ i x, Early M i x ∧ D.Reaches (Clock.drift D h 2) u (Clock.pos D h i x) := by
  by_cases hz : 0≤w
  · exact ⟨0,w.toNat,⟨by decide,by omega,by omega⟩,by rw [Int.toNat_of_nonneg hz];exact g⟩
  have room : D.D*h+2≤D.b^h := by change 9*h+2≤10^h;omega
  have v : Clock.Valid D h w := by
    change -((10^h:Nat):Int)≤w ∧ w<((10^h:Nat):Int);omega
  let z := Clock.trial D h 2 0 w
  have r : D.Reaches (Clock.drift D h 2) u (Clock.pos D h 1 z) :=
    D.reachTrans g ⟨1,Clock.step D room v 0⟩
  have eq : z=w+(9*h:Nat)+2-D.s (-1-w).toNat-1 := by
    unfold z
    rw [Clock.trial,if_neg hz,show D.s (0+1)=1 from D.small 1 D.nontriv]
    rfl
  have sm : 8*D.s (-1-w).toNat≤9*h :=
    Clock.smallDigits D h _ hh (by change _≤2*(9*h);omega)
  by_cases pos : 0≤z
  · exact ⟨1,z.toNat,⟨by decide,by omega,by omega⟩,by rw [Int.toNat_of_nonneg pos];exact r⟩
  have vz : Clock.Valid D h z := by
    change -((10^h:Nat):Int)≤z ∧ z<((10^h:Nat):Int);omega
  let y := Clock.trial D h 2 1 z
  have e : y=z+(9*h:Nat)+2-D.s (-1-z).toNat-2 := by
    unfold y
    rw [Clock.trial,if_neg pos,show D.s (1+1)=2 from D.small 2 (by decide)]
    rfl
  have sz : 8*D.s (-1-z).toNat≤9*h :=
    Clock.smallDigits D h _ hh (by change _≤2*(9*h);omega)
  have large : 10≤y := by omega
  refine ⟨2,y.toNat,⟨by decide,by omega,by omega⟩,?_⟩
  rw [Int.toNat_of_nonneg (by omega : 0≤y)]
  exact D.reachTrans r ⟨1,Clock.step D room vz 1⟩

theorem prepare (hh : 40≤h) (wide : 2*(9*h)≤M) (fit : M<10^h)
    (upper : u≤10^h+9*h) (near : Near h M u) :
    ∃ i x, Early M i x ∧ D.Reaches (Clock.drift D h 2) u (Clock.pos D h i x) := by
  rcases near with left|right
  · let y := D.T (Clock.drift D h 2) u
    have eq : y=u+D.s u+(10^h-9*h-2) := rfl
    have dig : 8*D.s u≤9*h := Clock.smallDigits D h u hh (by change u≤2*(9*h);omega)
    apply prepareSigned (w:=((10^h:Nat):Int)-1-y) hh wide fit (by omega) (by omega)
    rw [show Clock.pos D h 0 (((10^h:Nat):Int)-1-y)=y from Clock.start D h y]
    exact D.reachStep _ _
  apply prepareSigned (w:=((10^h:Nat):Int)-1-u) hh wide fit (by omega) (by omega)
  rw [show Clock.pos D h 0 (((10^h:Nat):Int)-1-u)=u from Clock.start D h u]
  exact D.reachRefl _ _

/-- The physical unit label at entry implies the comparison phase
    is nonzero modulo three at any reachable point of the block. -/
theorem preparedLabel (entry : Entry s 0 u) (hx : x<10^s.h)
    (g : D.Reaches (Clock.drift D s.h 2) u (Clock.pos D s.h i x)) :
    Ascend.allowed 2 i x=true := by
  have label : decLabel ((Clock.pos D s.h i x+Clock.drift D s.h 2)%9)=1 := by
    obtain ⟨k,eq⟩ := g
    rw [← eq,← Gate.termIter,table10.invariant (by decide : 2≤D.b) (by decide)
        (by decide : 9 ∣ D.b-1)]
    exact entry.2.1
  rw [decimalLabel] at label
  have pos := Clock.posEq D i (h:=s.h) (w:=x) (by change (x:Int)<((10^s.h:Nat):Int);omega)
  change (Clock.pos D s.h i x:Int)=(((i+1)*10^s.h:Nat):Int)-1-x at pos
  have m := Nat.mul_mod (i+1) (10^s.h) 9
  have hp := power s.h
  rw [hp,Nat.mul_one,Nat.mod_mod] at m
  have fit := s.large
  rw [Ascend.allowed,decide_eq_true_eq]
  intro bad
  have div : 3 ∣ Clock.pos D s.h i x+Clock.drift D s.h 2 := by
    change 3 ∣ Clock.pos D s.h i x+(10^s.h-9*s.h-2)
    omega
  have common := Nat.dvd_gcd div (by decide : 3 ∣ 9)
  rw [label] at common
  omega

end Classification.Decimal
