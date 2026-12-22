import Classification.Six.Signed.Phase

namespace Classification.Six.Signed

/-- On the negative branch the complement is at most −1−x, and
    shifting the clock by e costs at most one digit unit. -/
theorem stepFloor {K e : Nat} {x : Int} (he : e≤1) (low : -(K:Int)≤2*x) (u : Nat) :
    -(R.s u:Int)≤step K e 0 (u+1) x := by
  rw [step,Nat.add_sub_cancel]
  split
  · omega
  have := R.s_self (-1-x).toNat
  have := R.addSmall u e
  omega

theorem lower {K e t u : Nat} {x y : Int} (big : 1294≤K) (he : e≤1) (time : t≤U K)
    (low : -(K:Int)≤2*x) (p : Path K e 0 t x u y) : -(K:Int)≤2*y := by
  apply p.along (fun _ v => -(K:Int)≤2*v) low
  intro j v _ early past
  have := stepFloor he past j
  have : R.s j≤5*(K/10) := R.lowInclusive (u:=K/10) (by omega) (by change j≤U K;omega)
  omega

/-- One final transition already gives the sharp lower bound for the
    output clock, with no further restriction on its digit length. -/
theorem edgeOne {K e t u : Nat} {x y : Int} (big : 1294≤K) (he : e≤1) (time : t≤U K)
    (low : -(K:Int)≤2*x) (p : Path K e 0 t x u y) (len : u+1≤t) :
    -(R.s u:Int)≤y := by
  obtain ⟨z,a,b⟩ := p.cut (Nat.le_succ u) len
  rw [b.unique (Path.one K e 0 u z)]
  exact stepFloor he (lower big he time low a) u

/-- With a short final clock, the same argument puts the signed
    output above minus one sixth of the drift parameter. -/
theorem edgeSixth {K e t u k : Nat} {x y : Int} (big : 1294≤K) (he : e≤1) (time : t≤U K)
    (low : -(K:Int)≤2*x) (p : Path K e 0 t x u y) (len : u+1≤t)
    (size : u<6^k) (room : 30*k≤K) : -(R.s u:Int)≤y ∧ -(K:Int)≤6*y := by
  have := edgeOne big he time low p len
  have : R.s u≤5*k := R.lowDigits k u size
  omega

theorem edge {K e t u k : Nat} {x y : Int} (big : 1294≤K) (he : e≤1) (time : t≤U K)
    (low : -(K:Int)≤2*x) (p : Path K e 0 t x u y) (len : u+2≤t)
    (size : u+2<6^k) (room : 30*k≤K) : -(R.s u:Int)≤y := by
  exact (edgeSixth big he time low p (by omega) (by omega : u<6^k) room).1

end Classification.Six.Signed
