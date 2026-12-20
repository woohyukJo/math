import PowerFamily.SeedCost
namespace PowerFamily.Radix
variable (R : Radix)
local notation "D" => R.D
local notation "b" => R.b

def count (i : Nat) := (i-(R.B-b+2))+(min i (R.B-b)-(R.B-2*b+3))

theorem seedScale : R.seedTop+1 ≤ R.B-2*b ∧ 2*b ≤ R.B := by
  have := R.squareLarge
  have := R.base
  have := R.low
  rw [R.cube]
  unfold seedTop
  omega

theorem budget : R.M+13*D ≤ R.param R.k₀+b*R.count R.B := by
  have s := R.seedScale
  have e := R.base
  have d := R.low
  have h := R.seedParamBounds
  have v : R.count R.B+5=2*b := by unfold count;omega
  have m := Nat.mul_le_mul_right D d
  have j := congrArg (fun x => b*x) v
  dsimp only at j
  rw [R.square]
  rw [e] at j ⊢
  arith

theorem countStep (i : Nat) (_hi : R.seedTop<i) (hu : i<R.B) :
    R.count (i+1)=R.count i ∨
    (R.count (i+1)=R.count i+1 ∧ 2*D+2 ≤ R.s i) := by
  have s := R.seedScale
  have := R.large
  by_cases h : R.count (i+1)=R.count i
  · exact .inl h
  unfold count at *
  have a : R.B-2*b+3≤i ∧ (i<R.B-b ∨ R.B-b+2≤i) := by omega
  exact .inr ⟨by omega,R.seedHigh i a.1 hu a.2⟩

theorem alignedDrop (x y : Int) (h : R.EqD (y+1) x) (u : y≤x+D-2) :
    y ≤ x-1 ∧ (y≤x-2 → y+D+1≤x) := by
  refine ⟨?_,fun l => by have := h.symm.step (by omega);omega⟩
  by_cases l : x<y+1
  · have := h.step l;omega
  omega

theorem seedAlign {T : Nat} {y : Nat → Int} (ht : R.B ≤ T)
    (tr : R.Trace (R.param R.k₀) 0 T y) (align : R.EqD (y R.B) (-1)) :
    ∀ i ≤ R.B, R.EqD (y i) ((i:Int)-2) := by
  have p := R.paramPhase (show 0 < R.k₀ by have := R.k₀_bounds;omega)
  have start : R.EqD (y R.B) ((R.B:Int)-2) := by
    have a := (R.powPhase 3).sub (EqD.refl 2)
    exact align.trans a.symm
  have aux (n i : Nat) (h : i+n=R.B) : R.EqD (y i) ((i:Int)-2) := by
    induction n generalizing i with
    | zero => rw [Nat.add_zero] at h;rw [h];exact start
    | succ n ih =>
      obtain ⟨m,e⟩ := ih (i+1) (by omega)
      have a := R.updatePhase p i (y (i+1))
      rw [← tr _ (by omega)] at a
      obtain ⟨q,d⟩ := a
      exact ⟨2*m+q,by arith⟩
  exact fun i hi => aux (R.B-i) i (by omega)

theorem seedUpper {T : Nat} {y : Nat → Int} (ht : R.B ≤ T)
    (tr : R.Trace (R.param R.k₀) 0 T y) (align : R.EqD (y R.B) (-1))
    (lo : -3*(D:Int)-3 ≤ y R.B) (up : y R.B ≤ (R.M:Int)+13*D) :
    -3*(D:Int) ≤ y R.seedTop ∧ y R.seedTop ≤ (R.param R.k₀:Int)+D := by
  have pos := R.low
  have d := R.base
  have hK := R.seedParamBounds
  have hB := R.seedScale
  have phase := R.seedAlign ht tr align
  let bound := fun i => if i=R.seedTop then D else b*R.count i
  have aux (n i : Nat) (e : i+n=R.B) (l : R.seedTop ≤ i) :
      -3*(D:Int)-3 ≤ y i ∧ (i<R.B → -3*(D:Int) ≤ y i) ∧ y i ≤ (R.M:Int)+13*D ∧ y i ≤ (R.param R.k₀:Int)+bound i := by
    induction n generalizing i with
    | zero =>
      rw [Nat.add_zero] at e
      subst i
      have := R.budget
      unfold bound
      rw [if_neg (by omega : R.B≠R.seedTop)]
      omega
    | succ n ih =>
      have inb := ih (i+1) (by omega) (by omega)
      have c := R.seedCost i l (by omega)
      have t := tr i (by omega)
      unfold update at t
      split at t
      next nonneg =>
        have u := R.seedDigits (y (i+1)).toNat (by omega)
        have g : R.EqD (y i+1) (y (i+1)) := by
          have q := (phase i (by omega)).offset 1
          rw [show (i:Int)-2+1=((i+1:Nat):Int)-2 by omega] at q
          exact q.trans (phase (i+1) (by omega)).symm
        by_cases h : i = R.seedTop
        · have z : bound (i+1)=0 := by
            unfold bound count
            rw [if_neg (by omega : i+1 ≠ R.seedTop),show i+1-(R.B-b+2)=0 by omega,
              show min (i+1) (R.B-b)-(R.B-2*b+3)=0 by omega]
            simp
          unfold bound at *
          rw [if_pos h]
          omega
        have := c.2.2 (by omega)
        have dec := R.alignedDrop _ _ g (by omega)
        unfold bound at *
        rw [if_neg (by omega : i+1 ≠ R.seedTop)] at inb
        rw [if_neg h]
        rcases R.countStep i (by omega) (by omega) with w|⟨w,high⟩
        · rw [w] at inb;omega
        rw [w,Nat.mul_succ] at inb
        omega
      next neg =>
        have h := R.seedDigits (-1-y (i+1)).toNat (by have := R.squareLarge;omega)
        rw [Nat.add_zero i] at t
        omega
  have a := aux (R.B-R.seedTop) R.seedTop (by omega) (by omega)
  simpa [bound] using And.intro (a.2.1 (by omega)) a.2.2.2

/-- The synchronizing word works even for k₀ = D/4+3. A negative state
    need only return to the interval, not necessarily above zero. -/
theorem seed {T : Nat} {y : Nat → Int} (ht : R.B ≤ T)
    (tr : R.Trace (R.param R.k₀) 0 T y) (align : R.EqD (y R.B) (-1))
    (lo : -3*(D:Int)-3 ≤ y R.B) (up : y R.B ≤ (R.M:Int)+13*D) :
    y R.seedTime=(D:Int)*(R.k₀-3:Int)-2 := by
  have lens := R.seedScale
  have hlo := R.seedUpper ht tr align lo up
  have phase := R.seedAlign ht tr align R.seedTop (by omega)
  have eq : R.EqD ((R.seedTop:Int)-2) (-1) := by
    refine ⟨((b^2:Nat):Int)+1,?_⟩
    unfold seedTop seedTime
    rw [Int.natCast_add,Int.natCast_mul,Int.mul_add,Int.mul_one]
    have := R.base
    omega
  exact R.synchronize (by omega) tr (phase.trans eq) hlo.1 hlo.2

end PowerFamily.Radix
