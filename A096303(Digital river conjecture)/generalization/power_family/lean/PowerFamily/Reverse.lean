import PowerFamily.FwdBounds
namespace PowerFamily.Radix
variable (R : Radix)
local notation "D" => R.D
local notation "b" => R.b

/-- At index i, use f(i+1) before the update and f(i) afterward. -/
def Rev (C : Int) (H U : Nat) (aligned : Bool) :=
  ∀ c : Int, c≤C → ∃ f : Nat → Nat, ∀ i,
    H≤f i ∧ f i≤U ∧ ∀ x≤f (i+1),
      (aligned=true → R.EqD x ((i:Int)-c-1)) →
      (R.F x:Int)+c ≤ (f i:Int)+R.s i

theorem revMono {C C' : Int} {H H' U U' : Nat} {flag : Bool} (r : R.Rev C H U flag)
    (c : C'≤C) (l : H'≤H) (u : U≤U') : R.Rev C' H' U' flag := by
  intro j hj
  obtain ⟨f,hf⟩ := r j (by omega)
  exact ⟨f,fun i => ⟨Nat.le_trans l (hf i).1,Nat.le_trans (hf i).2.1 u,(hf i).2.2⟩⟩

/-- Step relative to M. The adjusted cost a can be negative. -/
def RevMove (a u v : Int) :=
  ∀ x : Nat, (x:Int) ≤ R.M+u → R.EqD x a → (R.F x:Int) ≤ R.M+v+a+1

theorem revMove (a u v : Int) (ha : -2≤a)
    (inj : (1≤a → D-1≤v) ∧ (a≤0 → 2*D+a-2≤v))
    (small : u < (R.M:Int)) (pos : ∀ z : Nat, (z:Int)≤u → R.EqD z (a-1) → (R.F z:Int) ≤ v+a) :
    R.RevMove a u v := by
  intro x hx h
  have l := R.low
  have m := R.squareLarge
  have k := R.Blarge
  by_cases bnd : x < R.M
  · let j := (D+a-2).toNat
    have e : R.EqD x ((R.M:Int)+1+j) := by
      obtain ⟨p,t⟩ := h
      obtain ⟨q,w⟩ := R.Mphase
      exact ⟨p-q-1,by rw [Int.mul_sub,Int.mul_sub,Int.mul_one]; unfold j;omega⟩
    obtain ⟨r,hr,_,phase,t⟩ := R.nearEdge (N:=R.M) 2 rfl (by omega) (by omega) bnd j e
    have d : R.EqD r (a-1) := by
      obtain ⟨p,z⟩ := phase
      exact ⟨p+1,by rw [Int.mul_add,Int.mul_one];unfold j at *;omega⟩
    by_cases g : 1≤a
    · have e : (r:Int) ≤ a-1 := by
        by_cases u : a-1<r
        · have := d.step u;omega
        omega
      have := inj.1 g
      omega
    have := inj.2 (by omega)
    have e : (r:Int) ≤ D+a-1 := by
      have p := d.trans (show R.EqD (a-1) (D+a-1) from ⟨-1,by rw [Int.mul_neg,Int.mul_one];omega⟩)
      by_cases j' : D+a-1 < (r:Int)
      · have := p.step j';omega
      omega
    omega
  let z := x-R.M
  have eq : R.EqD z (a-1) := by
    have t := h.sub R.Mphase
    rwa [show (x:Int)-R.M=z by unfold z;omega] at t
  have p := pos z (by unfold z;omega) eq
  have t := R.oneAboveM (x:=z) (by unfold z;omega)
  rw [show R.M+z=x by unfold z;omega] at t
  unfold F z at *
  omega

theorem revStable {a : Int} (h : 1 ≤ a) : R.RevMove a (D-1) (D-1) := by
  have := R.low
  have := R.squareLarge
  apply R.revMove _ _ _ (by omega) (by omega) (by omega)
  intro z l e
  have t : (z:Int)≤a-1 := by
    by_cases p : a-1<z
    · have := e.step p;omega
    omega
  unfold F
  rw [R.small z (by have := R.base;omega)]
  omega

theorem revMinus : R.Rev (-1) R.M (R.M+2*D) true := by
  intro c hc
  let f := fun i : Nat => if i=0 then R.M+2*D else R.M+D-1
  have l := R.low
  have p := R.base
  refine ⟨f,fun i => ?_⟩
  refine ⟨by unfold f;split <;> omega,by unfold f;split <;> omega,?_⟩
  intro x hx al
  have a := al rfl
  let t := (R.s i:Int)-c-1
  have e : R.EqD x t := by
    obtain ⟨n,w⟩ := a
    obtain ⟨m,v⟩ := R.digitPhase i
    exact ⟨m+n,by rw [Int.mul_add];unfold t;omega⟩
  unfold f at *
  rw [if_neg (by omega : i+1≠0)] at hx
  split
  next hi =>
    have := R.squareLarge
    have r : R.RevMove t (D-1) (2*D) := by
      apply R.revMove _ _ _ (by unfold t;omega) (by unfold t;omega) (by omega)
      intro z hz _
      have := R.s_self z
      unfold t F;omega
    have u := r x (by omega) e
    unfold t at *
    omega
  next ne =>
    have := R.s_pos i (by omega)
    have q := R.revStable (a:=t) (by unfold t;omega) x (by omega) e
    unfold t at *
    omega

end PowerFamily.Radix
