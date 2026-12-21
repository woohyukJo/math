import Classification.Six.Signed.Seed.Test

namespace Classification.Six.Signed

open Seed
attribute [local irreducible] scan starts run

private theorem collectMem {v j a : Nat} {xs : List Nat}
    (h : v=a ∨ ∃ r∈xs, v=encodeStep j r) : v∈collect j a xs := by
  induction xs generalizing a with
  | nil => simpa [collect] using h
  | cons r xs ih =>
    have step : v=a ∨ v=encodeStep j r ∨ ∃ b∈xs, v=encodeStep j b := by
      rcases h with e|⟨b,q,e⟩
      · exact .inl e
      rw [List.mem_cons] at q
      rcases q with rfl|q
      · exact .inr (.inl e)
      exact .inr (.inr ⟨b,q,e⟩)
    rw [collect]
    split
    next eq =>
      rw [eq] at step
      exact ih (step.elim Or.inl id)
    rw [List.mem_cons]
    exact step.imp_right ih

private theorem imageMem {r j : Nat} {xs : List Nat} (h : r∈xs) :
    encodeStep j r ∈ image j xs := by
  cases xs with
  | nil => contradiction
  | cons a xs =>
    rw [image]
    apply collectMem
    rw [List.mem_cons] at h
    rcases h with rfl|h
    · exact .inl rfl
    exact .inr ⟨_,h,rfl⟩

private theorem encodeSound {j r : Nat} {y : Int} (small : j<46656)
    (enc : r=0 ∨ (r:Int)=650+y) :
    encodeStep j r=0 ∨ (encodeStep j r:Int)=650+step 1294 0 0 (j+1) y := by
  unfold encodeStep
  split
  · exact .inl rfl
  next ok =>
    have e := enc.resolve_left (by omega)
    rw [step,Nat.add_sub_cancel,Nat.add_zero j,digEq j small]
    by_cases pos : 650≤r
    · rw [if_pos pos,if_pos (by omega : 0≤y),show y.toNat=r-650 by omega,digEq _ (by omega)]
      omega
    rw [if_neg pos,if_neg (by omega : ¬0≤y),
      show (-1-y).toNat=649-r by omega,digEq _ (by omega)]
    omega

private theorem follow {n t r v : Nat} {y : Int} {xs : List Nat}
    (test : scan n t xs=[v]) (ok : 0<v) (room : n≤t) (time : t≤46656)
    (mem : r∈xs) (enc : r=0 ∨ (r:Int)=650+y) :
    run 1294 0 0 t y=run 1294 0 0 (t-n) ((v:Int)-650) := by
  induction n generalizing t r y xs with
  | zero =>
    rw [scan] at test
    rw [test,List.mem_singleton] at mem
    rw [Nat.sub_zero,show y=(v:Int)-650 by omega]
  | succ n ih =>
    cases t with
    | zero => omega
    | succ t =>
      rw [scan,Nat.add_sub_cancel] at test
      rw [run,Nat.succ_sub_succ_eq_sub]
      exact ih test (by omega) (by omega) (imageMem mem) (encodeSound (by omega) enc)

private theorem phaseMod (m : Nat) (y : Int) :
    phase 0 (4*m) y=((y-((4*m:Nat):Int)+(0:Nat)+2)%5).toNat%5 := by
  have pow : ∀ n : Nat, 2^(4*n)%5=1 := by
    intro n
    induction n with
    | zero => decide
    | succ n ih =>
      rw [Nat.mul_succ,Nat.pow_add,Nat.mul_mod,ih]
  rw [phase,Nat.mul_mod,pow,Nat.one_mul,Nat.mod_mod]

private theorem residueClass {y : Int} (a : phase 0 1296 y=1) : y%5=0 := by
  rw [show 1296=4*324 from rfl,phaseMod] at a
  omega

/-- At clock 214 all 507 allowed inputs have the same remaining path. -/
theorem seedAt214 {y : Int} (hy : -647≤y ∧ y≤1889) (a : phase 0 1296 y=1) :
    run 1294 0 0 1296 y=run 1294 0 0 214 1301 := by
  have := residueClass a
  let r := (650+y).toNat
  have mem : r∈starts := by
    rw [starts,List.mem_map]
    refine ⟨r/5-1,List.mem_range.mpr ?_,?_⟩ <;> unfold r <;> omega
  exact follow firstStage (by decide) (by decide) (by decide) mem (.inr (by unfold r;omega))

theorem seedValue {y : Int} (hy : -647≤y ∧ y≤1889) (a : phase 0 1296 y=1) :
    run 1294 0 0 1296 y=1349 := by
  rw [seedAt214 hy a]
  have e := follow (r:=1951) (y:=1301) lastStage (by decide) (by decide)
    (by decide) (by decide) (by decide)
  rw [Nat.sub_self,run] at e
  exact e

theorem seed {y z : Int} (hy : -647≤y ∧ y≤1889) (hz : -647≤z ∧ z≤1889)
    (a : phase 0 1296 y=1) (b : phase 0 1296 z=1) :
    run 1294 0 0 1296 y=run 1294 0 0 1296 z :=
  (seedValue hy a).trans (seedValue hz b).symm

end Classification.Six.Signed
