import Classification.Decimal.PairCycle.Sync.SeedCode

namespace Classification.Decimal.PairCycle.Sync
open PairCycle.Sort (tick finish Phase)

attribute [local irreducible] run starts finish

private theorem collectMem {v j a : Nat} {xs : List Nat}
    (h : v=a ∨ ∃ r∈xs, v=code j r) : v∈collect j a xs := by
  induction xs generalizing a with
  | nil => simpa [collect] using h
  | cons r xs ih =>
    have step : v=a ∨ v=code j r ∨ ∃ b∈xs, v=code j b := by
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
    code j r ∈ image j xs := by
  cases xs with
  | nil => contradiction
  | cons a xs =>
    rw [image]
    apply collectMem
    rw [List.mem_cons] at h
    rcases h with rfl|h
    · exact .inl rfl
    exact .inr ⟨_,h,rfl⟩

private theorem codeStep {j r : Nat} {y : Int} (small : j<100000)
    (enc : r=0 ∨ (r:Int)=5000+y) :
    code j r=0 ∨ (code j r:Int)=5000+tick 9998 0 (j+1) y := by
  unfold code
  split
  · exact .inl rfl
  next ok =>
    have e := enc.resolve_left (by omega)
    rw [tick,Nat.add_sub_cancel,Nat.add_zero j,digEq j small]
    by_cases pos : 5000≤r
    · rw [if_pos pos,if_pos (by omega : 0≤y),
        show y.toNat=r-5000 by omega,digEq _ (by omega)]
      omega
    rw [if_neg pos,if_neg (by omega : ¬0≤y),
      show (-1-y).toNat=4999-r by omega,digEq _ (by omega)]
    omega

private theorem follow {n t r : Nat} {y : Int} {xs : List Nat}
    (test : run n t xs=[14993]) (room : n≤t) (time : t≤100000)
    (mem : r∈xs) (enc : r=0 ∨ (r:Int)=5000+y) :
    finish 9998 0 t y=finish 9998 0 (t-n) 9993 := by
  induction n generalizing t r y xs with
  | zero =>
    rw [run] at test
    rw [test,List.mem_singleton] at mem
    rw [Nat.sub_zero,show y=9993 by omega]
  | succ n ih =>
    cases t with
    | zero => omega
    | succ t =>
      rw [run,Nat.add_sub_cancel] at test
      rw [finish,Nat.succ_sub_succ_eq_sub]
      exact ih test (by omega) (by omega)
        (imageMem mem) (codeStep (by omega) enc)

theorem seedSound (test : run 4101 10950 starts=[14993]) {y : Int} (lo : -4999≤y)
    (hi : y≤13526) (g : Phase 10950 y) :
    finish 9998 0 10950 y=finish 9998 0 6849 9993 := by
  let r := (5000+y).toNat
  change (y-10950+3)%9=3 at g
  have mem : r∈starts := by
    rw [starts,List.mem_map]
    refine ⟨r/9,List.mem_range.mpr ?_,?_⟩ <;> unfold r <;> omega
  exact follow test (by decide) (by decide) mem (.inr (by unfold r;omega))

end Classification.Decimal.PairCycle.Sync
