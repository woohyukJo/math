import Classification.Seven.Rows.Follow

namespace Classification.Seven.Rows
open Clock

variable {h i j : Nat} {v : Nat → Int} {w z : Int}

/-- The signed comparison with shift one is the physical trial at
    coefficient two, on both signs. -/
private theorem trialEq (h i : Nat) (w : Int) :
    trial R h 2 i w=Late.step h 1 i w := by
  rw [trial,Late.step]
  split
  · rfl
  change w+(6*h:Nat)+2-R.s (-1-w).toNat-R.s (i+1)=_
  omega

private theorem followPlain (g : Flow h 2 v) (eq : v i=w)
    (stop : j≤7^h) (clean : ∀ t, i≤t → t<7^h → ¬Repeat h 2 t (v t))
    (p : Late.Run h 1 i w j z) : v j=z := by
  induction p with
  | refl => exact eq
  | @next t j x y _ rest ih =>
    have := rest.order
    have next := g.plain (by omega : t<7^h) (clean t (by omega) (by omega))
    rw [eq,trialEq] at next
    exact ih next stop (fun k a b => clean k (by omega) b)

private theorem followReset (g : Flow h 2 v) (lt : i<7^h)
    (eq : current h 2 i (v i)=w) (stop : j≤7^h)
    (clean : ∀ t, i<t → t<7^h → ¬Repeat h 2 t (v t))
    (p : Late.Run h 1 i w j z) : z=w ∨ v j=z := by
  cases p with
  | refl => exact .inl rfl
  | next _ rest =>
    have step := g.tick _ lt
    rw [eq,trialEq] at step
    exact .inr (followPlain g step stop (fun t a b => clean t a b) rest)

private theorem resetTag (g : Flow h 2 v) (lt : i<7^h)
    (hit : Repeat h 2 i (v i)) : Tagged 2 0 i (current h 2 i (v i)).toNat := by
  have room : 300*h+600<7^h := Reverse.growth R _ (by have := g.big;omega)
  have pos := (repeatSmall R (a:=2) (by change 6*h+2≤7^h;omega)
    (g.valid (Nat.le_of_lt lt)) hit).1
  have tag := g.code _ (Nat.le_of_lt lt)
  have := residue i
  have := residue (v i).toNat
  have := power h
  unfold Repeat at hit
  unfold Tagged phase current
  rw [if_pos hit]
  rw [trial,if_pos pos] at hit ⊢
  unfold Code at tag
  omega

theorem again {h i : Nat} {v : Nat → Int} (g : Flow h 2 v) (time : i≤7^(h-2))
    (hit : Repeat h 2 i (v i)) :
    ∃ j, i<j ∧ j<7^h ∧ Repeat h 2 j (v j) := by
  have hh := g.big
  have room : 300*h+600<7^h := Reverse.growth R _ (by omega)
  have lt : i<7^h := Nat.lt_of_le_of_lt time (R.powStrict (by omega : h-2<h))
  obtain ⟨pos,small⟩ := g.reset lt hit
  have hpath := Late.force (by decide : 1≤1) time (resetTag g lt hit)
  rw [Nat.sub_add_cancel (by omega : 2≤h)] at hpath
  obtain ⟨j,y,endAt,top,p⟩ := hpath
  apply Classical.byContradiction
  intro none
  have clean : ∀ t, i<t → t<7^h → ¬Repeat h 2 t (v t) :=
    fun t a b r => none ⟨t,a,b,r⟩
  rw [Int.toNat_of_nonneg pos] at p
  have eq := followReset g lt rfl endAt clean p
  have := g.high _ endAt
  omega

private theorem shortDigits {x : Nat} (hh : 10000≤h) (low : x≤10*h) : R.s x≤h := by
  have grow : 300*(h/6)+600<7^(h/6) := Reverse.growth R _ (by omega)
  have : R.s x≤6*(h/6) := R.lowDigits (h/6) _ (by change x<7^(h/6);omega)
  omega

theorem fromSmall {h : Nat} {v : Nat → Int} (g : Flow h 2 v) :
    ∃ j, j<7^h ∧ Repeat h 2 j (v j) := by
  apply Classical.byContradiction
  intro no
  have clean (t : Nat) (lt : t<7^h) : ¬Repeat h 2 t (v t) := fun r => no ⟨t,lt,r⟩
  have hh := g.big
  have room : 300*h+600<7^h := Reverse.growth R _ (by omega)
  have ready : ∃ i, i≤2 ∧ 0≤v i ∧ i+1≤(v i).toNat+2 := by
    by_cases pos : 0≤v 0
    · exact ⟨0,by decide,pos,by omega⟩
    have := g.low 0 (by omega)
    have := shortDigits hh (by omega : (-1-v 0).toNat≤10*h)
    have first := g.plain (by omega : 0<7^h) (clean _ (by omega))
    rw [trial,if_neg pos,show R.s (0+1)=1 from R.small _ R.nontriv] at first
    change v 1=v 0+(6*h:Nat)+2-R.s (-1-v 0).toNat-1 at first
    by_cases next : 0≤v 1
    · exact ⟨1,by decide,next,by omega⟩
    have := shortDigits hh (by omega : (-1-v 1).toNat≤10*h)
    have second := g.plain (by omega : 1<7^h) (clean _ (by omega))
    rw [trial,if_neg next,show R.s (1+1)=2 from R.small _ (by decide)] at second
    change v 2=v 1+(6*h:Nat)+2-R.s (-1-v 1).toNat-2 at second
    exact ⟨2,by decide,by omega,by omega⟩
  obtain ⟨i,time,pos,low⟩ := ready
  have tag := (g.code i (by omega)).tag pos
  obtain ⟨j,y,endAt,hit,path⟩ := Seven.exit (.inr rfl) tag
    (Nat.pow_dvd_pow 7 (by omega : 2≤h)) (by omega) low
  obtain ⟨t,_,lt,r⟩ := forced g (Int.toNat_of_nonneg pos).symm endAt hit path
  exact no ⟨t,by omega,r⟩

end Classification.Seven.Rows
