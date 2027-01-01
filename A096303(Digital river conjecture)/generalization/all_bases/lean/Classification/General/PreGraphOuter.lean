import Classification.General.PreGraphRotation

/-! A single price test for a prefix of the candidate digits. For each failed digit, group the duration by intervals of one full rotation period. -/
namespace Classification.General.PreFast.FastGraph
open Matched Chain
open PreTerminal (Mark Seen Event)
variable {b h g k F B J l i j q d n t K L U N W M lo hi u v s H T Y : Nat}
  {allow : Int → Prop} {p A π : Int} {x y : Nat → Nat} {c a e : Mark} {P : Mark → Prop}

open PreTag (roll)
variable {r : Obstruction.Row}

open Sync (Charge OuterDigit EndsLate steps)

def digitTest (b K R d : Nat) :=
  ∃ j m e, OuterDigit b d j m e ∧
    10*(K+(d+e)+4)+3*b≤10*steps b d ∧ 10*(d+e+1)+3*b≤10*R

structure Outer (b u n K B W : Nat) : Prop where
  depth_ok : K≤depth b
  copies : B*(W-1)<n
  slots : ∀ i<n, digitTest b K (B*u) (i+3)

def digits (n d : Nat) := 3≤d ∧ d<n+3

theorem Outer.valid (o : Outer b u n K B W) (ok : digits n d) (hb : 128≤b) :
    1≤d ∧ Sync.delay b d<b := by
  obtain ⟨j,m,e,test,_,_⟩ := o.slots (d-3) (by unfold digits at ok;omega)
  have := test.top
  unfold digits at ok
  unfold Sync.delay;omega

def RecordAt (b h g u B : Nat) (π : Int) (c : Mark) (i : Nat) :=
  ∃ t, 2≤t ∧ (t-2)/u<B ∧ i+3+3+t≤b ∧ Charge b h g (i+3) t c π

theorem per_mark (hr : r ∈ Obstruction.rows) (deep : 8≤h)
    (phase : Group r i π) (c : Mark) (n B g : Nat) :
    Fits (fun j => j<n ∧ RecordAt r.b h g (period r) B π c j) B := by
  have blocks : Fits (fun j => j<B) B := ⟨List.range B,by simp,by simp⟩
  let R := fun j a => ∃ t, 2≤t ∧ (t-2)/period r=j ∧ a+3+3+t≤r.b ∧
    Charge r.b h g (a+3) t c π
  apply blocks.map (R:=R)
  · rintro l ⟨_,t,low,short,fit,cost⟩
    exact ⟨_,short,t,low,rfl,fit,cost⟩
  rintro j _ a b' _ _ ⟨t,l,x,z,one⟩ ⟨s,left,y,w,two⟩
  have eq := same_duration hr deep phase l left one.phase two.phase (x.trans y.symm)
  subst s
  have := (Obstruction.row_radix hr).1
  have := Charge.unique (by omega) z w one two
  omega

theorem outer (hr : r ∈ Obstruction.rows) (setup : Sync.Setup r.b h g (Group r i))
    (rules : Rules r.b h g L (Group r i) P) (price : Outer r.b (period r) n K B W)
    (small : lost r.b g L (Group r i) h<K*W) (phase : Group r i π) :
    ∃ d, digits n d ∧ EndsLate r.b h d g (Group r i) π := by
  apply Classical.byContradiction
  intro none
  let G := transfer r.b h g L (Group r i)
  have finite : Bounded (G.ends K) := (G.fin K).sub (fun _ h => h.1)
  have cover : Fits (fun j => j<n) (card (G.ends K)*B) := by
    apply finite.cover.product (R:=RecordAt r.b h g (period r) B π)
    · intro a ha
      obtain ⟨j,m,e,test,room,width⟩ := price.slots a ha
      have bad : ¬EndsLate r.b h (a+3) g (Group r i) π :=
        fun yes => none ⟨a+3,⟨by omega,by omega⟩,yes⟩
      obtain ⟨c,t,endAt,l,r',w,cost⟩ := outer_cost setup rules test room bad
      have cut : (t-2)/period r<B :=
        (Nat.div_lt_iff_lt_mul (periods hr).1).mpr (by omega)
      exact ⟨c,endAt,t,by omega,cut,w,cost⟩
    exact fun c _ => per_mark hr setup.long phase c n B g
  have size := cover.bound
  rw [full] at size
  have high : W≤card (G.ends K) := by
    apply Nat.le_of_not_gt;intro low
    have := Nat.mul_le_mul_left B (by omega : card (G.ends K)≤W-1)
    rw [Nat.mul_comm B] at this
    have := price.copies
    omega
  exact Nat.not_le.mpr small (Nat.le_trans (Nat.mul_le_mul_left K high)
    (Nat.le_trans G.charge (G.monotone price.depth_ok)))

end Classification.General.PreFast.FastGraph
