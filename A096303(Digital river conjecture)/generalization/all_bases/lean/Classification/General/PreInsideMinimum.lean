import Classification.General.PreInsideJump

/-! When the loss allows only one terminal mark, a prefix change forces a shorter remaining duration or a jump outside the permitted interval. -/
namespace Classification.General.PreFast.Sync
open Matched Prices
variable {b g k h n l m i j J V K L d w t lo hi u v M H s q a T W C e B N U Y : Nat}
  {allow : Int → Prop} {p π A : Int} {x y : Nat → Nat} {f f' : Nat → Nat → Nat}

open PreTerminal (Mark)
variable {F : Mark → Prop} {r : Obstruction.Row}

open FastGraph
open PreTag (roll stamp)
variable {c c' : Mark}

theorem min_time {P : Nat → Nat → Prop} (src : ∃ i t, P i t) :
    ∃ i t, P i t ∧ ∀ j s, P j s → t≤s := by
  obtain ⟨i,t,h⟩ := src
  induction t using Nat.strongRecOn generalizing i with
  | ind t ih =>
    by_cases earlier : ∃ j s, P j s ∧ s<t
    · obtain ⟨j,s,y,l⟩ := earlier
      exact ih s l j y
    exact ⟨i,t,h,fun j s e => Nat.le_of_not_gt (fun l => earlier ⟨j,s,e,l⟩)⟩

theorem no_cycle (hr : r ∈ Obstruction.rows) (hl : 8≤h) (ok : Group r i π)
    (jump : Jump r.b (period r))
    (space : 60+3*r.b≤10*(period r-Nat.gcd (period r) (r.b-1)))
    (all : ∀ j<period r, ∃ t, d-1≤t ∧ 10*t<10*(d+5)+3*r.b ∧
      roll r.b ((v+j*stride r.b)*r.b^(h+1)+t*r.b^h) p=π%↑(r.b-1)) : False := by
  let u := period r
  have pos : 0<u := (periods hr).1
  let G := Nat.gcd u (r.b-1)
  let Z := fun j => (v+j*stride r.b)*r.b
  let P := fun j t => j<u ∧ d-1≤t ∧ 10*t<10*(d+5)+3*r.b ∧
    roll r.b ((Z j+t)*r.b^h) p=π%↑(r.b-1)
  have occur (j : Nat) (hj : j<u) : ∃ t, P j t := by
    obtain ⟨t,l,w,hit⟩ := all j hj
    refine ⟨t,hj,l,w,?_⟩
    unfold Z
    rwa [Nat.add_mul,Nat.mul_assoc,← Nat.pow_succ']
  obtain ⟨t,first⟩ := occur 0 pos
  obtain ⟨j,t,⟨_,lo,_,hit⟩,least⟩ := min_time (P:=P) ⟨0,t,first⟩
  obtain ⟨k,lt,step⟩ := jump.next pos v j
  obtain ⟨s,other⟩ := occur k lt
  have order := least _ _ other
  obtain ⟨_,_,cap,next⟩ := other
  have eq := equal_mod hr hl ok hit next
  change Z k%u=(Z j+G)%u at step
  change (Z j+t)%u=(Z k+s)%u at eq
  rw [← Nat.mod_add_mod (Z k),step,Nat.mod_add_mod,Nat.add_assoc] at eq
  have gpos : 0<G := Nat.gcd_pos_of_pos_left _ pos
  change 60+3*r.b≤10*(u-G) at space
  have small : G+s-t<u := by omega
  have diff : u∣Z j+(G+s)-(Z j+t) := by
    have a := Nat.mod_add_div (Z j+(G+s)) u
    have b := Nat.mod_add_div (Z j+t) u
    rw [eq] at b
    exact ⟨(Z j+(G+s))/u-(Z j+t)/u,by rw [Nat.mul_sub];omega⟩
  have := Nat.le_of_dvd (by omega : 0<Z j+(G+s)-(Z j+t)) diff
  omega

theorem ChainEnd.unique {G : Chain.Graph Mark}
    (small : G.loss K<2*K) (one : G.ends K c) (two : G.ends K c') : c=c' := by
  have le := G.charge (K:=K)
  have size : Chain.card (G.ends K)<2 := Nat.lt_of_mul_lt_mul_left
    (Nat.lt_of_le_of_lt le (by rw [Nat.mul_comm];exact small))
  have finite : Chain.Bounded (G.ends K) := (G.fin K).sub (fun _ h => h.1)
  obtain ⟨xs,len,mem⟩ := finite.cover
  have a := mem c one
  have b := mem c' two
  cases xs with
  | nil => simp at a
  | cons x xs =>
    cases xs with
    | nil => simp at a b;exact a.trans b.symm
    | cons => simp only [List.length_cons] at len;omega

end Classification.General.PreFast.Sync
