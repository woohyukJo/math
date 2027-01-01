import Classification.General.PreInsideMeet

/-! Vary the clock prefix in steps of b(b-1). At every actual period a suitable multiple advances the remaining duration by its common divisor with b-1. -/
namespace Classification.General.PreFast.Sync
open Matched Prices
variable {b g k h n l m i j J V K L d w t lo hi u v M H s q a T W C e B N U Y : Nat}
  {allow : Int → Prop} {p π A : Int} {x y : Nat → Nat} {f f' : Nat → Nat → Nat}

open PreTerminal (Mark)
variable {F : Mark → Prop} {r : Obstruction.Row}

open FastGraph
open PreTag (roll stamp)
variable {A D P R Z : Nat} {c c' : Mark}

def stride (b : Nat) := (b-1)*b
def Jump (b u : Nat) :=
  ∃ j<u, j*(stride b*b)%u=Nat.gcd u (b-1)%u

def canJump (r : Obstruction.Row) :=
  (List.range (period r)).any fun j =>
    j*(stride r.b*r.b)%period r == Nat.gcd (period r) (r.b-1)%period r

set_option maxRecDepth 10000 in
set_option maxHeartbeats 10000000 in
theorem jumps : WideWitness.broad.all (fun u => canJump u.1) = true := by
  decide +kernel

theorem jump {D : Requests.Data} (mem : (r,D) ∈ Requests.records) (hb : 128≤r.b) :
    Jump r.b (period r) := by
  have row : (r,D) ∈ WideWitness.broad := List.mem_filter.mpr ⟨mem,decide_eq_true hb⟩
  have test : canJump r=true := List.all_eq_true.mp jumps _ row
  unfold canJump at test
  obtain ⟨j,mem,eq⟩ := List.any_eq_true.mp test
  exact ⟨j,List.mem_range.mp mem,beq_iff_eq.mp eq⟩

theorem equal_mod (hr : r ∈ Obstruction.rows) (hl : 8≤h) (ok : Group r i π)
    (one : roll r.b (s*r.b^h) p=π%↑(r.b-1))
    (two : roll r.b (t*r.b^h) p=π%↑(r.b-1)) : s%period r=t%period r := by
  have step (j k : Nat) (le : k≤j)
      (first : roll r.b (j*r.b^h) p=π%↑(r.b-1))
      (second : roll r.b (k*r.b^h) p=π%↑(r.b-1)) : j%period r=k%period r := by
    have dvd : period r ∣ j-k := by
      apply period_return hr hl ok
      rw [← second,PreTag.roll_add,← Nat.add_mul,Nat.sub_add_cancel le,first,second]
    obtain ⟨m,mul⟩ := dvd
    rw [show j=k+period r*m by omega,Nat.add_mul_mod_self_left]
  rcases Nat.le_total s t with l|l
  · exact (step _ _ l two one).symm
  exact step _ _ l one two

theorem Jump.next (walk : Jump b u) (pos : 0<u) (v i : Nat) :
    ∃ j<u, ((v+j*stride b)*b)%u=((v+i*stride b)*b+Nat.gcd u (b-1))%u := by
  obtain ⟨r,_,eq⟩ := walk
  refine ⟨(i+r)%u,Nat.mod_lt _ pos,?_⟩
  rw [Nat.add_mul,Nat.add_mul v (i*stride b),Nat.mul_assoc i,Nat.mul_assoc ((i+r)%u),
    Nat.add_assoc,← Nat.add_mod_mod (v*b),Nat.mod_mul_mod,← Nat.add_mod_mod (v*b)
      (i*(stride b*b)+Nat.gcd u (b-1)),Nat.add_mul i r,← Nat.add_mod_mod (i*(stride b*b)),
    eq,Nat.add_mod_mod,Nat.add_mod_mod,← Nat.add_assoc,Nat.add_mod_mod,Nat.add_assoc]

end Classification.General.PreFast.Sync
