import Classification.General.PreMeshNumeric
import Classification.General.PreMeshWord
import Classification.General.PreTagPhase

/-!
Choose a suffix of the 24th-order parent by its starting parameter.
The step b^23 generates the whole rotation group. Keeping a positive
number of terminal cells restricts the choice to the last full lap.
-/
namespace Classification.General.PreMesh
open Matched

variable {r : Obstruction.Row} {D : Requests.Data} {p y a : Int}
  {i b n u v m j lo hi : Nat} {x : Nat → Nat}

theorem lap (pos : 0 < u) (short : 2*u+2 ≤ b) (n : Nat) :
    ∃ t, 1 ≤ t ∧ t < b ∧ 2*(b-t)+2 ≤ b ∧ t%u = n%u := by
  let a := n%u
  let m := (b-1-a)/u
  let t := a+u*m
  have small : a < u := Nat.mod_lt _ pos
  have full : t+(b-1-a)%u=b-1 := by
    have split := Nat.div_add_mod (b-1-a) u
    unfold t m
    omega
  have gap := Nat.mod_lt (b-1-a) pos
  refine ⟨t,by omega,by omega,by omega,?_⟩
  rw [show t = a+u*m by rfl,Nat.add_mul_mod_self_left]
  exact Nat.mod_mod _ _

theorem cycle_budget (hr : r ∈ Obstruction.rows) :
    0 < r.ell/r.groups ∧ r.ell ∣ (r.ell/r.groups)*r.b^23 := by
  have pos := (Obstruction.row_period hr).pos
  have div := (Obstruction.row_groups hr).2.1
  have eq := Nat.div_mul_cancel div
  constructor
  · apply Nat.pos_of_ne_zero
    intro bad
    rw [bad,Nat.zero_mul] at eq
    omega
  have sub := Nat.mul_dvd_mul_left (r.ell/r.groups)
    (Obstruction.groups_dvd_width hr (by decide : 8 ≤ 23))
  rwa [eq] at sub

theorem Ready.rotate (row : Ready r D) (hr : r ∈ Obstruction.rows)
    (source : Group r i y) (target : Group r i p) :
    ∃ l, 1 ≤ l ∧ 2*l+2 ≤ r.b ∧
      ((2:Int)^((r.b-l)*r.b^23)*y)%↑(r.b-1) = p%↑(r.b-1) := by
  obtain ⟨w,start,rfl⟩ := source
  obtain ⟨z,stop,rfl⟩ := target
  obtain ⟨_,_,_,_,width,_⟩ := row
  obtain ⟨pos,dvd⟩ := cycle_budget hr
  obtain ⟨n,found⟩ := PreTag.reach hr (by decide : 8 ≤ 23) (start.trans stop.symm)
  let u := r.ell/r.groups
  have reduce (j : Nat) :
      (j*r.b^23+w)%r.ell = (j%u*r.b^23+w)%r.ell := by
    have split := congrArg (fun t => t*r.b^23) (Nat.mod_add_div j u).symm
    dsimp only at split
    rw [Nat.add_mul,Nat.mul_right_comm u] at split
    rw [split,Nat.add_right_comm]
    rw [← Nat.add_mod_mod, Nat.mod_eq_zero_of_dvd (Nat.dvd_mul_right_of_dvd dvd _),
      Nat.add_zero]
  obtain ⟨t,low,high,small,same⟩ := lap pos width n
  have index : (t*r.b^23+w)%r.ell = z%r.ell := by
    rw [reduce,← found,reduce n]
    unfold u
    rw [same]
  refine ⟨r.b-t,by omega,small,?_⟩
  rw [Nat.sub_sub_self (Nat.le_of_lt high)]
  change PreTag.roll r.b (t*r.b^23) ↑(2^w*r.x:Nat) = _
  rw [PreTag.roll_value,PreTag.label_eq hr index,PreTag.label,Int.ofNat_emod]

theorem retag (phase : PortionPhase b a lo hi x y) (same : y%↑(b-1)=p%↑(b-1)) :
    PortionPhase b a lo hi x p := by
  intro t l u
  have atT := phase t l u
  unfold Chart.Normal at *
  rw [atT]
  exact PreTag.roll_congr same _

end Classification.General.PreMesh
