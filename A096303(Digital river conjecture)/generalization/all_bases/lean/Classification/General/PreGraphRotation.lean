import Classification.General.PreGraphCost

/-! At one fixed terminal phase the possible remaining durations for a fixed mark differ by a multiple of the rotation period. -/
namespace Classification.General.PreFast.FastGraph
open Matched Chain
open PreTerminal (Mark Seen Event)
variable {b h g k F B J l i j q d n t K L U N W M lo hi u v s H T Y : Nat}
  {allow : Int → Prop} {p A π : Int} {x y : Nat → Nat} {c a e : Mark} {P : Mark → Prop}

open PreTag (roll)
variable {r : Obstruction.Row}

theorem divides (hr : r ∈ Obstruction.rows) (hl : 8≤h)
    (dv : r.ell ∣ t*r.b^h) : period r ∣ t := by
  obtain ⟨j,hit⟩ := PreTag.reach hr hl (by rw [Nat.zero_mod,Nat.mod_self] :
    0%r.groups=r.groups%r.groups)
  rw [Nat.add_zero] at hit
  have use : r.ell∣t*r.groups := by
    apply Nat.dvd_of_mod_eq_zero
    rw [← Nat.mul_mod_mod,← hit,Nat.mul_mod_mod,Nat.mul_left_comm]
    exact Nat.mod_eq_zero_of_dvd (Nat.dvd_mul_left_of_dvd dv j)
  obtain ⟨m,eq⟩ := use
  rw [← (periods hr).2,Nat.mul_right_comm] at eq
  exact ⟨m,Nat.eq_of_mul_eq_mul_right (Obstruction.row_groups hr).1 eq⟩

theorem period_return (hr : r ∈ Obstruction.rows) (hl : 8≤h)
    (ok : Group r i π)
    (hit : roll r.b (t*r.b^h) (π%↑(r.b-1))=π%↑(r.b-1)) : period r ∣ t := by
  obtain ⟨j,_,rfl⟩ := ok
  rw [← Int.ofNat_emod] at hit
  change roll r.b (t*r.b^h) (PreTag.label r j) = PreTag.label r j at hit
  rw [PreTag.roll_label,PreTag.label,PreTag.label,Nat.add_comm] at hit
  have eq := Obstruction.row_index_eq (t:=j) (i:=t*r.b^h) (j:=0) hr
    (by rw [Nat.add_zero];exact Int.ofNat_inj.mp hit)
  rw [Nat.zero_mod] at eq
  exact divides hr hl (Nat.dvd_of_mod_eq_zero eq)

theorem same_duration (hr : r ∈ Obstruction.rows) (hl : 8≤h)
    (ok : Group r i π) (left : 2≤t) (right : 2≤s)
    (first : roll r.b (3*r.b^(h+1)+t*r.b^h) p=π%↑(r.b-1))
    (second : roll r.b (3*r.b^(h+1)+s*r.b^h) p=π%↑(r.b-1))
    (same : (t-2)/period r=(s-2)/period r) : t=s := by
  have pos := (periods hr).1
  have a := Nat.div_add_mod (t-2) (period r)
  have b := Nat.div_add_mod (s-2) (period r)
  rw [same] at a
  have := Nat.mod_lt (t-2) pos
  have := Nat.mod_lt (s-2) pos
  have close (j k : Nat) (low : k≤j) (small : j<k+period r)
      (one : roll r.b (3*r.b^(h+1)+j*r.b^h) p=π%↑(r.b-1))
      (two : roll r.b (3*r.b^(h+1)+k*r.b^h) p=π%↑(r.b-1)) : j=k := by
    have dv : period r∣j-k := by
      apply period_return hr hl ok
      rw [← two,PreTag.roll_add,Nat.add_left_comm,← Nat.add_mul,Nat.sub_add_cancel low,one,two]
    by_cases lt : k<j
    · have := Nat.le_of_dvd (by omega : 0<j-k) dv;omega
    omega
  rcases Nat.le_total s t with le|le
  · exact close t s le (by omega) first second
  exact (close s t le (by omega) second first).symm

end Classification.General.PreFast.FastGraph
