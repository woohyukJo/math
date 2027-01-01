import Classification.General.PreZeroPhase

/-! Exact backwards deficit recurrence for a zero lead. Complementing
the h time digits and the h+1 spatial digits leaves one full digit
modulus in the reverse update. -/
namespace Classification.General.PreTail

def gap (b h : Nat) (x : Nat → Int) (j : Nat) :=
  (↑(b*b^h : Nat) - 1 - x (b^h-1-j)).toNat

namespace Zero

variable {r : Obstruction.Row} {a p h lo j L : Nat}
  {x : Nat → Int} (z : Zero r a p h lo x)
include z

theorem distance (room : lo+L+1 ≤ r.b^h) (lj : j ≤ L) :
    x (r.b^h-1-j) + ↑(gap r.b h x j) + 1 = ↑(r.b*r.b^h : Nat) := by
  have := (z.below (r.b^h-1-j) (by omega) (by omega)).2
  unfold gap
  omega

theorem reverse_step (hr : r ∈ Obstruction.rows)
    (room : lo+L+1 ≤ r.b^h) (lj : j ≤ L) :
    x (r.b^h-j) + ↑(gap r.b h x j + digits r.b (gap r.b h x j) + 1 : Nat) =
      ↑(r.b*r.b^h : Nat) + ↑(r.b-1+a+digits r.b j : Nat) := by
  have base := (Obstruction.row_radix hr).1
  have hb : 2 ≤ r.b := by omega
  have atClock := z.below (r.b^h-1-j) (by omega) (by omega)
  have dist := z.distance room lj
  have top : r.b^(h+1) = r.b*r.b^h := Nat.pow_succ'
  have low : gap r.b h x j < r.b^(h+1) := by omega
  have place := digits_complement hb (h+1) _ low
  have time := digits_complement hb h j (by omega)
  have eq : r.b^(h+1)-1-gap r.b h x j = (x (r.b^h-1-j)).toNat := by omega
  rw [eq,Nat.mul_succ] at place
  have step := z.step (r.b^h-1-j) (by omega) (by omega)
  rw [Chart.positive,show r.b^h-1-j+1=r.b^h-j by omega] at step
  omega

theorem congruence (hr : r ∈ Obstruction.rows) (pos : 1 ≤ a)
    (room : lo+L+1 ≤ r.b^h) (lj : j ≤ L) :
    (gap r.b h x j + phase r p j)%(r.b-1) = (a-1+j)%(r.b-1) := by
  have base := (Obstruction.row_radix hr).1
  have tag := z.phase_before hr room lj
  have dist := z.distance room lj
  have span := Nat.succ_mul (r.b-1) (r.b^h)
  rw [show (r.b-1).succ=r.b by omega] at span
  unfold residue Chart.phase at tag
  dsimp only at tag
  apply Int.ofNat_inj.mp
  rw [Int.ofNat_emod,Int.ofNat_emod,Int.ofNat_add,← tag,Int.add_emod_emod,
    Int.emod_eq_emod_iff_emod_sub_eq_zero]
  rw [show (↑(gap r.b h x j) : Int) +
      (x (r.b^h-1-j) - ↑(r.b^h-1-j : Nat) + ↑a - 1) - ↑(a-1+j : Nat) =
      ↑((r.b-1)*r.b^h : Nat) by omega,
    Int.ofNat_mul,Int.mul_emod_right]

theorem end_bound (hr : r ∈ Obstruction.rows) (room : lo+L+1 ≤ r.b^h) :
    gap r.b h x 0 + digits r.b (gap r.b h x 0) + 1 ≤ r.b-1+a := by
  have atEnd := z.reverse_step hr room (Nat.zero_le _)
  rw [Nat.sub_zero,digits_zero] at atEnd
  have := z.hit
  omega

theorem back (hr : r ∈ Obstruction.rows)
    (room : lo+L+1 ≤ r.b^h) (lt : j < L) :
    gap r.b h x (j+1) + digits r.b (gap r.b h x (j+1)) =
      gap r.b h x j + (r.b-1) + a + digits r.b (j+1) := by
  have step := z.reverse_step hr room (show j+1 ≤ L from lt)
  have next := z.distance room (Nat.le_of_lt lt)
  rw [show r.b^h-(j+1)=r.b^h-1-j by omega] at step
  omega

theorem inverse (hr : r ∈ Obstruction.rows) (pos : 1 ≤ a)
    (room : lo+L+1 ≤ r.b^h) : Inverse r a p L :=
  ⟨gap r.b h x,fun _ h => z.congruence hr pos room h,
    z.end_bound hr room,fun _ h => z.back hr room h⟩

end Zero
end Classification.General.PreTail
