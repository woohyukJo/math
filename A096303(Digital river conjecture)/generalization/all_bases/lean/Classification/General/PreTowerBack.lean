import Classification.General.PreTower

/-! The group count divides the period. A rotation by a multiple
of this count therefore has a predecessor in the same group. -/
namespace Classification.General.PreTag.Tower
open Matched
variable {row : Obstruction.Row} {R₀ g : Nat}

theorem group_period (hr : Tower row R₀) : row.groups∣row.ell := by
  rw [← hr.gcd R₀ (Nat.le_refl _)]
  exact Nat.gcd_dvd_left _ _

theorem retreat (hr : Tower row R₀) {p : Int} (ok : Group row g p)
    {T : Nat} (hd : row.groups ∣ T) :
    ∃ q : Int, Group row g q ∧ ((2 : Int)^T*q) % ↑(row.b-1) = p % ↑(row.b-1) := by
  obtain ⟨k, hk, rfl⟩ := ok
  have period := hr.period
  have le := Nat.le_mul_of_pos_left T period.pos
  let j := k+(row.ell*T-T)
  have div : row.groups ∣ row.ell*T-T :=
    Nat.dvd_sub (Nat.dvd_mul_right_of_dvd hr.group_period T) hd
  refine ⟨↑(2^j*row.x : Nat), ⟨j, ?_, rfl⟩, ?_⟩
  · unfold j
    rwa [← Nat.add_mod_mod, Nat.mod_eq_zero_of_dvd div, Nat.add_zero]
  have he : 2^(T+j)*row.x % (row.b-1) = 2^k*row.x % (row.b-1) := by
    rw [show T+j = k+row.ell*T by unfold j; omega, return_add period.hit]
  have cast := congrArg (fun z : Nat => (z : Int)) he
  dsimp only at cast
  rwa [Int.ofNat_emod, Int.ofNat_emod, Nat.pow_add, Nat.mul_assoc, Int.ofNat_mul (2^T),
      Int.natCast_pow, Int.ofNat_two] at cast

end Classification.General.PreTag.Tower
