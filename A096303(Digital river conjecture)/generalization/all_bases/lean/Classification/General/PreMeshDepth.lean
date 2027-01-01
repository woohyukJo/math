import Classification.General.Digits

/-! A variable short order. The extra digits ensure that a jump by
one mesh clock preserves every stable rotation group. -/
namespace Classification.General

def meshExtra (b : Nat) := (b-1).log2-22

variable {b : Nat}

theorem mesh_big (b : Nat) : b≤2^(meshExtra b+23) := by
  have := Nat.lt_log2_self (n:=b-1)
  have := Nat.pow_le_pow_right (by decide : 0<2)
    (by unfold meshExtra;omega : (b-1).log2+1≤meshExtra b+23)
  omega

theorem mesh_long (pos : 0<meshExtra b) :
    16*2^(meshExtra b+18)≤b ∧ 8*(meshExtra b+24)≤b := by
  have nonzero : b-1≠0 := by
    intro bad
    rw [meshExtra,bad,Nat.log2_zero] at pos;omega
  have eq : 2^(meshExtra b+22)≤b-1 :=
    (Nat.le_log2 nonzero).mp (by unfold meshExtra at *;omega)
  have short : 16*2^(meshExtra b+18)≤b-1 := by
    rw [show (16:Nat)=2^4 by decide,← Nat.pow_add,show 4+(meshExtra b+18)=meshExtra b+22 by omega]
    exact eq
  rw [Nat.pow_add] at eq
  have := pow_grows (Nat.le_refl 2) (meshExtra b)
  omega

theorem mesh_small (hb : 128≤b) : 16*(meshExtra b+24)≤3*b := by
  by_cases pos : 0<meshExtra b
  · have := mesh_long pos;omega
  omega

theorem mesh_fixed (small : b≤256) : meshExtra b=0 := by
  by_cases pos : 0<meshExtra b
  · have := (mesh_long pos).1
    have := Nat.pow_le_pow_right (by decide : 0<2) (by omega : 18≤meshExtra b+18)
    omega
  omega

end Classification.General
