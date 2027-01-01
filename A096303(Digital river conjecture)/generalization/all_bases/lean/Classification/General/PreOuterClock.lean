import Classification.General.PreImage

/-!
Clock coordinates for the long reset words in VariableHeights §5.
The signed negative input uses the next digit sum. The last input of
the last word is therefore one step before the last negative input.
-/
namespace Classification.General.Physical.Pre.Outer

variable {b H h q v i t : Nat}

def origin (b H h q v : Nat) := cut b h q-(v+1)*b^H-1

structure Grid (b H h q v : Nat) : Prop where
  base : 128 ≤ b
  height : H+3 ≤ h
  cell : q+1 < b
  last : v+1 < b

namespace Grid
variable (G : Grid b H h q v)
include G

theorem fit : (v+1)*b^H < b^(h-2) := by
  have := G.base
  have := G.height
  have part := Nat.mul_lt_mul_of_pos_right G.last (Nat.pow_pos (n:=H) (by omega : 0 < b))
  rw [← Nat.pow_succ'] at part
  exact Nat.lt_of_lt_of_le part (Nat.pow_le_pow_right (by omega) (by omega))

theorem close : origin b H h q v + (v+1)*b^H + 1 = cut b h q := by
  have := G.base
  have narrow := Nat.pow_le_pow_right (by omega : 0 < b) (show h-2 ≤ h-1 by omega)
  have scale := Nat.le_mul_of_pos_left (b^(h-1)) (show 0 < q+1 by omega)
  have := G.fit
  unfold origin cut
  omega

theorem short : (v+1)*b^H < b^(h-1) :=
  Nat.lt_of_lt_of_le G.fit (Nat.pow_le_pow_right (by have := G.base;omega) (by omega))

theorem room : cut b h q ≤ b^h := by
  have := G.height
  have step := Nat.mul_le_mul_right (b^(h-1)) (Nat.le_of_lt G.cell)
  rwa [← Nat.pow_succ',show (h-1).succ=h by omega] at step

theorem next (hi : i < b^H) :
    digits b (origin b H h q v+i+1)+v+(b-1)*H = q+(b-1)*(h-1)+digits b i := by
  have base : 2 ≤ b := by have := G.base; omega
  have order := G.height
  have prev := G.short
  rw [Nat.succ_mul] at prev
  let y := v*b^H+(b^H-1-i)
  have small : y < b^(h-1) := by unfold y; omega
  have lower := digits_complement base H i hi
  have sub := digits_prefix base v H (b^H-1-i) (by omega)
  rw [digits_small base v (by have := G.last;omega)] at sub
  have full := digits_complement base (h-1) y small
  have digit := digits_prefix base q (h-1) (b^(h-1)-1-y) (by omega)
  rw [digits_small base q (by have := G.cell;omega)] at digit
  have offset := G.close
  rw [cut,Nat.succ_mul q,Nat.succ_mul v] at offset
  have eq : origin b H h q v+i+1=q*b^(h-1)+(b^(h-1)-1-y) := by unfold y; omega
  change digits b y = _ at sub
  rw [eq,digit]
  omega

theorem zero :
    digits b (origin b H h q v)+(v+1) = q+(b-1)*(h-1) := by
  have base : 2 ≤ b := by have := G.base;omega
  have term := digits_complement base (h-1) _ G.short
  rw [digits_shift base, digits_small base _ G.last] at term
  have shift := G.close
  rw [cut,Nat.succ_mul q] at shift
  have eq : origin b H h q v=q*b^(h-1)+(b^(h-1)-1-(v+1)*b^H) := by
    have := G.short
    omega
  have := G.short
  rw [eq,digits_prefix base _ _ _ (by omega),digits_small base q (by have := G.cell;omega)]
  omega

theorem follows (positive : 1 ≤ v) :
    origin b H h q v+b^H = origin b H h q (v-1) := by
  have here := G.close
  have next : Grid b H h q (v-1) :=
    ⟨G.base,G.height,G.cell,by have := G.last;omega⟩
  have thenAt := next.close
  rw [Nat.sub_add_cancel positive] at thenAt
  rw [Nat.succ_mul] at here
  omega

end Grid
end Classification.General.Physical.Pre.Outer
