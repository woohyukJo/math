import Classification.General.PreLawBias

/-! Adding (b-1)b^j changes the two-digit blocks 01 to 10 and 00 to 0(b-1). Only the latter changes the digit sum. -/
namespace Classification.General.PreNearby

variable {b m n e B k s U H i j N M : Nat} {A : Int} {f g h : Nat → Int}

def bump (b j : Nat) := (b-1)*b^j

variable {v a : Nat}

theorem tile_div (b : Nat) (v j : Nat) : tile b j v = v/b^j%(b*b) := by
  unfold tile
  rw [Nat.pow_add,Nat.pow_two,Nat.mod_mul_right_div_self]

theorem tile_add (hb : 2 ≤ b) (ha : a ≤ 1) (v j : Nat) :
    tile b j (v+bump b j) = a+(b-1) ↔ tile b j v=a := by
  have sq := Nat.mul_le_mul_right b hb
  have pb : 0 < b^j := Nat.pow_pos (by omega)
  rw [tile_div b,tile_div b,bump,Nat.add_mul_div_right _ _ pb]
  have h : a+(b-1)<b*b := by omega
  rw [← Nat.mod_eq_of_lt h,← Int.ofNat_inj,Int.ofNat_emod,Int.ofNat_emod,
    Int.ofNat_add,Int.ofNat_add,Int.emod_eq_emod_iff_emod_sub_eq_zero,
    show (↑(v/b^j):Int)+↑(b-1:Nat)-(↑a+↑(b-1:Nat))=↑(v/b^j)-a by omega,
    ← Int.emod_eq_emod_iff_emod_sub_eq_zero,← Int.ofNat_emod,← Int.ofNat_emod,
    Nat.mod_eq_of_lt (show a<b*b by omega)]
  exact Int.ofNat_inj

theorem shifted_digits (hb : 2 ≤ b) (ha : a ≤ 1) (hit : tile b j v=a) :
    digits b (v+bump b j)+digits b a = digits b v+digits b (a+(b-1)) := by
  let P := b^j
  have sq := Nat.mul_le_mul_right b hb
  have width : 0 < b*b := by omega
  have pos : 0 < P := Nat.pow_pos (by omega)
  have dm : v/P%(b*b)=a := by rwa [tile_div b] at hit
  have top : v/P=v/P/(b*b)*(b*b)+a := by
    rw [Nat.mul_comm,← dm,Nat.div_add_mod]
  have one := digits_prefix hb (v/P/(b*b)) 2 a (by rw [Nat.pow_two];omega)
  have two := digits_prefix hb (v/P/(b*b)) 2 (a+(b-1)) (by rw [Nat.pow_two];omega)
  rw [Nat.pow_two,← top] at one
  rw [Nat.pow_two,← Nat.add_assoc,← top] at two
  have eq : v/P*P+v%P=v := by rw [Nat.mul_comm,Nat.div_add_mod]
  have extra : (v/P+(b-1))*P+v%P=v+bump b j := by
    rw [Nat.add_mul,Nat.add_right_comm,eq];rfl
  have first := digits_prefix hb (v/P) j _ (Nat.mod_lt v pos)
  have second := digits_prefix hb (v/P+(b-1)) j _ (Nat.mod_lt v pos)
  unfold P at *
  rw [eq] at first
  rw [extra] at second
  omega

def pick (n : Nat) := if n=0 then 0 else 1
def other (b n : Nat) := pick n+(b-1)

theorem masked (hb : 2 ≤ b) (j n v : Nat) :
    selectDigit b j (other b n) (v+bump b j)=selectDigit b j (pick n) v := by
  simp only [selectDigit, other,tile_add hb (by unfold pick;split <;> omega : pick n ≤ 1)]

theorem carry (hb : 2 ≤ b) (pos : 0 ≤ Chart.positive b A s v)
    (hit : tile b j v=pick n) :
    (Chart.positive b A s (v+bump b j)).toNat =
      (Chart.positive b A s v).toNat+bump b j+(if n=0 then b-1 else 0) := by
  have eq := shifted_digits hb (by unfold pick;split <;> omega : pick n ≤ 1) hit
  have single : digits b b=1 := by
    simpa only [Nat.pow_one,Nat.one_mul] using (digits_shift hb 1 1).trans (digits_small hb 1 hb)
  unfold Chart.positive at *
  unfold pick at eq
  split
  · rename_i h
    rw [if_pos h,Nat.zero_add,digits_zero,digits_small hb (b-1) (by omega)] at eq
    omega
  rename_i h
  rw [if_neg h,show 1+(b-1)=b by omega,digits_small hb 1 hb,single] at eq
  omega

end Classification.General.PreNearby
