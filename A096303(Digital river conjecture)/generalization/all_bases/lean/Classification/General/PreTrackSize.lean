import Classification.General.PreFourth
import Classification.General.PreMeshWord
import Classification.General.PreTrackRow

/-! Explicit radii for the short-word tracking argument. An excess
over a rounded pivot costs at least half a digit. Applying the
power-scale reverse bound at the lower power leaves an overall
factor of five, short enough for the initial attachment. -/
namespace Classification.General.PreTrack

def floor (b q : Nat) := max (b^2+b) ((b-1)*q)
def radius (b q : Nat) := 5*floor b q
def warm (b : Nat) := 3*b/10
def gap (b a g : Nat) := b^2+(a-g-1)

structure Price (b g a : Nat) : Prop where
  base : 128 ≤ b
  top : b ≤ 256
  low : 6 ≤ g
  high : 2*g ≤ b+3
  raise : g+1 ≤ a
  cap : a ≤ g+b

variable {b g a F p q k y : Nat}

theorem reverse (hb : 128 ≤ b) (fee : 7 ≤ a) (large : b^2 ≤ F) :
    Reverse.Bounded b (-↑(b-1:Nat)-↑a) F (5*F) := by
  have base : 2 ≤ b := by omega
  obtain ⟨p,hp,small,big⟩ := scaled_power_window base (by decide : 0 < 1)
    (by rwa [Nat.one_mul] : 1*b^2 ≤ F)
  rw [Nat.one_mul] at small big
  have pos : 0 < b^p := Nat.pow_pos (by omega)
  have digit : (b-1)*(p+1) ≤ b^p := by
    have := Reverse.room_double (by omega : 11 ≤ b) p hp
    have := Nat.mul_le_mul_left (b-1) (show p+1 ≤ p+p by omega)
    omega
  have rounded : ∃ Z, F ≤ Z+b^p ∧ Z ≤ 2*F ∧ Z ≤ b^(p+1) ∧ digits b Z ≤ b/2 := by
    let m := F/b^p
    have low : m*b^p ≤ F := Nat.div_mul_le_self _ _
    rw [Nat.pow_succ] at big
    have top : m < b := by
      unfold m
      rw [Nat.div_lt_iff_lt_mul pos,Nat.mul_comm]
      exact big
    by_cases short : m ≤ b/2
    · have rest := Nat.mod_lt F pos
      have eq := Nat.mod_add_div F (b^p)
      rw [Nat.mul_comm (b^p)] at eq
      change F%b^p + m*b^p = F at eq
      exact ⟨m*b^p,by omega,by omega,by rw [Nat.pow_succ]; omega,
        by rw [digits_shift base,digits_small base m top]; exact short⟩
    have enough := Nat.mul_le_mul_right (b^p) (by omega : b ≤ 2*m)
    rw [Nat.mul_assoc 2] at enough
    exact ⟨b^(p+1),by rw [Nat.pow_succ]; omega,by rw [Nat.pow_succ']; omega,
      Nat.le_refl _,by rw [WidePrice.digit_one base]; omega⟩
  obtain ⟨Z,fits,cap,order,mass⟩ := rounded
  intro lo hi f ord seg start
  have moved := seg.shift (F:=b^p) (P:=Z) (q:=digits b Z) fits
    (fun z hz => by have := digits_power_bound base (Nat.lt_of_lt_of_le hz order); omega)
    (digits_add_le b Z)
  have bound := Reverse.half_power (by omega : 11 ≤ b) p ord
    (moved.weaken (by unfold Reverse.ceilingCost; omega) (Nat.le_refl _)) (by change f hi-Z ≤ b^p; omega)
  change f lo-Z < 3*b^p at bound
  omega

theorem short_digits (hb : 128 ≤ b) (hq : 24 ≤ q) (small : y ≤ radius b q) :
    8*digits b y ≤ (b-1)*q := by
  let k := q/8
  have high : 3 ≤ k := by unfold k; omega
  have pos : 0 < b := by omega
  have base : 2 ≤ b := by omega
  have power := Reverse.power_affine base (a:=40) (c:=80) (k:=2) (by decide)
    (Nat.le_trans (by decide : 40*2+80 ≤ 128^2) (Nat.pow_le_pow_left hb _))
    (show 2 ≤ k-1 by omega)
  have mass : 5*q ≤ b^(k-1) := by unfold k at *; omega
  have left := Nat.mul_lt_mul_of_lt_of_le (by omega : b-1 < b) mass (by omega)
  rw [Nat.mul_left_comm,← Nat.pow_succ',show (k-1).succ=k by omega] at left
  have := Nat.mul_le_mul_right b hb
  rw [← Nat.pow_two] at this
  have square := Nat.pow_le_pow_left hb 2
  have width := Nat.mul_le_mul_right (b^2) hb
  have right := Nat.pow_le_pow_right pos high
  rw [Nat.pow_succ' (n:=2)] at right
  have digit := digits_power_bound base (by unfold radius floor at small; omega : y < b^k)
  have fit := Nat.mul_le_mul_left (b-1) (by unfold k; omega : 8*k ≤ q)
  rw [Nat.mul_left_comm] at fit
  omega

theorem safe_size (hb : 128 ≤ b) (hq : 24 ≤ q) : radius b q+2 < b^q := by
  have bp : 0 < b := by omega
  have base : 2 ≤ b := by omega
  have room := Reverse.power_affine base (a:=5) (c:=8) (k:=1) (by decide)
    (by rw [Nat.pow_one]; omega) (show 1 ≤ q-1 by omega)
  have scalar := Nat.mul_le_mul_left b room
  rw [← Nat.pow_succ',show (q-1).succ=q by omega] at scalar
  have := Nat.mul_le_mul_right b hb
  rw [← Nat.pow_two] at this
  have square := Nat.pow_le_pow_left hb 2
  have width := Nat.mul_le_mul_right (b^2) hb
  have grown := Nat.pow_le_pow_right bp (show 3 ≤ q by omega)
  rw [Nat.pow_succ' (n:=2)] at grown
  rw [show 5*(q-1)+8=5*q+3 by omega,Nat.mul_add,Nat.mul_left_comm b 5,
    Nat.mul_comm b 3] at scalar
  have := Nat.mul_le_mul_right q (Nat.sub_le b 1)
  unfold radius floor
  omega

end Classification.General.PreTrack
