import Classification.General.PreLongMass

/-! Height and reset bounds for the long words. -/
namespace Classification.General.PreLong

open Physical.Pre

variable {b H k K g L n i s t u v P : Nat} {c A p : Int} {allow : Int → Prop}
    {x : Nat → Nat} {X : Nat → Nat → Nat}

def loss (b H : Nat) := 2*((b-1)*H)
def constant (b K : Nat) := K*(2*(b-1)+1)

structure Room (b H K : Nat) : Prop where
  base : 128 ≤ b
  large : 10 ≤ H
  small : 1000*((K+1)*(loss b H+1)) ≤ b^(H-1)

theorem rooms (hb : 128 ≤ b) (K : Nat) :
    ∃ N, ∀ H ≥ N, Room b H K := by
  obtain ⟨M,big⟩ := affine_pow (by omega : 2 ≤ b) (1000*((K+1)*(2*(b-1))))
    (1000*((K+1)*(2*(b-1)+1)))
  refine ⟨M+10,?_⟩
  rintro (_|k) hk
  · omega
  refine ⟨hb,by omega,?_⟩
  rw [loss,Nat.add_sub_cancel,Nat.mul_succ (b-1),Nat.mul_add 2,
      Nat.add_assoc,Nat.mul_add (K+1),Nat.mul_add 1000,← Nat.mul_assoc 2 (b-1),
      ← Nat.mul_assoc (K+1),← Nat.mul_assoc]
  exact Nat.le_of_lt (big k (by omega))

namespace Room
variable (r : Room b H K)
include r

theorem units : b*b^(H-1) = b^H := by
  have := r.large
  rw [← Nat.pow_succ',show (H-1).succ=H by omega]

theorem fit : 1000*(loss b H+1) ≤ b^(H-1) ∧ K*(loss b H+1) ≤ constant b K*H ∧
    1000*(K*(loss b H+1)) ≤ b^H ∧ b^(H-1) ≤ b^H := by
  have hb := r.base
  have h := r.large
  have size := r.small
  rw [Nat.succ_mul (n := K)] at size
  have big := Nat.le_mul_of_pos_left (b^(H-1)) (by omega : 0 < b)
  rw [r.units] at big
  refine ⟨by omega,?_,by omega,big⟩
  rw [constant,Nat.mul_assoc,Nat.succ_mul,Nat.mul_assoc 2]
  exact Nat.mul_le_mul_left _ (by unfold loss; omega)

theorem tall : 2*b^H ≤ pivotHeight b H ∧ pivotHeight b H+loss b H < b^(H+1) := by
  have hb := r.base
  have cost := r.fit
  have big := Nat.mul_le_mul_right (b^H) hb
  rw [pivotHeight,Nat.sub_mul,Nat.pow_succ']
  omega

theorem increment (high : A ≤ ↑b) : (b-1)*(H+1)+A.toNat ≤ loss b H := by
  have hb := r.base
  have hh := Nat.mul_le_mul_left (b-1) r.large
  rw [loss,Nat.mul_succ]
  omega

theorem bound (word : Outer.Word b H L A allow x) (high : A ≤ ↑b)
    (cap : 10*L+3*b^(H-1) ≤ 10*b^H) (init : x 0 ≤ pivotHeight b H+loss b H)
    (ht : t ≤ b^H) : x t ≤ pivotHeight b H+loss b H := by
  have hb := r.base
  have fit := r.fit
  have tall := r.tall
  have bill := r.increment high
  induction t with
  | zero => exact init
  | succ t ih =>
    have prev := ih (by omega)
    have step := word.step t ht
    simp only [Outer.update,Chart.positive] at step
    split at step
    · have := digits_power_bound (by omega : 2 ≤ b) (by omega : x t < b^(H+1))
      omega
    have := digits_power_bound (by omega : 2 ≤ b)
      (by omega : x t-pivotHeight b H < b^(H+1))
    split at step <;> omega

theorem reset (word : Outer.Word b H L A allow x) (high : A ≤ ↑b)
    (cap : 10*L+3*b^(H-1) ≤ 10*b^H) (init : x 0 ≤ pivotHeight b H+loss b H)
    (ht : t < b^H) (hit : pivotHeight b H ≤ x t) : x (t+1) ≤ b^H := by
  have hb := r.base
  have fit := r.fit
  have tall := r.tall
  have bill := r.increment high
  have prev := r.bound word high cap init (Nat.le_of_lt ht)
  have step := word.step t ht
  simp only [Outer.update,if_neg (Nat.not_lt.mpr hit),Chart.positive] at step
  have := digits_power_bound (by omega : 2 ≤ b)
    (by omega : x t-pivotHeight b H < b^(H+1))
  split at step <;> omega

end Room

theorem ordinary (word : Outer.Word b H L A allow x)
    (stop : t ≤ b^H) (low : ∀ j, s ≤ j → j < t → x j < pivotHeight b H) :
    ExactPortion b A s t x := by
  intro j hj h
  rw [word.step j (by omega),Outer.update]
  exact if_pos (low j hj h)

end Classification.General.PreLong
