import Classification.General.RadixCrossHarmonic

/-! Monotonicity of the weighted tail in every threshold. A lower profile only needs to be verified at the finitely many thresholds that contribute to the sum. -/
namespace Classification.General.Radix
namespace Crossing
open Matched

variable {b k h j i m n t r u z w y F K H E L M R Q U W V N d s p q l lo hi : Nat}
  {D A π : Int} {allow : Int → Prop} {x : Nat → Nat}

variable {τ : Nat → Nat}

variable {σ : Nat → Nat}

theorem weight_le (R i : Nat) : weight R (i+1)≤weight R i :=
  Nat.div_le_div_left (by omega : max i 1≤max (i+1) 1) (by omega)

theorem empty_area (incr : ∀ i, σ i≤σ (i+1)) (fit : σ q≤t) : area σ R q t=0 := by
  induction q with
  | zero => rfl
  | succ q ih =>
    rw [area,ih (Nat.le_trans (incr q) fit),
      Nat.sub_eq_zero_of_le (by omega : σ (q+1)≤max (σ q) t),Nat.zero_mul]

theorem add_value (incr : σ i≤σ q) :
    value σ R (q+1) i=value σ R q i+(σ (q+1)-σ q)*weight R q := by
  rw [value,value,area,Nat.max_eq_left incr]

theorem value_order (a : ∀ i, σ i≤σ (i+1)) (b' : ∀ i, τ i≤τ (i+1))
    (le : ∀ n, n≤q → σ n≤τ n) (fit : i≤q) (R : Nat) :
    value σ R q i+(τ q-σ q)*weight R q ≤ value τ R q i+(τ i-σ i)*weight R i := by
  induction q with
  | zero =>
    rw [show i=0 by omega,value,value,area,area];omega
  | succ q ih =>
    by_cases final : i=q+1
    · subst i
      rw [value,value,empty_area a (Nat.le_refl _),empty_area b' (Nat.le_refl _)];exact Nat.le_refl _
    have room : i≤q := by omega
    have prior := ih (fun n hn => le n (by omega)) room
    have inc (f : Nat → Nat) (good : ∀ j, f j≤f (j+1)) : f i≤f q := by
      obtain ⟨k,eq⟩ := Nat.exists_eq_add_of_le room
      rw [eq]
      clear eq
      induction k with
      | zero => exact Nat.le_refl _
      | succ k hk => exact Nat.le_trans hk (good _)
    rw [add_value (inc σ a),add_value (inc τ b')]
    have jump := Nat.mul_le_mul_left (τ (q+1)-σ (q+1)) (weight_le R q)
    have identity : (σ (q+1)-σ q)+(τ (q+1)-σ (q+1))=(τ (q+1)-τ q)+(τ q-σ q) := by
      have := a q
      have := b' q
      have := le q (by omega)
      have := le (q+1) (by omega);omega
    have total := congrArg (fun t => t*weight R q) identity
    dsimp only at total
    rw [Nat.add_mul,Nat.add_mul] at total
    omega

theorem total_order (scale : Scale q R) (a : ∀ i, σ i≤σ (i+1)) (b' : ∀ i, τ i≤τ (i+1))
    (le : ∀ n, n≤q → σ n≤τ n) (pos : 1≤i) (fit : i≤q) :
    total σ R q i≤total τ R q i := by
  have step := value_order a b' le fit R
  have add := Nat.le_trans (Nat.le_add_right _ _) step
  have adj := Nat.mul_le_mul_left i add
  rw [Nat.mul_add,Nat.mul_left_comm i (τ i-σ i),weight,Nat.max_eq_left pos,
    Nat.mul_div_cancel' (scale.exactDiv i pos fit),Nat.sub_mul] at adj
  have := Nat.mul_le_mul_right R (le i fit)
  unfold total;omega
end Crossing

end Classification.General.Radix
