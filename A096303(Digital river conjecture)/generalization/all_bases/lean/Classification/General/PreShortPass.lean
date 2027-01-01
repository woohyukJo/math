import Classification.General.PreShortTerminal

/-! At time eight short cells, a large excess over one spatial cell
would force another full hit. The passage law is used on signed
differences, so the argument makes no assumption about later retention
of this particular spatial level. -/
namespace Classification.General.PreShort

open Matched

variable {b k g K j s L T : Nat} {d p : Int} {allow : Int → Prop} {x : Nat → Nat}

def Pass (b k g : Nat) (allow : Int → Prop) : Prop :=
  ∀ (p : Int) (y : Nat → Int), allow p → Chart.Normal b g ⟨0,y 0⟩ p →
    ↑(b^(k+1) : Nat) ≤ 20*y 0 →
    (∀ t, t < (b-10+1)*b^k → 0 ≤ y t → y (t+1) = Chart.positive b g t (y t).toNat) →
    ∃ t ≤ (b-10+1)*b^k, (↑((b-10)*b^(k+1)) : Int) ≤ y t

theorem Input.pass_high (src : Input b g K d allow) : ∃ N, ∀ k ≥ N, Pass b k g allow := by
  have hb := src.base
  obtain ⟨H,M,all⟩ := src.pass
  refine ⟨H+20*M,?_⟩
  intro k hk p y ok norm amount step
  have big := pow_grows (by omega : 2 ≤ b) (k+1)
  exact all k (by omega) (b-10) (by omega) (by omega) p y ok norm (by omega) step

theorem time8 (hb : 128 ≤ b) (clock : T = 8*b^k) : T+(b-8)*b^k = b^(k+1) := by
  rw [clock,← Nat.add_mul,Nat.add_sub_of_le (by omega),Nat.pow_succ']

theorem room8 (hb : 128 ≤ b) (k : Nat) : b^(k+1)+(b-10)*b^(k+1) = pivot b (k+1) := by
  rw [pivot,Nat.add_comm,← Nat.succ_mul,show (b-10).succ=b-9 by omega]

theorem price8 (hb : 128 ≤ b) (clock : T = 8*b^k) (g : Nat) :
    coefficient b (↑g+7) T (b^(k+1)) = g := by
  have hb' : 2 ≤ b := by omega
  rw [coefficient,clock,WidePrice.digit_one hb',digits_shift hb',digits_small hb' _ (by omega)]
  omega

theorem state8 (hb : 128 ≤ b) (above : b^(k+1) ≤ j) (last : j < pivot b (k+1)) :
    digits b j = digits b (b^(k+1)) + digits b (j-b^(k+1)) := by
  have high : pivot b (k+1) ≤ b^(k+1+1) := by
    rw [pivot,Nat.pow_succ' (n := k+1)]
    exact Nat.mul_le_mul_right _ (Nat.sub_le _ _)
  have e := top_digit (by omega : 2 ≤ b) (by omega : 1 ≤ k+1+1)
    (by omega : 1 < b) (t := j) (by rw [Nat.add_sub_cancel,Nat.one_mul]; exact above)
    (by omega)
  rwa [Nat.add_sub_cancel,Nat.one_mul] at e

theorem Input.small8 (src : Input b g K d allow) (room : Room b (k+1) K)
    (pass : Pass b k g allow) (clock : T = 8*b^k)
    (run : ExactPortion b (↑g+7) s (b^(k+1)) x)
    (ok : allow p) (phase : PortionPhase b (↑g+7) s (b^(k+1)) x p)
    (miss : ∀ j, s ≤ j → j ≤ b^(k+1) → x j < pivot b (k+1))
    (start : s ≤ T) : x T ≤ b^(k+1)+b^(k+1)/20 := by
  have hb := src.base
  have hb' : 2 ≤ b := by omega
  have depth := room.long
  have wide := time8 hb clock
  have left := room8 hb k
  apply Nat.le_of_not_gt
  intro high
  let y := fun t => (x (T+t) : Int)-↑(b^(k+1) : Nat)
  have at0 : y 0 = (x T : Int)-↑(b^(k+1) : Nat) := rfl
  have norm : Chart.Normal b g ⟨0,y 0⟩ ((2 : Int)^T*p) := by
    have e := normal_drop (x := x) (T := T) (Y := b^(k+1)) hb' (Nat.le_refl T)
      (by omega) (phase T start (by omega))
    rw [price8 hb clock g, Nat.sub_self, drop, Nat.add_zero,
      show (↑(x T-b^(k+1) : Nat) : Int) = y 0 by omega] at e
    exact e
  have allow' := src.rot k (by omega) T (by rw [clock]; exact Nat.dvd_mul_left _ _) p ok
  have short := Nat.mul_le_mul_right (b^k) (by omega : b-10+1 ≤ b-8)
  have step (t : Nat) (ht : t < (b-10+1)*b^k) (positive : 0 ≤ y t) :
      y (t+1) = Chart.positive b g t (y t).toNat := by
    have low : b^(k+1) ≤ x (T+t) := by unfold y at positive; omega
    have under := miss (T+t) (by omega) (by omega)
    have state := state8 hb low under
    have clockCost := top_digit hb' (by omega : 1 ≤ k+1) (by omega : 8 < b)
      (t := T+t) (by rw [Nat.add_sub_cancel,← clock]; omega) (by omega)
    rw [Nat.add_sub_cancel,← clock,Nat.add_sub_cancel_left] at clockCost
    have e := run (T+t) (by omega) (by omega)
    have price := price8 hb clock g
    unfold coefficient at price
    rw [Chart.positive,state,clockCost] at e
    unfold y
    rw [Chart.positive,← Nat.add_assoc,
      show ((x (T+t) : Int)-↑(b^(k+1) : Nat)).toNat = x (T+t)-b^(k+1) by omega]
    omega
  obtain ⟨t,ht,hit⟩ := pass _ y allow' norm (by omega) step
  have := miss (T+t) (by omega) (by omega)
  unfold y at hit
  omega

end Classification.General.PreShort
