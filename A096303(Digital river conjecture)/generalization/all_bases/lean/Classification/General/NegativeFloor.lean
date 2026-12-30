import Classification.General.LinearComparison
import Classification.General.ReversePivot

/-!
The negative cutoff of CriticalSpeed §1 at unit stride. Beyond a fixed
negative coefficient the comparison has a bound proportional to the
initial height, independent of the starting clock and the duration.
-/

namespace Classification.General

open Mass

namespace NegativeFloor

/-- Every finite segment allows fresh entries and a smaller comparison
input on each step. The bound applies at every intermediate clock. -/
def Bound (b : Nat) (a : Int) (C H : Nat) : Prop :=
  ∀ (n lo : Nat) (x : Nat → Nat), x 0 ≤ H →
    (∀ i, i < n → ComparisonStep b H a (lo+i) (x i) (x (i+1))) →
    ∀ t, t ≤ n → x t ≤ C*H

variable {b H C B r k p j i x y : Nat} {a : Int}

/- Pad the clocks before the segment with fresh entries at x 0. After the
segment use zero. Thus it suffices to prove a bound on a full path from zero. -/
private theorem of_whole
    (whole : ∀ x : Nat → Nat, x 0 ≤ H →
      (∀ t, ComparisonStep b H a t (x t) (x (t+1))) → ∀ t, x t ≤ C*H) :
    Bound b a C H := by
  intro n lo x start steps t ht
  let y := fun i => if i ≤ lo+n then x (i-lo) else 0
  have hy (i : Nat) (hi : i ≤ lo+n) : y i = x (i-lo) := if_pos hi
  have hz : y 0 ≤ H := by rw [hy 0 (Nat.zero_le _), Nat.zero_sub]; exact start
  have all (i : Nat) : ComparisonStep b H a i (y i) (y (i+1)) := by
    by_cases high : lo+n ≤ i
    · left
      rw [show y (i+1) = 0 from if_neg (by omega)]
      exact Nat.zero_le _
    rw [hy i (by omega), hy (i+1) (by omega)]
    by_cases low : i < lo
    · left
      rw [show i+1-lo = 0 by omega]
      exact start
    have h := steps (i-lo) (by omega)
    rw [Nat.add_sub_of_le (by omega : lo ≤ i)] at h
    rw [show i+1-lo = i-lo+1 by omega]
    exact h
  have bound := whole y hz all (lo+t)
  rwa [hy _ (by omega), Nat.add_sub_cancel_left] at bound

private theorem digit_positive (hb : 2 ≤ b) (hj : 0 < j) : 0 < digits b j := by
  induction j using Nat.strongRecOn with
  | ind j ih =>
    rw [digits_eq hb]
    by_cases h : 0 < j/b
    · have := ih _ (Nat.div_lt_self hj hb) h
      omega
    have heq := Nat.div_add_mod j b
    rw [Nat.eq_zero_of_not_pos h, Nat.mul_zero] at heq
    omega

/-- In any positive clock block the extra digit of the pivot is paid for
by the leading clock digits. A crossing from below the pivot costs at
most (b-1)*p in the new coordinates. -/
theorem excess_step (hb : 2 ≤ b) (ha : a ≤ 0) (hj : 0 < j) (hi : i < b^r)
    (hH : H ≤ b^p) (hB : (b-1)*p ≤ B)
    (step : ComparisonStep b H a (j*b^r+i) x y) :
    ComparisonStep b B a i (x - b^p) (y - b^p) := by
  by_cases low : y - b^p ≤ B
  · exact .inl low
  rcases step with fresh | ⟨u, hu, hs⟩
  · omega
  by_cases small : u < b^p
  · have := digits_power_bound hb small
    omega
  have extra := Reverse.digits_add_power hb p (u - b^p)
  rw [Nat.add_sub_of_le (by omega : b^p ≤ u)] at extra
  have pay := digit_positive hb hj
  rw [digits_prefix hb j r i hi] at hs
  exact .inr ⟨u - b^p, by omega, by omega⟩

/-- During the last C*B steps every continuation above B loses at least
one. If the endpoint exceeded B, tracing backwards would exceed the peak. -/
theorem return_to_floor (hb : 2 ≤ b) (ha : a ≤ 0)
    (small : C*B < b^k) (fit : k ≤ r) (cost : (b-1)*k + (b-1)*k < (b-1)*r)
    (u : Nat → Nat)
    (steps : ∀ i, i < b^r → ComparisonStep b B a i (u i) (u (i+1)))
    (peak : ∀ i, i ≤ b^r → u i ≤ C*B) : u (b^r) ≤ B := by
  by_cases done : u (b^r) ≤ B
  · exact done
  have cap := Nat.lt_of_lt_of_le small (Nat.pow_le_pow_right (by omega : 0 < b) fit)
  have back (s : Nat) (hs : s ≤ C*B) : u (b^r) + s ≤ u (b^r - s) := by
    induction s with
    | zero => simp
    | succ s ih =>
      have prev := ih (by omega)
      have eq : b^r - 1 - s + 1 = b^r - s := by omega
      have eq' : b^r - (s+1) = b^r - 1 - s := by omega
      have st := steps (b^r - 1 - s) (by omega)
      rw [eq] at st
      rw [eq']
      rcases st with fresh | ⟨v, hv, hstep⟩
      · omega
      have hbound := peak (b^r - 1 - s) (by omega)
      have hval := digits_power_bound hb (by omega : v < b^k)
      have hrem := digits_power_bound hb (by omega : s < b^k)
      have hclock := digits_complement hb r s (by omega)
      omega
  have lower := back (C*B) (Nat.le_refl _)
  have upper := peak (b^r - C*B) (by omega)
  omega

/- Take r one more than the leading digit position of H, and k = r / 3.
The affine bound on C*B is then eventually smaller than b^k. -/
private theorem scale (hb : 2 ≤ b) (c C : Nat) :
    ∃ e0 : Nat, ∀ H : Nat, b^e0 ≤ H → ∃ r k : Nat,
      H ≤ b^r ∧ b^(r+c) ≤ b^(c+1)*H ∧ k ≤ r ∧ b^k ≤ H ∧
      (b-1)*k + (b-1)*k < (b-1)*r ∧ C*((b-1)*(r+c)+1) < b^k := by
  let D := b-1
  obtain ⟨k0, grow⟩ := affine_pow hb (C*D*3) (C*(D*(c+2)+1))
  refine ⟨3*k0, ?_⟩
  intro H hH
  obtain ⟨p, hp, hlo, hhi⟩ := scaled_power_window hb Nat.zero_lt_one
    (by rw [Nat.one_mul]; exact hH : 1 * b^(3*k0) ≤ H)
  rw [Nat.one_mul] at hlo hhi
  let r := p+1
  let k := r/3
  have hk : k0 ≤ k := by unfold k r; omega
  have hkp : k ≤ p := by unfold k r; omega
  have hk2 : k+k < r := by unfold k r; omega
  have hkr : r+c ≤ 3*k+(c+2) := by unfold k; omega
  refine ⟨r, k, Nat.le_of_lt hhi, ?_, by omega,
    Nat.le_trans (Nat.pow_le_pow_right (by omega) hkp) hlo, ?_, ?_⟩
  · rw [show r+c = c+1+p by unfold r; omega, Nat.pow_add]
    exact Nat.mul_le_mul_left _ hlo
  · rw [← Nat.mul_add]
    exact Nat.mul_lt_mul_of_pos_left hk2 (by omega)
  · apply Nat.lt_of_le_of_lt _ (grow k hk)
    calc
      _ ≤ C*(D*(3*k+(c+2))+1) :=
        Nat.mul_le_mul_left _ (Nat.succ_le_succ (Nat.mul_le_mul_left _ hkr))
      _ = _ := by
        rw [Nat.mul_add D, Nat.add_assoc, Nat.mul_add C,
            ← Nat.mul_assoc C D, ← Nat.mul_assoc (C*D)]

/- The only use of linear growth occurs in the first clock block. -/
private def Initial (b L : Nat) : Prop :=
  ∀ (H n : Nat) (x : Nat → Nat), x 0 ≤ H →
    (∀ i, i < n → ComparisonStep b H 0 i (x i) (x (i+1))) →
    ∀ t, t ≤ n → x t ≤ L*(H+n)

private theorem initial_exists (hb : 3 ≤ b) : ∃ L : Nat, Initial b L := by
  obtain ⟨L, bound⟩ := unit_stride_linear hb 0
  refine ⟨L, ?_⟩
  intro H n x start steps
  apply bound H n 0 _ x (UnitClocks.forward 0 n) start
  intro i hi
  rw [Nat.zero_add]
  exact steps i hi

private theorem small_bound {e0 : Nat} (hb : 2 ≤ b) (hp : 0 < C)
    (ha : a ≤ -↑((b-1)*e0)) (hH : H < b^e0) : Bound b a C H := by
  intro n lo x start steps t ht
  have cap (i : Nat) (hi : i ≤ n) : x i ≤ H := by
    induction i with
    | zero => exact start
    | succ i ih =>
      have prev := ih (by omega)
      rcases steps i hi with h | ⟨y, hy, hs⟩
      · exact h
      have hd := digits_power_bound hb (by omega : y < b^e0)
      omega
  exact Nat.le_trans (cap t ht) (Nat.le_mul_of_pos_left H hp)

private theorem large_bound {L c : Nat} (hb : 2 ≤ b) (ha : a ≤ 0)
    (lin : Initial b L) (hc : 2*L < b^c) (hH : H ≤ b^r)
    (hB : (b-1)*(r+c) ≤ B) (small : C*B < b^k) (fit : k ≤ r)
    (cost : (b-1)*k + (b-1)*k < (b-1)*r)
    (budget : b^(r+c) + C*B ≤ C*H) (prev : Bound b a C B) : Bound b a C H := by
  apply of_whole
  intro x start steps
  have hp : 0 < b^r := Nat.pow_pos (by omega)
  have hP : H ≤ b^(r+c) :=
    Nat.le_trans hH (Nat.pow_le_pow_right (by omega) (Nat.le_add_right _ _))
  have initial (t : Nat) (ht : t ≤ b^r) : x t < b^(r+c) := by
    have zero (i : Nat) (_ : i < b^r) : ComparisonStep b H 0 i (x i) (x (i+1)) := by
      rcases steps i with h | ⟨u, hu, hs⟩
      · exact .inl h
      exact .inr ⟨u, hu, by omega⟩
    calc
      _ ≤ L*(H+b^r) := lin H (b^r) x start zero t ht
      _ ≤ L*(b^r+b^r) := Nat.mul_le_mul_left _ (Nat.add_le_add_right hH _)
      _ = 2*L*b^r := by rw [Nat.mul_add, Nat.mul_assoc, Nat.two_mul]
      _ < b^c*b^r := Nat.mul_lt_mul_of_pos_right hc hp
      _ = b^(r+c) := by rw [Nat.pow_add, Nat.mul_comm]
  have blocks (j : Nat) :
      (∀ i, i ≤ b^r → x (j*b^r+i) ≤ C*H) ∧ x ((j+1)*b^r) ≤ b^(r+c) + B := by
    induction j with
    | zero =>
      simp only [Nat.zero_mul, Nat.zero_add, Nat.one_mul]
      constructor
      · intro i hi
        have := initial i hi
        omega
      · have := initial _ (Nat.le_refl _)
        omega
    | succ j ih =>
      let u := fun i => x ((j+1)*b^r+i) - b^(r+c)
      have init : u 0 ≤ B := by
        have := ih.2
        unfold u
        rw [Nat.add_zero]
        omega
      have move (i : Nat) (hi : i < b^r) : ComparisonStep b B a i (u i) (u (i+1)) := by
        have step := steps ((j+1)*b^r+i)
        rw [Nat.add_assoc ((j+1)*b^r) i 1] at step
        exact excess_step hb ha (Nat.succ_pos j) hi hP hB step
      have peak := prev (b^r) 0 u init (fun i hi => by rw [Nat.zero_add]; exact move i hi)
      have last := return_to_floor hb ha small fit cost u move peak
      constructor
      · intro i hi
        have bound := peak i hi
        unfold u at bound
        omega
      · rw [Nat.succ_mul (j+1)]
        unfold u at last
        omega
  intro t
  have h := (blocks (t / b^r)).1 (t % b^r) (Nat.le_of_lt (Nat.mod_lt t hp))
  rwa [Nat.mul_comm (t / b^r), Nat.div_add_mod] at h

/-- Use the same multiplier C at every induction height. Once the scale
is large, the entire inductive excess C*B fits within the spare term H. -/
theorem exists_bound (hb : 3 ≤ b) :
    ∃ (A : Int) (C : Nat), A ≤ 0 ∧ 0 < C ∧ ∀ a : Int, a ≤ A → ∀ H, Bound b a C H := by
  have hb2 : 2 ≤ b := by omega
  obtain ⟨L, lin⟩ := initial_exists hb
  let c := 2*L
  let C := b^(c+1)+1
  have hc : 2*L < b^c := pow_grows hb2 c
  have hp : 0 < C := Nat.succ_pos _
  obtain ⟨e0, scales⟩ := scale hb2 c C
  refine ⟨-↑((b-1)*e0), C, by omega, hp, ?_⟩
  intro a ha H
  induction H using Nat.strongRecOn with
  | ind H ih =>
    by_cases low : H < b^e0
    · exact small_bound hb2 hp ha low
    obtain ⟨r, k, hH, hP, fit, hk, cost, small⟩ := scales H (by omega)
    let B := (b-1)*(r+c)+1
    have hcb : C*B < H := Nat.lt_of_lt_of_le small hk
    have hlt : B < H := Nat.lt_of_le_of_lt (Nat.le_mul_of_pos_left _ hp) hcb
    have budget : b^(r+c) + C*B ≤ C*H := by
      change b^(r+c) + C*B ≤ (b^(c+1)+1)*H
      rw [Nat.succ_mul (b^(c+1)) H]
      exact Nat.add_le_add hP (Nat.le_of_lt hcb)
    exact large_bound hb2 (by omega) lin hc hH (Nat.le_succ _) small fit cost budget (ih B hlt)

end NegativeFloor

/-- CriticalSpeed §1, unit stride. Every coefficient below one fixed cutoff
has the same uniform bound, including arbitrary starting clocks, fresh
entries and comparison from smaller inputs. -/
theorem negative_floor {b : Nat} (hb : 3 ≤ b) :
    ∃ (A : Int) (C : Nat), A ≤ 0 ∧ 0 < C ∧
      ∀ a : Int, a ≤ A → ∀ (H n lo : Nat) (x : Nat → Nat), x 0 ≤ H →
        (∀ i, i < n → ComparisonStep b H a (lo+i) (x i) (x (i+1))) →
        ∀ t, t ≤ n → x t ≤ C*H :=
  NegativeFloor.exists_bound hb

end Classification.General
