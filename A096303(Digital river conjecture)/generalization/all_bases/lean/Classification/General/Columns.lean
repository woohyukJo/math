import Classification.General.Digits
import Classification.General.RadixSplit

/-! Changes in digit sums at a boundary. Only the first nonzero entry of
the change is prescribed. This suffices for triangular interpolation. -/
namespace Classification.General

variable {b : Nat}

/-- Write the digit sum lost in one carry without a valuation function. -/
theorem digits_pred (hb : 2 ≤ b) {x r : Nat} (hx : b^r ∣ x)
    (hs : ¬ b^(r+1) ∣ x) :
    digits b (x-1) + 1 = digits b x + (b-1)*r := by
  obtain ⟨q, rfl⟩ := hx
  have hp : 0 < b := by omega
  have hu : q % b ≠ 0 := by
    intro h
    obtain ⟨k, hk⟩ := Nat.dvd_of_mod_eq_zero h
    apply hs
    exact ⟨k, by rw [hk, Nat.pow_succ, Nat.mul_assoc]⟩
  have he : digits b (q-1) + 1 = digits b q := by
    have hm := Nat.div_add_mod q b
    have ht := Nat.mod_lt q hp
    have e : q-1 = b*(q/b)+(q%b-1) := by omega
    rw [e, digits_digit hb _ _ (by omega), digits_eq hb q]
    omega
  have pos : 0 < b^r := Nat.pow_pos hp
  have hq : 0 < q := by have := Nat.div_add_mod q b; omega
  have split : b^r*q-1 = (q-1)*b^r+(b^r-1) := by
    rw [Nat.sub_mul, Nat.one_mul, Nat.mul_comm q]
    have := Nat.mul_le_mul_left (b^r) hq
    rw [Nat.mul_one] at this
    omega
  have comp := digits_complement hb r 0 pos
  rw [Nat.sub_zero, digits_zero, Nat.add_zero] at comp
  rw [split, digits_prefix hb _ _ _ (by omega), comp,
      Nat.mul_comm (b^r) q, digits_shift hb]
  omega

theorem trailing_exists (hb : 2 ≤ b) {x : Nat} (hx : 0 < x) :
    ∃ r, b^r ∣ x ∧ ¬ b^(r+1) ∣ x := by
  suffices ∀ n : Nat, ¬ b^n ∣ x → ∃ r, b^r ∣ x ∧ ¬ b^(r+1) ∣ x from
    this x (fun h => Nat.not_le_of_gt (pow_grows hb x) (Nat.le_of_dvd hx h))
  intro n
  induction n with
  | zero => simp
  | succ n ih =>
    intro hn
    by_cases h : b^n ∣ x
    · exact ⟨n, h, hn⟩
    exact ih h

/-- Concatenate two columns of digit sums, for every multiplier up to L. -/
theorem pack_two (hb : 2 ≤ b) (L A B : Nat) :
    ∃ W, ∀ i ≤ L, digits b (i*W) = digits b (i*A) + digits b (i*B) := by
  let k := L*B
  refine ⟨A*b^k+B, ?_⟩
  intro i hi
  have t := Nat.lt_of_le_of_lt (Nat.mul_le_mul_right B hi) (pow_grows hb k)
  rw [Nat.mul_add, ← Nat.mul_assoc, digits_prefix hb _ _ _ t]

private theorem quotient_column (hb : 2 ≤ b) {n i a q : Nat}
    (lo : q*b^n ≤ i*a) (hi : i*a < (q+1)*b^n) (h : Nat) :
    digits b (i*(a+h*b^n)) =
      digits b (i*h+q) + digits b (i*a-q*b^n) := by
  rw [Nat.succ_mul] at hi
  have split : i*(a+h*b^n) = (i*h+q)*b^n+(i*a-q*b^n) := by
    rw [Nat.mul_add, ← Nat.mul_assoc, Nat.add_mul]
    omega
  rw [split, digits_prefix hb _ _ _ (by omega)]

private theorem crossing_cells {P i u k q : Nat} (hk : 0 < k)
    (hu : k*u < P) (hv : P ≤ k*(u+1)) (his : i*k < P)
    (hlo : k*q < i) (hhi : i ≤ k*(q+1)) :
    q*P ≤ i*u ∧ i*u < (q+1)*P ∧
    (if k*(q+1) = i then (q+1)*P else q*P) ≤ i*(u+1) ∧
    i*(u+1) < (q+2)*P ∧ (i < k*(q+1) → i*(u+1) < (q+1)*P) := by
  have hip : 0 < i := by omega
  have u0 := Nat.mul_lt_mul_of_pos_left hu hip
  have v0 := Nat.mul_le_mul_left i hv
  rw [Nat.mul_left_comm i k u] at u0
  rw [Nat.mul_left_comm i k (u+1), Nat.mul_succ, Nat.mul_add, Nat.mul_comm k i] at v0
  have h1 := Nat.mul_le_mul_right P hlo
  have h2 := Nat.mul_le_mul_right P hhi
  rw [Nat.succ_mul, Nat.mul_assoc] at h1
  rw [Nat.mul_assoc k] at h2
  have w1 : q*P ≤ i*u := Nat.le_of_mul_le_mul_left (by omega) hk
  have w2 : i*u < (q+1)*P := Nat.lt_of_mul_lt_mul_left (Nat.lt_of_lt_of_le u0 h2)
  refine ⟨w1, w2, ?_, ?_, ?_⟩
  · split
    · apply Nat.le_of_mul_le_mul_left _ hk
      rename_i eq
      rw [← Nat.mul_assoc k, eq, Nat.mul_succ i, Nat.mul_add k, Nat.mul_comm k i]
      exact v0
    · rw [Nat.mul_succ]
      omega
  · have t := Nat.le_mul_of_pos_right i hk
    rw [Nat.mul_succ i, Nat.succ_mul (q+1)]
    omega
  · intro h
    have t := Nat.mul_le_mul_right P h
    rw [Nat.succ_mul, Nat.mul_assoc k] at t
    apply Nat.lt_of_mul_lt_mul_left (a := k)
    rw [Nat.mul_succ i, Nat.mul_add k, Nat.mul_comm k i]
    omega

/-- Split into equal quotients and a crossing of a single multiple of the base power. -/
private theorem column_difference (hb : 2 ≤ b) {i k n u : Nat} (hi : 0 < i)
    (hk : 0 < k) (hu : k*u < b^n) (hv : b^n ≤ k*(u+1)) (his : i*k < b^n)
    (h0 h1 diff : Nat)
    (test : ∀ w, 0 < w → i = k*w →
      digits b (w*(1+k*h0)) + digits b (w*(1+k*h1)-1) =
      digits b (w*(1+k*h1)) + digits b (w*(1+k*h0)-1) + diff)
    (need : diff ≠ 0 → k ∣ i) :
    digits b (i*(u+1+h0*b^n)) + digits b (i*(u+h1*b^n)) =
      digits b (i*(u+1+h1*b^n)) + digits b (i*(u+h0*b^n)) + diff := by
  let q := (i-1)/k
  have lob : k*q < i := by
    have : q*k ≤ i-1 := Nat.div_mul_le_self (i-1) k
    rw [Nat.mul_comm] at this
    omega
  have hib : i ≤ k*(q+1) := by
    have : i-1 < (q+1)*k := (Nat.div_lt_iff_lt_mul hk).mp (Nat.lt_succ_self q)
    rw [Nat.mul_comm] at this
    omega
  obtain ⟨lo, hi', start, finish, stay⟩ := crossing_cells hk hu hv his lob hib
  rw [quotient_column hb lo hi' h0, quotient_column hb lo hi' h1]
  by_cases e : k*(q+1) = i
  · rw [if_pos e] at start
    have t := test (q+1) (Nat.succ_pos q) e.symm
    have eq (h : Nat) : (q+1)*(1+k*h) = i*h+(q+1) := by
      rw [Nat.mul_add, Nat.mul_one, ← Nat.mul_assoc, Nat.mul_comm (q+1) k, e, Nat.add_comm]
    rw [eq, eq, ← Nat.add_assoc, ← Nat.add_assoc (i*h1), Nat.add_sub_cancel, Nat.add_sub_cancel] at t
    rw [quotient_column hb start finish h0, quotient_column hb start finish h1,
        ← Nat.add_assoc (i*h0), ← Nat.add_assoc (i*h1)]
    omega
  · have he := stay (by omega)
    have hn : diff = 0 := by
      by_cases h : diff = 0
      · exact h
      obtain ⟨w, hw⟩ := need h
      rw [hw] at lob hib e
      have l0 := (Nat.mul_lt_mul_left hk).mp lob
      have h0 := Nat.le_of_mul_le_mul_left hib hk
      exact False.elim (e (congrArg (k*·) (by omega)))
    have l : q*b^n ≤ i*(u+1) := by rw [Nat.mul_succ]; omega
    rw [quotient_column hb l he h0, quotient_column hb l he h1]
    omega

/-- A triangular column with diagonal b-1. There are no demands after j. -/
theorem digit_column (hb : 2 ≤ b) {j : Nat} (hj : 0 < j) (hn : ¬ b ∣ j) :
    ∃ A B : Nat, (∀ i, 0 < i → i < j → digits b (i*A) = digits b (i*B)) ∧
      digits b (j*A) = digits b (j*B) + (b-1) := by
  obtain ⟨k,t,r,h0,h1,hk,ht,ej,small,z0,v0,z1,v1⟩ := split_radix hb hj hn
  let n := j*k
  let u := (b^n-1)/k
  have big : j*k < b^n := pow_grows hb _
  have hu : k*u < b^n := by
    have h : u*k ≤ b^n-1 := Nat.div_mul_le_self (b^n-1) k
    rw [Nat.mul_comm] at h
    omega
  have hv : b^n ≤ k*(u+1) := by
    have h : b^n-1 < (u+1)*k := (Nat.div_lt_iff_lt_mul hk).mp (Nat.lt_succ_self u)
    rw [Nat.mul_comm] at h
    omega
  obtain ⟨A, ha⟩ := pack_two hb j (u+1+h0*b^n) (u+h1*b^n)
  obtain ⟨B, he⟩ := pack_two hb j (u+1+h1*b^n) (u+h0*b^n)
  refine ⟨A,B,?_,?_⟩
  · intro i hi lt
    have hh := Nat.lt_of_le_of_lt (Nat.mul_le_mul_right k (Nat.le_of_lt lt)) big
    rw [ha i (by omega), he i (by omega)]
    apply column_difference hb hi hk hu hv hh h0 h1 0 _ (by simp)
    intro w hw eq
    rw [eq, ej] at lt
    have wt := (Nat.mul_lt_mul_left hk).mp lt
    have hp : 0 < 1+k*h0 := Nat.add_pos_left (by decide) _
    obtain ⟨d, dd, nd⟩ := trailing_exists hb (Nat.mul_pos hw hp)
    have m0 := digits_pred hb dd nd
    have m1 := digits_pred hb ((small w hw wt d).mp dd)
      (fun hc => nd ((small w hw wt (d+1)).mpr hc))
    omega
  · rw [ha j (Nat.le_refl j), he j (Nat.le_refl j)]
    apply column_difference hb hj hk hu hv big h0 h1 (b-1) _ (fun _ => ⟨t, ej⟩)
    intro w _ eq
    rw [ej] at eq
    have e := Nat.eq_of_mul_eq_mul_left hk eq
    subst w
    have m0 := digits_pred hb z0 v0
    have m1 := digits_pred hb z1 v1
    rw [Nat.mul_succ] at m1
    omega

end Classification.General
