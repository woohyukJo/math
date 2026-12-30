import Classification.General.Layout

/-! Removal of the common high fields in FiniteBridge §3. Count all
powers of the base through a row, including one, and subtract one from
the count. This gives the signed coefficient of `K*W+n*v+C` even at
the final output. The bounded low digits are chosen independently. -/
namespace Classification.General

/-- The last `Q+1` descending steps. The only possibly negative entries
are outputs at zero. The last condition permits gluing to higher rows. -/
structure PeelTrace (b Q n K C v W : Nat) {M : Nat} (k x z : Fin M → Nat)
    (T : Nat → Int) (r : Nat → Fin M → Int) : Prop where
  start : ∀ i, r (Q+1) i = ↑(k i*W+(n-(Q+1))*v+x i)
  finish : ∀ i, r 0 i = ↑(k i*W) - (↑(K*W) : Int) - ↑C + ↑(z i)
  rows : ∀ j, 0 < j → j ≤ Q+1 → ((b-1 : Nat) : Int) ∣ T j ∧
    ∀ i, 0 ≤ r j i ∧ r (j-1) i = (↑(step b 0 (r j i).toNat) : Int) + T j
  same : ∀ j, 0 < j → b*j ≤ Q+1 → T (b*j) = T j
  zero : ∀ j, 0 < j → j ≤ Q+1 → Q+1 < b*j → b*j ≤ b*Q-1 → T j = 0

variable {b Q q n K L C v W M : Nat}

open scoped Classical

private def powerRow (b j : Nat) : Prop := ∃ d : Nat, j = b^d

private noncomputable def hits (b : Nat) : Nat → Nat
  | 0 => 0
  | j+1 => hits b j + if powerRow b (j+1) then 1 else 0

private noncomputable def coeff (b Q j : Nat) : Int :=
  if j ≤ Q then (hits b j : Int)-1 else 0

private theorem hits_bound (b j : Nat) : hits b j ≤ j ∧ (0 < j → 0 < hits b j) := by
  induction j with
  | zero => simp [hits]
  | succ j ih =>
    rw [hits]
    by_cases hj : j = 0
    · have one : powerRow b 1 := ⟨0, (Nat.pow_zero b).symm⟩
      simp [hj, one, hits]
    split <;> omega

private theorem coeff_bounds (b Q : Nat) {j : Nat} (hj : 0 < j) :
    0 ≤ coeff b Q j ∧ (coeff b Q j).toNat ≤ j := by
  have := hits_bound b j
  unfold coeff
  split <;> omega

private theorem hits_lt (hb : 3 ≤ b) (j r : Nat) (hle : j < b^r) : hits b j ≤ r := by
  induction j generalizing r with
  | zero => simp [hits]
  | succ j ih =>
    rw [hits]
    split
    · rename_i hp
      obtain ⟨d,eq⟩ := hp
      have t : d < r := by
        apply Nat.lt_of_not_ge
        intro h
        have := Nat.pow_le_pow_right (by omega : 0 < b) h
        omega
      have := ih d (by omega)
      omega
    · simpa using ih r (by omega)

private theorem coeff_order (hb : 3 ≤ b) (hQ : Q = b^q) (hn : Q+1 ≤ n) (j : Nat) :
    b^(coeff b Q j).toNat ≤ max 1 n := by
  apply Nat.le_trans _ (show Q ≤ max 1 n by omega)
  rw [hQ]
  apply Nat.pow_le_pow_right (by omega)
  unfold coeff
  split
  · rename_i hj
    have := hits_lt hb j (q+1)
        (Nat.lt_of_le_of_lt (show j ≤ b^q by omega) (Nat.pow_lt_pow_succ (by omega)))
    omega
  · simp

private theorem coeff_change {j : Nat} (b : Nat) (hj : 0 < j) (hle : j ≤ Q) :
    coeff b Q (j-1) - coeff b Q j = if powerRow b j then -1 else 0 := by
  cases j with
  | zero => omega
  | succ j =>
    rw [Nat.succ_sub_one, coeff, if_pos (by omega), coeff, if_pos hle, hits]
    split <;> omega

private theorem powerRow_mul (hb : 3 ≤ b) {j : Nat} (hj : 0 < j) :
    powerRow b (b*j) ↔ powerRow b j := by
  constructor
  · rintro ⟨d, hd⟩
    cases d with
    | zero =>
      have := Nat.le_mul_of_pos_right b hj
      rw [Nat.pow_zero] at hd
      omega
    | succ d =>
      rw [Nat.pow_succ, Nat.mul_comm (b^d)] at hd
      exact ⟨d, Nat.mul_left_cancel (by omega) hd⟩
  · rintro ⟨d, rfl⟩
    exact ⟨d+1, by rw [Nat.pow_succ, Nat.mul_comm]⟩

private theorem before_top (hb : 3 ≤ b) (hQ : Q = b^q) {j : Nat}
    (hj : 0 < j) (h : b*j ≤ Q+1) : b*j ≤ Q := by
  by_cases hq : q = 0
  · rw [hQ, hq, Nat.pow_zero] at h
    have := Nat.le_mul_of_pos_right b hj
    omega
  have hd : b ∣ Q := hQ.symm ▸ Nat.dvd_of_pow_dvd (by omega : 1 ≤ q) (Nat.dvd_refl (b^q))
  have hne : b*j ≠ Q+1 := by
    intro he
    have := Nat.eq_one_of_dvd_one ((Nat.dvd_add_iff_right hd).mpr ⟨j, he.symm⟩)
    omega
  omega

private theorem coeff_repeat (hb : 3 ≤ b) (hQ : Q = b^q) {j : Nat} (hj : 0 < j)
    (h : b*j ≤ Q+1) :
    coeff b Q (b*j-1) - coeff b Q (b*j) = coeff b Q (j-1) - coeff b Q j := by
  have hbj := before_top hb hQ hj h
  have hle := Nat.le_mul_of_pos_left j (by omega : 0 < b)
  rw [coeff_change b (by omega) hbj, coeff_change b hj (by omega), powerRow_mul hb hj]

private theorem coeff_zero (hb : 3 ≤ b) (hQ : Q = b^q) {j : Nat} (hj : 0 < j)
    (hlo : Q+1 < b*j) (hhi : b*j ≤ b*Q-1) : coeff b Q (j-1) - coeff b Q j = 0 := by
  have pos := Nat.mul_pos (by omega : 0 < b) hj
  have hjQ : j < Q := Nat.lt_of_mul_lt_mul_left (a := b) (by omega)
  rw [coeff_change b hj (Nat.le_of_lt hjQ), if_neg]
  rintro ⟨d, hd⟩
  have hdq : d < q := by
    apply Nat.lt_of_not_ge
    intro h
    have := Nat.pow_le_pow_right (by omega : 0 < b) h
    omega
  have hle := Nat.pow_le_pow_right (by omega : 0 < b) hdq
  rw [Nat.pow_succ, Nat.mul_comm (b^d), ← hd, ← hQ] at hle
  omega

/-- Low-field recurrence (12), using only fixed data. -/
private def lowNext (b n j t x : Nat) : Nat :=
  step b 0 x + digits b ((n-j+t*n)*(b-1)) + digits b (t*(b-1))

private def lowRun (b n Q : Nat) (t : Nat → Nat) (x : Nat) : Nat → Nat
  | 0 => x
  | u+1 => lowNext b n (Q+1-u) (t (Q+1-u)) (lowRun b n Q t x u)

private theorem low_family (b n Q : Nat) (t : Nat → Nat) (x : Fin M → Nat) :
    ∃ X : Nat → Fin M → Nat, X (Q+1) = x ∧
      (∀ j, 0 < j → j ≤ Q+1 → ∀ i, X (j-1) i = lowNext b n j (t j) (X j i)) ∧
      (∀ j, j ≤ Q+1 → ∀ i, X j i ≤ X 0 i) := by
  let X := fun j i => lowRun b n Q t (x i) (Q+1-j)
  have next (j : Nat) (hj : 0 < j) (htop : j ≤ Q+1) (i : Fin M) :
      X (j-1) i = lowNext b n j (t j) (X j i) := by
    unfold X
    rw [show Q+1-(j-1) = Q+1-j+1 by omega, lowRun, show Q+1-(Q+1-j) = j by omega]
  refine ⟨X, ?_, next, ?_⟩
  · funext i
    simp [X, lowRun]
  · intro j hj i
    induction j with
    | zero => exact Nat.le_refl _
    | succ j ih =>
      have h := next (j+1) (Nat.succ_pos _) hj i
      rw [Nat.succ_sub_one, lowNext, step] at h
      have := ih (by omega)
      omega

/-- The high fields contribute exactly the two additional digit sums
and the common increment `v`. -/
private theorem peel_step (layout : Layout b n K L C v W) {j t k x : Nat}
    (hj : j ≤ n) (ht : t ≤ n) (small : b^t ≤ max 1 n) (hk : 1 ≤ k ∧ k < K) (hx : x ≤ L) :
    step b 0 (k*W+(n-j)*v+x+t*(K*W+n*v+C)) =
      k*W+(n-j+1)*v+lowNext b n j t x+t*(K*W+n*v+C) := by
  have hi : k+t*K ≤ (t+1)*K := by
    rw [Nat.succ_mul]
    omega
  have hv : n-j+t*n ≤ (n+1)*n := by
    have := Nat.mul_le_mul_right n ht
    rw [Nat.succ_mul]
    omega
  have split : k*W+(n-j)*v+x+t*(K*W+n*v+C) =
      (k+t*K)*W+(n-j+t*n)*v+t*C+x := by
    rw [Nat.mul_add t, Nat.mul_add t, Nat.add_mul k, Nat.add_mul (n-j),
        Nat.mul_assoc t K W, Nat.mul_assoc t n v]
    omega
  have hd := layout.sums _ _ t x (by omega : 0 < k+t*K) hi hv ht small hx
  rw [← split] at hd
  rw [step, hd, lowNext, step, Nat.succ_mul]
  omega

/-- The low outputs and their bound precede every choice of the high
fields. They apply uniformly to any larger layout bound. -/
theorem peel_exists (hb : 3 ≤ b) (hQ : Q = b^q) (hn : Q+1 ≤ n)
    (k x : Fin M → Nat) (hk : ∀ i, 1 ≤ k i ∧ k i < K) :
    ∃ z : Fin M → Nat, ∃ L : Nat, (∀ i, z i ≤ L) ∧
      ∀ L' ≥ L, ∀ C v W : Nat, Layout b n K L' C v W → b-1 ∣ C →
        ∃ (T : Nat → Int) (r : Nat → Fin M → Int), PeelTrace b Q n K C v W k x z T r := by
  let t := fun j => (coeff b Q j).toNat
  obtain ⟨X, htop, next, bound⟩ := low_family b n Q t x
  obtain ⟨L, hL⟩ := fin_bound (X 0)
  refine ⟨X 0, L, hL, ?_⟩
  intro L' hL' C v W layout hc
  let E := K*W+n*v+C
  let T := fun j => (coeff b Q (j-1) - coeff b Q j) * (E : Int)
  let r := fun j i => (↑(k i*W+(n-j)*v+X j i) : Int) + coeff b Q j * (E : Int)
  have hdE : b-1 ∣ E :=
    Nat.dvd_add (Nat.dvd_add (Nat.dvd_mul_left_of_dvd layout.multiple K)
      (Nat.dvd_mul_left_of_dvd layout.baseline n)) hc
  refine ⟨T, r, ?_, ?_, ?_, ?_, ?_⟩
  · intro i
    simp [r, htop, coeff, show ¬ Q+1 ≤ Q by omega]
  · intro i
    simp [r, coeff, hits, E]
    omega
  · intro j hj hj'
    refine ⟨Int.dvd_trans (Int.ofNat_dvd.mpr hdE) (Int.dvd_mul_left _ _), ?_⟩
    intro i
    obtain ⟨hpos, ht⟩ := coeff_bounds b Q hj
    have ht' : (t j : Int) = coeff b Q j := Int.toNat_of_nonneg hpos
    have hx : X j i ≤ L' := Nat.le_trans (bound j hj' i) (Nat.le_trans (hL i) hL')
    have hr : r j i = ↑(k i*W+(n-j)*v+X j i+t j*E) := by
      unfold r
      rw [Int.ofNat_add _ (t j*E), Int.ofNat_mul (t j), ht']
    rw [hr, Int.toNat_ofNat]
    refine ⟨Int.ofNat_nonneg _, ?_⟩
    have htN : t j ≤ n := Nat.le_trans ht (by omega)
    rw [peel_step layout (by omega : j ≤ n) htN (coeff_order hb hQ hn j) (hk i) hx, ← next j hj hj' i]
    unfold r T
    rw [show n-(j-1) = n-j+1 by omega, Int.ofNat_add _ (t j*E), Int.ofNat_mul (t j),
        ht', Int.sub_mul]
    omega
  · intro j hj hj'
    unfold T
    rw [coeff_repeat hb hQ hj hj']
  · intro j hj _ hlo hhi
    unfold T
    rw [coeff_zero hb hQ hj hlo hhi, Int.zero_mul]

end Classification.General
