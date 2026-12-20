/-
  A096303, round 3, §5: the forward process without the `forward` tables.

  * `fwd36 : FwdRet 0 36 68 9`. Blocks `i = 8q + t`: for `q ≥ 1` the barrier `64 + 2` holds
    (`G(66) = 69`, `G(68) = 70`, prefix cost `s(q) ≥ 1`), so the process stays `≤ 68`; the first
    block (from 36) and the last sixteen clocks `496 … 511` (from 66) are single short runs.
  * `asc_mid`: Lemma 3 for `6 ≤ p ≤ 15` by comparison with `P + Z₃₆(t)` on each `[2^j, 2^(j+1))`,
    `j ≥ 9`, with the pivot `P = 2^13` (`p ≤ 10`) or `2^16` (`p ≥ 11`). (Round 3 states the
    ranges as `p ≤ 12` / `p ≥ 13`; the first 512 steps need `H + 512·a < P`, true for these.)
-/
import DRBarrier

namespace DR
namespace Cand

/-! ## Kernel copies -/

def fstepc (c : Int) (H i x : Nat) : Nat := (max (H : Int) ((Gc x : Int) + c - (s2c i : Int))).toNat

def fwdRunc (c : Int) (H : Nat) : Nat → Nat → Nat → Nat
  | _, 0, x => x
  | i0, k + 1, x => fwdRunc c H (i0 + 1) k (fstepc c H i0 x)

theorem fwdRunc_eq (c : Int) (H : Nat) : ∀ k i0 x, fwdRunc c H i0 k x = fwdRun c H i0 k x := by
  intro k
  induction k with
  | zero => intro _ _; rfl
  | succ k ih =>
    intro i0 x
    simp only [fwdRunc, fwdRun, ih]
    congr 1
    unfold fstepc fstep; rw [Gc_eq, s2c_eq]

def fwdAllc (c : Int) (H i0 x M : Nat) : Nat → Bool
  | 0 => fwdRunc c H i0 0 x ≤ M
  | k + 1 => fwdRunc c H i0 (k + 1) x ≤ M && fwdAllc c H i0 x M k

theorem fwdAllc_sound (c : Int) (H i0 x M : Nat) :
    ∀ K, fwdAllc c H i0 x M K = true → ∀ k, k ≤ K → fwdRun c H i0 k x ≤ M := by
  intro K
  induction K with
  | zero =>
    intro h k hk
    rw [show k = 0 by omega, ← fwdRunc_eq]; simpa [fwdAllc] using h
  | succ K ih =>
    intro h k hk
    simp only [fwdAllc, Bool.and_eq_true, decide_eq_true_eq] at h
    rcases Nat.lt_or_ge k (K + 1) with hk' | hk'
    · exact ih h.2 k (by omega)
    · rw [show k = K + 1 by omega, ← fwdRunc_eq]; exact h.1

theorem fwdRun_succ (c : Int) (H i0 k x : Nat) :
    fwdRun c H i0 (k + 1) x = fstep c H (i0 + k) (fwdRun c H i0 k x) := by
  rw [fwdRun_add]; rfl

theorem FwdRet.up {c : Int} {H M j : Nat} (h : FwdRet c H M j) : ∀ j', j ≤ j' → FwdRet c H M j' := by
  intro j' hj
  obtain ⟨e, rfl⟩ : ∃ e, j' = j + e := ⟨j' - j, by omega⟩
  clear hj
  induction e with
  | zero => exact h
  | succ e ih => exact ih.double

/-! ## The process at floor 36 -/

/-- One block `[8q, 8q + 8)`, `q ≥ 1`, started `≤ B`, under the barrier conditions
    `G(B) ≤ M + 1`, `G(M) ≤ M + 2`, `G(M) ≤ B + 4`: it stays `≤ M` and ends `≤ B`. -/
theorem fwd_block (H B M q x : Nat) (hHB : H ≤ B) (hBM : B ≤ M) (gB : G B ≤ M + 1)
    (gM : G M ≤ M + 2) (gMB : G M ≤ B + 4) (hq : 1 ≤ q) (hx : x ≤ B) :
    ∀ t, t ≤ 8 → fwdRun 0 H (8 * q) t x ≤ M ∧ (t = 0 ∨ t = 8 → fwdRun 0 H (8 * q) t x ≤ B) := by
  have hsq := s2_pos q hq
  intro t
  induction t with
  | zero => intro _; exact ⟨by simp only [fwdRun]; omega, fun _ => by simp only [fwdRun]; omega⟩
  | succ t ih =>
    intro ht
    obtain ⟨ih1, ih2⟩ := ih (by omega)
    rw [fwdRun_succ]
    have hs : s2 (8 * q + t) = s2 q + s2 t := by
      rw [show 8 * q + t = q * 2 ^ 3 + t by rw [Nat.mul_comm]]
      exact s2_prefix q 3 t (by simp; omega)
    generalize fwdRun 0 H (8 * q) t x = y at ih1 ih2
    unfold fstep
    rw [hs]
    rcases Nat.eq_zero_or_pos t with h0 | hpos
    · subst h0
      have := G_mono (ih2 (Or.inl rfl))
      constructor <;> intros <;> omega
    · have hG := G_mono ih1
      have hst := s2_pos t hpos
      rcases Nat.lt_or_ge t 7 with h7 | h7
      · constructor <;> intros <;> omega
      · have e : t = 7 := by omega
        subst e
        have s7 : s2 7 = 3 := s2_val 7 3 (by decide)
        constructor <;> intros <;> omega

/-- Return at 512 from the barrier: the first block (from `H`) and the last sixteen clocks
    (from `B`) are given; the blocks `q = 1 … 61` follow from `fwd_block`. -/
theorem fwd_floor (H B M : Nat) (hHB : H ≤ B) (hBM : B ≤ M) (gB : G B ≤ M + 1)
    (gM : G M ≤ M + 2) (gMB : G M ≤ B + 4)
    (first : ∀ k, k ≤ 8 → fwdRun 0 H 0 k H ≤ M) (first8 : fwdRun 0 H 0 8 H ≤ B)
    (last : ∀ k, k ≤ 16 → fwdRun 0 H 496 k B ≤ M) (lastv : fwdRun 0 H 496 16 B = H) :
    FwdRet 0 H M 9 := by
  have blocks : ∀ q, 1 ≤ q → q ≤ 62 →
      fwdRun 0 H 0 (8 * q) H ≤ B ∧ ∀ k, k ≤ 8 * q → fwdRun 0 H 0 k H ≤ M := by
    intro q hq1 hq
    induction q with
    | zero => omega
    | succ q ih =>
      rcases Nat.eq_zero_or_pos q with h0 | hpos
      · subst h0
        exact ⟨first8, fun k hk => first k (by omega)⟩
      · obtain ⟨ih1, ih2⟩ := ih hpos (by omega)
        have hb := fwd_block H B M q _ hHB hBM gB gM gMB hpos ih1
        refine ⟨?_, fun k hk => ?_⟩
        · rw [show 8 * (q + 1) = 8 * q + 8 by omega, fwdRun_add, Nat.zero_add]
          exact (hb 8 (Nat.le_refl _)).2 (Or.inr rfl)
        · rcases Nat.lt_or_ge k (8 * q) with h | h
          · exact ih2 k (by omega)
          · rw [show k = 8 * q + (k - 8 * q) by omega, fwdRun_add, Nat.zero_add]
            exact (hb (k - 8 * q) (by omega)).1
  obtain ⟨b1, b2⟩ := blocks 62 (by decide) (Nat.le_refl _)
  have hmono : ∀ k, fwdRun 0 H 496 k (fwdRun 0 H 0 496 H) ≤ fwdRun 0 H 496 k B :=
    fun k => fwdRun_mono H (Int.le_refl 0) k 496 b1
  have e512 : (2 : Nat) ^ 9 = 496 + 16 := by decide
  refine ⟨fun k hk => ?_, ?_⟩
  · rcases Nat.lt_or_ge k 496 with h | h
    · exact b2 k (by omega)
    · rw [show k = 496 + (k - 496) by omega, fwdRun_add, Nat.zero_add]
      exact Nat.le_trans (hmono _) (last _ (by omega))
  · rw [e512, fwdRun_add, Nat.zero_add]
    apply Nat.le_antisymm
    · have := hmono 16; omega
    · exact fwdRun_ge 0 H _ _ _ (fwdRun_ge 0 H _ _ _ (Nat.le_refl _))

/-- **Round 3, §5.** `Z₃₆ ≤ 68` up to time 512, and `Z₃₆(512) = 36` (barrier `66 = 64 + 2`). -/
theorem fwd36 : FwdRet 0 36 68 9 :=
  fwd_floor 36 66 68 (by decide) (by decide)
    (Nat.le_of_eq (G_val 66 69 (by decide +kernel))) (Nat.le_of_eq (G_val 68 70 (by decide +kernel)))
    (Nat.le_of_eq (G_val 68 70 (by decide +kernel)))
    (fun k hk => Nat.le_trans (fwdAllc_sound 0 36 0 36 64 8 (by decide +kernel) k hk) (by decide))
    (Nat.le_trans (fwdAllc_sound 0 36 0 36 64 8 (by decide +kernel) 8 (Nat.le_refl _)) (by decide))
    (fwdAllc_sound 0 36 496 66 68 16 (by decide +kernel))
    (by rw [← fwdRunc_eq]; decide +kernel)

/-- `Z₁₆ ≤ 36` (barrier `34 = 32 + 2`). -/
theorem fwd16 : FwdRet 0 16 36 9 :=
  fwd_floor 16 34 36 (by decide) (by decide)
    (Nat.le_trans (Nat.le_of_eq (G_val 34 36 (by decide +kernel))) (by decide))
    (Nat.le_of_eq (G_val 36 38 (by decide +kernel)))
    (Nat.le_of_eq (G_val 36 38 (by decide +kernel)))
    (fwdAllc_sound 0 16 0 16 36 8 (by decide +kernel))
    (fwdAllc_sound 0 16 0 16 34 8 (by decide +kernel) 8 (Nat.le_refl _))
    (fwdAllc_sound 0 16 496 34 36 16 (by decide +kernel))
    (by rw [← fwdRunc_eq]; decide +kernel)

/-- A higher floor dominates. -/
theorem ascRun_floor_mono {H H' : Nat} (h : H ≤ H') : ∀ i, ascRun H i ≤ ascRun H' i
  | 0 => h
  | i + 1 => by
    have := ascRun_floor_mono h i
    have := G_mono this
    simp only [ascRun]; omega

/-- **Lemma 3 for `2 ≤ p ≤ 5`**: below the floors 16 and 36. -/
theorem asc_low (p : Nat) (h2 : 2 ≤ p) (h5 : p ≤ 5) : ∀ i, ascRun (2 ^ p) i ≤ (2 ^ p) ^ 3 := by
  intro i
  rcases (show p = 2 ∨ p = 3 ∨ p = 4 ∨ p = 5 by omega) with rfl | rfl | rfl | rfl
  · have := ascRun_floor_mono (show 2 ^ 2 ≤ 16 by decide) i
    have := fwd16.all i
    have : (2 ^ 2 : Nat) ^ 3 = 64 := by decide
    omega
  · have := ascRun_floor_mono (show 2 ^ 3 ≤ 36 by decide) i
    have := fwd36.all i
    have : (2 ^ 3 : Nat) ^ 3 = 512 := by decide
    omega
  · have := ascRun_floor_mono (show 2 ^ 4 ≤ 36 by decide) i
    have := fwd36.all i
    have : (2 ^ 4 : Nat) ^ 3 = 4096 := by decide
    omega
  · have := ascRun_floor_mono (show 2 ^ 5 ≤ 36 by decide) i
    have := fwd36.all i
    have : (2 ^ 5 : Nat) ^ 3 = 32768 := by decide
    omega

/-! ## Lemma 3 for `6 ≤ p ≤ 15` -/

/-- `asc` written with `fstep` (clock offsets). -/
theorem ascRun_succ (H i : Nat) : ascRun H (i + 1) = fstep 0 H i (ascRun H i) := by
  simp only [ascRun, fstep]; omega

/-- Comparison with the pivot `P = 2^a`, `H ≤ P`, `a ≤ 38`: on `[2^j, 2^(j+1))` the excess over
    `P` is dominated by `Z₃₆` run on the low clock. -/
theorem asc_pivot (H a j : Nat) (hHP : H ≤ 2 ^ a) (ha : a ≤ 38)
    (h0 : ascRun H (2 ^ j) ≤ 2 ^ a + 36) :
    ∀ t, t ≤ 2 ^ j → ascRun H (2 ^ j + t) ≤ 2 ^ a + fwdRun 0 36 0 t 36 := by
  intro t
  induction t with
  | zero => intro _; simpa [fwdRun] using h0
  | succ t ih =>
    intro ht
    have hY := ih (by omega)
    rw [show 2 ^ j + (t + 1) = (2 ^ j + t) + 1 by omega, ascRun_succ, fwdRun_succ, Nat.zero_add]
    have hs := s2_add_pow j t (by omega)
    generalize ascRun H (2 ^ j + t) = Z at hY
    generalize fwdRun 0 36 0 t 36 = Y at hY
    have h1 := G_mono hY
    have h2 := G_pow_add_le a Y
    unfold fstep
    rw [hs]
    omega

/-- Lemma 3 below a pivot `P = 2^a` with `H + 512·a < P`, `a ≤ 38`: `Z_H ≤ P + 68`. -/
theorem asc_piv (p a : Nat) (ha : a ≤ 38) (hstart : 2 ^ p + 512 * a < 2 ^ a) :
    ∀ i, ascRun (2 ^ p) i ≤ 2 ^ a + 68 := by
  have hHP : 2 ^ p ≤ 2 ^ a := by omega
  -- the first 512 steps stay below the pivot
  have early : ∀ i, i ≤ 512 → ascRun (2 ^ p) i ≤ 2 ^ p + a * i := by
    intro i
    induction i with
    | zero => intro _; simp [ascRun]
    | succ i ih =>
      intro hi
      have hZ := ih (by omega)
      have hmul : a * i + a = a * (i + 1) := (Nat.mul_succ a i).symm
      have hai : a * (i + 1) ≤ 512 * a := by rw [Nat.mul_comm]; exact Nat.mul_le_mul_right a hi
      simp only [ascRun]
      have := G_le_add (ascRun (2 ^ p) i) a (by
        have : a * i ≤ 512 * a := by rw [Nat.mul_comm]; exact Nat.mul_le_mul_right a (by omega)
        omega)
      omega
  have hret := fwd36
  have blk : ∀ e, ascRun (2 ^ p) (2 ^ (9 + e)) ≤ 2 ^ a + 36 := by
    intro e
    induction e with
    | zero =>
      have := early 512 (Nat.le_refl _)
      have : a * 512 = 512 * a := Nat.mul_comm a 512
      rw [show (2 : Nat) ^ (9 + 0) = 512 by decide]; omega
    | succ e ih =>
      have hj := asc_pivot (2 ^ p) a (9 + e) hHP ha ih (2 ^ (9 + e)) (Nat.le_refl _)
      rw [show 2 ^ (9 + e) + 2 ^ (9 + e) = 2 ^ (9 + (e + 1)) by
        rw [show 9 + (e + 1) = (9 + e) + 1 by omega, Nat.pow_succ]; omega,
        ((hret.up (9 + e) (by omega)).2)] at hj
      exact hj
  intro i
  rcases Nat.lt_or_ge i 512 with h | h
  · have := early i (by omega)
    have : a * i ≤ 512 * a := by rw [Nat.mul_comm]; exact Nat.mul_le_mul_right a (by omega)
    omega
  · -- `i = 2^j + t` with `j ≥ 9`
    have h1 := Nat.log2_self_le (show i ≠ 0 by omega)
    have h2 := @Nat.lt_log2_self i
    generalize hj : Nat.log2 i = j at h1 h2
    have hj9 : 9 ≤ j := by
      rcases Nat.lt_or_ge j 9 with hl | hl
      · have := pow2_mono (show j + 1 ≤ 9 by omega)
        have : (2 : Nat) ^ 9 = 512 := by decide
        omega
      · exact hl
    have hp2 : 2 ^ (j + 1) = 2 ^ j + 2 ^ j := by rw [Nat.pow_succ]; omega
    have hb := blk (j - 9)
    rw [show 9 + (j - 9) = j by omega] at hb
    have := asc_pivot (2 ^ p) a j hHP ha hb (i - 2 ^ j) (by omega)
    rw [show 2 ^ j + (i - 2 ^ j) = i by omega] at this
    have := (hret.up j hj9).1 (i - 2 ^ j) (by omega)
    omega

/-- **Lemma 3 for `6 ≤ p ≤ 15`** (round 3, §5): pivot `2^13` for `p ≤ 10`, `2^16` above. -/
theorem asc_mid (p : Nat) (h6 : 6 ≤ p) (h15 : p ≤ 15) : ∀ i, ascRun (2 ^ p) i ≤ (2 ^ p) ^ 3 := by
  intro i
  rcases Nat.lt_or_ge p 11 with h | h
  · have hb := asc_piv p 13 (by decide) (by
      have := pow2_mono (show p ≤ 10 by omega); have : (2 : Nat) ^ 10 = 1024 := by decide
      have : (2 : Nat) ^ 13 = 8192 := by decide
      omega) i
    have := Nat.pow_le_pow_left (pow2_mono h6) 3
    have : ((2 : Nat) ^ 6) ^ 3 = 262144 := by decide
    have : (2 : Nat) ^ 13 = 8192 := by decide
    omega
  · have hb := asc_piv p 16 (by decide) (by
      have := pow2_mono h15; have : (2 : Nat) ^ 15 = 32768 := by decide
      have : (2 : Nat) ^ 16 = 65536 := by decide
      omega) i
    have := Nat.pow_le_pow_left (pow2_mono h) 3
    have : ((2 : Nat) ^ 11) ^ 3 = 8589934592 := by decide
    have : (2 : Nat) ^ 16 = 65536 := by decide
    omega

end Cand
end DR
