/-
  A096303, round 3, §8: the cap without the `cap` tables.

  * `leaf13` (§8.1): `11 ≤ k ≤ 14` ⇒ `v_{P+M} ≤ P + 13`. In blocks `j = 4q + t` the recursion
    `x' = F(x) − a − s(t)` (`a = s(q) − 1`) keeps the start `≤ 17` (`≤ 13` before `a = 0`);
    each block is the four-step check `blkOk` over the start values only.
  * `mid_gen` (§8.2): the comparison after `D = P + M/2` by a late start.
  * `mid_all`: `≤ P + 13` (`k ≤ 14`), `≤ P + M/2 + 68` (`15 ≤ k ≤ 38`), `≤ P + 3M/4` (`k ≥ 39`).
  * `cap_of` for `m ≥ 12`, and `v_B ≤ 2061` at `B = 4096` (`cap_4096`).
-/
import DRCap

namespace DR
namespace Cand

theorem pow_half (k : Nat) (hk : 1 ≤ k) : 2 ^ k = 2 * 2 ^ (k - 1) := by
  obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
  rw [Nat.pow_succ, Nat.add_sub_cancel]; omega

/-! ## One block of four steps -/

/-- All continuations of four steps `x' = F(x) − a − s(t)` (`x ≥ 0`), `x' ≤ 12 − a − s(t)`
    (`x < 0`), started from `x` at offset `t`, end `≤ e`. `-1` stands for every negative value. -/
def blkOk (a e : Nat) : Nat → Nat → Int → Bool
  | 0, _, x => decide (x ≤ e)
  | n + 1, t, x =>
    if 0 ≤ x then blkOk a e n (t + 1) (x + s2c x.toNat - a - s2c t)
    else (List.range 13).all (fun y => if (y : Int) ≤ 12 - a - s2c t then blkOk a e n (t + 1) y else true)
      && blkOk a e n (t + 1) (-1)

theorem blkOk_neg (a e : Nat) : ∀ n t (y : Int), y < 0 → blkOk a e n t y = blkOk a e n t (-1) := by
  intro n t y hy
  cases n with
  | zero => simp only [blkOk]; rw [decide_eq_true (by omega), decide_eq_true (by omega)]
  | succ n => simp only [blkOk]; rw [if_neg (by omega), if_neg (by omega)]

theorem blkOk_sound (a e : Nat) : ∀ n t (x : Nat → Int),
    (∀ u, u < n → (0 ≤ x u → x (u + 1) = x u + s2 (x u).toNat - a - s2 (t + u)) ∧
      (x u < 0 → x (u + 1) ≤ 12 - a - s2 (t + u))) →
    blkOk a e n t (x 0) = true → x n ≤ e := by
  intro n
  induction n with
  | zero => intro t x _ h; simpa [blkOk] using h
  | succ n ih =>
    intro t x htr h
    have h1 : blkOk a e n (t + 1) (x 1) = true := by
      obtain ⟨hp, hn⟩ := htr 0 (by omega)
      simp only [Nat.add_zero, Nat.zero_add] at hp hn
      simp only [blkOk, s2c_eq] at h
      by_cases hx : 0 ≤ x 0
      · rw [if_pos hx] at h; rw [hp hx]; exact h
      · rw [if_neg hx, Bool.and_eq_true, List.all_eq_true] at h
        have hb := hn (by omega)
        by_cases h0 : 0 ≤ x 1
        · have := h.1 (x 1).toNat (List.mem_range.mpr (by omega))
          rw [if_pos (by omega), show (((x 1).toNat : Nat) : Int) = x 1 by omega] at this
          exact this
        · rw [blkOk_neg a e n (t + 1) (x 1) (by omega)]; exact h.2
    have := ih (t + 1) (fun u => x (u + 1)) (fun u hu => by
      have := htr (u + 1) (by omega)
      rw [show t + 1 + u = t + (u + 1) by omega]
      exact this) h1
    exact this

theorem blk_a0 : ∀ y : Nat, y < 14 → blkOk 0 17 4 0 (y : Int) = true := by decide +kernel
theorem blk_a1 : ∀ y : Nat, y < 18 → blkOk 1 17 4 0 (y : Int) = true := by decide +kernel
theorem blk_a2 : ∀ a : Nat, a < 12 → 2 ≤ a → ∀ y : Nat, y < 18 → blkOk a 13 4 0 (y : Int) = true := by
  decide +kernel
theorem blk_neg : blkOk 0 17 4 0 (-1) = true ∧ blkOk 1 17 4 0 (-1) = true ∧
    ∀ a : Nat, a < 12 → 2 ≤ a → blkOk a 13 4 0 (-1) = true := by decide +kernel

/-- **One block** (§8.1): start `≤ 17` (`≤ 13` when `a = 0`) ⇒ end `≤ 17`, and `≤ 13` when `a ≥ 2`. -/
theorem block_end (a : Nat) (ha : a ≤ 11) (x : Nat → Int)
    (htr : ∀ u, u < 4 → (0 ≤ x u → x (u + 1) = x u + s2 (x u).toNat - a - s2 (0 + u)) ∧
      (x u < 0 → x (u + 1) ≤ 12 - a - s2 (0 + u)))
    (h0 : x 0 ≤ 17) (h0' : a = 0 → x 0 ≤ 13) : x 4 ≤ 17 ∧ (2 ≤ a → x 4 ≤ 13) := by
  have start : ∀ e b, (∀ y : Nat, y < b → blkOk a e 4 0 y = true) → blkOk a e 4 0 (-1) = true →
      x 0 < b → x 4 ≤ e := by
    intro e b hall hneg hx
    apply blkOk_sound a e 4 0 x htr
    by_cases h : 0 ≤ x 0
    · have := hall (x 0).toNat (by omega)
      rwa [show (((x 0).toNat : Nat) : Int) = x 0 by omega] at this
    · rw [blkOk_neg a e 4 0 _ (by omega)]; exact hneg
  obtain ⟨n0, n1, n2⟩ := blk_neg
  rcases Nat.lt_or_ge a 2 with h | h
  · rcases (show a = 0 ∨ a = 1 by omega) with rfl | rfl
    · exact ⟨start 17 14 blk_a0 n0 (by have := h0' rfl; omega), fun h => absurd h (by omega)⟩
    · exact ⟨start 17 18 blk_a1 n1 (by omega), fun h => absurd h (by omega)⟩
  · have := start 13 18 (blk_a2 a (by omega) h) (n2 a (by omega) h) (by omega)
    exact ⟨by omega, fun _ => this⟩

/-! ## Digit facts -/

theorem s2_pow_pred : ∀ c q, 2 ^ c ≤ q → s2 q = 1 → c ≤ s2 (q - 1) := by
  intro c
  induction c with
  | zero => intro _ _ _; omega
  | succ c ih =>
    intro q hq hs
    have hpos := Nat.two_pow_pos c
    have hc2 : 2 ^ (c + 1) = 2 * 2 ^ c := by rw [Nat.pow_succ]; omega
    have he := s2_eq q
    rcases Nat.mod_two_eq_zero_or_one q with h0 | h1
    · obtain ⟨r, rfl⟩ : ∃ r, q = 2 * r := ⟨q / 2, by omega⟩
      rw [show 2 * r / 2 = r by omega, hs] at he
      have := ih r (by omega) (by omega)
      rw [show 2 * r - 1 = 2 * (r - 1) + 1 by omega, s2_odd]
      omega
    · have : s2 (q / 2) = 0 := by omega
      have hq0 : q / 2 = 0 := by
        rcases Nat.eq_zero_or_pos (q / 2) with h | h
        · exact h
        · have := s2_pos (q / 2) h; omega
      omega

theorem s2_pow_pred3 (q : Nat) (hq : 5 ≤ q) (hs : s2 q = 1) : 3 ≤ s2 (q - 1) := by
  rcases Nat.lt_or_ge q 8 with h | h
  · rcases (show q = 5 ∨ q = 6 ∨ q = 7 by omega) with rfl | rfl | rfl
    · rw [s2_val 5 2 (by decide)] at hs; omega
    · rw [s2_val 6 2 (by decide)] at hs; omega
    · rw [s2_val 7 3 (by decide)] at hs; omega
  · exact s2_pow_pred 3 q (by simpa using h) hs

/-! ## §8.1: small exponents -/

/-- **Invariance for `11 ≤ k ≤ 14`**: `v_{P+M} ≤ P + 13`. -/
theorem leaf13 (V : Nat → Int) (m lo k n : Nat)
    (hV : ∀ s, lo ≤ s → V (s + 1) = diagStep s (V s))
    (hr : ∀ t, lo ≤ t → t ≤ 2 ^ m → 0 ≤ V t ∧ V t < ((2 ^ m : Nat) : Int))
    (hlag : ∀ t, lo ≤ t → t ≤ 2 ^ m → V t < (t : Int) + 16)
    (hk1 : 11 ≤ k) (hk2 : k ≤ 14) (hn : Adm n) (hP : lo ≤ n * 2 ^ k)
    (hPM : n * 2 ^ k + 2 ^ k ≤ 2 ^ m) :
    V (n * 2 ^ k + 2 ^ k) ≤ ((n * 2 ^ k + 13 : Nat) : Int) := by
  have hb := leaf_below V m lo k n hV hr hlag (by omega) (by omega) hn hP hPM
  have hG := G_pred_adm n k hn (by omega)
  have sP : ∀ y, y < 2 ^ k → s2 (n * 2 ^ k + y) = s2 n + s2 y := fun y hy => s2_prefix n k y hy
  have hM4 : 2 ^ k = 4 * 2 ^ (k - 2) := by
    rw [show (4 : Nat) = 2 ^ 2 from rfl, ← Nat.pow_add, show 2 + (k - 2) = k by omega]
  have hM512 : 512 ≤ 2 ^ (k - 2) := by
    have := pow2_mono (show 9 ≤ k - 2 by omega); simpa using this
  have hsq : ∀ q, q < 2 ^ (k - 2) → s2 q ≤ 12 := fun q hq =>
    Nat.le_trans (s2_le_of_lt_pow (k - 2) q hq) (by omega)
  have hlast : s2 (2 ^ (k - 2) - 1) = k - 2 := by
    have := s2_compl (k - 2) 0 (Nat.two_pow_pos _)
    rw [Nat.sub_zero, s2_zero] at this; omega
  generalize n * 2 ^ k = P at hb hG sP hP hPM ⊢
  generalize 2 ^ (k - 2) = Q at hM4 hM512 hsq hlast
  rw [hM4] at hb sP hPM ⊢
  -- the excess over `P`
  have tr : ∀ j, j < 4 * Q → (0 ≤ V (P + j) - P →
      V (P + (j + 1)) - P = (V (P + j) - P) + s2 (V (P + j) - P).toNat + 1 - s2 j) ∧
      (V (P + j) - P < 0 → V (P + (j + 1)) - P ≤ (k : Int) - 1 - s2 j) := by
    intro j hj
    have hst := hV (P + j) (by omega)
    rw [show P + (j + 1) = P + j + 1 by omega, hst]
    unfold diagStep
    rw [sP j hj]
    have hrx := hr (P + j) (by omega) (by omega)
    have hbx := hb (P + j) (by omega) (by omega)
    generalize V (P + j) = x at hrx hbx
    constructor
    · intro hx
      have e : (x - P).toNat = x.toNat - P := by omega
      have hy := sP (x.toNat - P) (by omega)
      rw [show P + (x.toNat - P) = x.toNat by omega] at hy
      rw [e]; omega
    · intro hx
      have := step_le_G (show x.toNat ≤ P - 1 by omega)
      unfold step at this
      omega
  have cap : ∀ j, j < 4 * Q → V (P + j) - P < j := fun j hj => by
    have := hb (P + j) (by omega) (by omega); omega
  -- `j = 13, 14, 15`
  have g12 := G_val 12 14 (by decide +kernel)
  have three : ∀ j, 13 ≤ j → j ≤ 15 → V (P + j) - P ≤ 12 → V (P + (j + 1)) - P ≤ 12 := by
    intro j h1 h2 hz
    have hs : 3 ≤ s2 j := by
      rcases (show j = 13 ∨ j = 14 ∨ j = 15 by omega) with rfl | rfl | rfl
      · rw [s2_val 13 3 (by decide)]; omega
      · rw [s2_val 14 3 (by decide)]; omega
      · rw [s2_val 15 4 (by decide)]; omega
    obtain ⟨tp, tn⟩ := tr j (by omega)
    by_cases h : 0 ≤ V (P + j) - P
    · rw [tp h]
      have := step_le_G (show (V (P + j) - P).toNat ≤ 12 by omega)
      unfold step at this
      omega
    · have := tn (by omega); omega
  have z16 : V (P + 4 * 4) - P ≤ 12 := by
    have := three 15 (by omega) (by omega) (three 14 (by omega) (by omega)
      (three 13 (by omega) (by omega) (by have := cap 13 (by omega); omega)))
    simpa using this
  -- the blocks
  have inv : ∀ q, 4 ≤ q → q ≤ Q → V (P + 4 * q) - P ≤ 17 ∧
      (q = 4 ∨ 3 ≤ s2 (q - 1) → V (P + 4 * q) - P ≤ 13) := by
    intro q h4 hq
    induction q with
    | zero => omega
    | succ q ih =>
      rcases Nat.lt_or_ge q 4 with hq4 | hq4
      · have : q = 3 := by omega
        subst this
        rw [show 4 * (3 + 1) = 4 * 4 from rfl]
        exact ⟨by omega, fun _ => by omega⟩
      obtain ⟨i1, i2⟩ := ih hq4 (by omega)
      have hsq1 := s2_pos q (by omega)
      have hs12 := hsq q (by omega)
      have hblk := block_end (s2 q - 1) (by omega) (fun t => V (P + 4 * q + t) - P) (fun u hu => by
        obtain ⟨tp, tn⟩ := tr (4 * q + u) (by omega)
        have hsu : s2 (4 * q + u) = s2 q + s2 u := by
          rw [show 4 * q + u = q * 2 ^ 2 + u by rw [Nat.mul_comm]]
          exact s2_prefix q 2 u (by simp; omega)
        show (0 ≤ V (P + 4 * q + u) - P → V (P + 4 * q + (u + 1)) - P =
            V (P + 4 * q + u) - P + s2 (V (P + 4 * q + u) - P).toNat - ((s2 q - 1 : Nat) : Int) -
              s2 (0 + u)) ∧
          (V (P + 4 * q + u) - P < 0 → V (P + 4 * q + (u + 1)) - P ≤
            12 - ((s2 q - 1 : Nat) : Int) - s2 (0 + u))
        rw [show P + 4 * q + u = P + (4 * q + u) by omega,
          show P + 4 * q + (u + 1) = P + (4 * q + u + 1) by omega, Nat.zero_add]
        constructor
        · intro h; rw [tp h, hsu]; omega
        · intro h; have := tn h; rw [hsu] at this; omega)
        (by simpa using i1) (fun ha => by
          have h1 : s2 q = 1 := by omega
          have := i2 (by
            rcases Nat.lt_or_ge q 5 with h5 | h5
            · exact Or.inl (by omega)
            · exact Or.inr (s2_pow_pred3 q h5 h1))
          simpa using this)
      simp only at hblk
      rw [show P + 4 * q + 4 = P + 4 * (q + 1) by omega] at hblk
      refine ⟨hblk.1, fun h => ?_⟩
      rcases h with h | h
      · omega
      · rw [show q + 1 - 1 = q by omega] at h
        exact hblk.2 (by omega)
  have := (inv Q (by omega) (Nat.le_refl _)).2 (Or.inr (by omega))
  rw [show P + 4 * Q = P + 4 * Q by rfl] at this
  omega

/-! ## §8.2: the induction step -/

/-- **Comparison after `D = P + M/2`.** `v_D ≤ D − g`; the first crossing of `D` comes after
    `2^b − 1` clocks (`(2^b − 1)(k + 1) < g`); afterwards the excess, entering `≤ k − 2 ≤ H`,
    is dominated by the late start with a return of the floor `H` at exponent `J ≤ b`. -/
theorem mid_gen (V : Nat → Int) (m lo k n H Mx J b g : Nat)
    (hV : ∀ s, lo ≤ s → V (s + 1) = diagStep s (V s))
    (hr : ∀ t, lo ≤ t → t ≤ 2 ^ m → 0 ≤ V t ∧ V t < ((2 ^ m : Nat) : Int))
    (hk : 2 ≤ k) (hn : Adm n) (hP : lo ≤ n * 2 ^ k) (hPM : n * 2 ^ k + 2 ^ k ≤ 2 ^ m)
    (hkH : k ≤ H + 2) (hR : FwdRet 0 H Mx J) (hJb : J ≤ b) (hb : 2 ^ b ≤ 2 ^ (k - 1))
    (hMx : Mx < 2 ^ (k - 1)) (hg : g ≤ 2 ^ (k - 1)) (hgap : (2 ^ b - 1) * (k + 1) < g)
    (hD : V (n * 2 ^ k + 2 ^ (k - 1)) + g ≤ ((n * 2 ^ k + 2 ^ (k - 1) : Nat) : Int)) :
    V (n * 2 ^ k + 2 ^ k) ≤ ((n * 2 ^ k + 2 ^ (k - 1) + Mx : Nat) : Int) := by
  have hG := G_pred_adm n k hn hk
  have h2k : 2 ^ k = 2 * 2 ^ (k - 1) := by
    exact pow_half _ (by omega)
  have sP : ∀ y, y < 2 ^ k → s2 (n * 2 ^ k + y) = s2 n + s2 y := fun y hy => s2_prefix n k y hy
  have sD : ∀ x, x < 2 ^ (k - 1) → s2 (n * 2 ^ k + 2 ^ (k - 1) + x) = s2 n + 1 + s2 x := by
    intro x hx
    have e : n * 2 ^ k + 2 ^ (k - 1) + x = (2 * n + 1) * 2 ^ (k - 1) + x := by
      rw [Nat.add_mul, Nat.one_mul, Nat.mul_comm 2 n, Nat.mul_assoc, ← h2k]
    rw [e, s2_prefix (2 * n + 1) (k - 1) x hx, s2_odd]
  have sW : ∀ y, y < 2 ^ (k - 1) → s2 y ≤ k - 1 := fun y hy => s2_le_of_lt_pow (k - 1) y hy
  have hLS : ∀ i, fwdRun 1 H (2 ^ b) i H ≤ Mx := by
    intro i
    have := late_start H Mx J hR i b 0 hJb (Nat.two_pow_pos _)
    rwa [Nat.add_zero] at this
  have hj0 := Nat.two_pow_pos b
  generalize n * 2 ^ k = P at hP hPM hD hG sP sD ⊢
  rw [h2k] at hPM sP ⊢
  generalize 2 ^ (k - 1) = W at hb hMx hg hD sP sD sW hPM ⊢
  generalize 2 ^ b = j0 at hb hgap hLS hj0
  -- one step below `D`
  have below : ∀ j, j < W → V (P + W + j) < ((P + W : Nat) : Int) →
      (V (P + W + j + 1) ≤ V (P + W + j) + k - 1 ∨ V (P + W + j + 1) + 2 ≤ (P : Int) + k) ∧
        V (P + W + j + 1) ≤ ((P + W : Nat) : Int) + k - 2 := by
    intro j hj hx
    have hst := hV (P + W + j) (by omega)
    rw [hst]
    have hrx := hr (P + W + j) (by omega) (by omega)
    unfold diagStep
    rw [sD j hj]
    generalize V (P + W + j) = x at hrx hx
    rcases Nat.lt_or_ge x.toNat P with hlt | hge
    · have := step_le_G (show x.toNat ≤ P - 1 by omega)
      unfold step at this
      omega
    · have hy := sP (x.toNat - P) (by omega)
      rw [show P + (x.toNat - P) = x.toNat by omega] at hy
      have := sW (x.toNat - P) (by omega)
      omega
  -- before the first crossing
  have pre : ∀ j, j + 1 ≤ j0 → V (P + W + j) + g ≤ ((P + W : Nat) : Int) + ((j * (k + 1) : Nat) : Int) := by
    intro j
    induction j with
    | zero => intro _; simpa using hD
    | succ j ih =>
      intro hj
      have ihj := ih (by omega)
      have hmul : (j + 1) * (k + 1) = j * (k + 1) + (k + 1) := Nat.succ_mul _ _
      have hlt : j * (k + 1) ≤ (j0 - 1) * (k + 1) := Nat.mul_le_mul_right _ (by omega)
      have := below j (by omega) (by omega)
      rw [show P + W + (j + 1) = P + W + j + 1 by omega]
      have hrx := hr (P + W + j) (by omega) (by omega)
      omega
  have hlast : V (P + W + (j0 - 1)) < ((P + W : Nat) : Int) := by
    have := pre (j0 - 1) (by omega); omega
  -- after it
  have main : ∀ i, j0 + i ≤ W → ((P + W : Nat) : Int) ≤ V (P + W + (j0 + i)) →
      V (P + W + (j0 + i)) - ((P + W : Nat) : Int) ≤ (fwdRun 1 H j0 i H : Int) := by
    intro i
    induction i with
    | zero =>
      intro _ _
      have := below (j0 - 1) (by omega) hlast
      rw [show P + W + (j0 - 1) + 1 = P + W + (j0 + 0) by omega] at this
      simp only [fwdRun]
      omega
    | succ i ih =>
      intro hi hge
      have hY := hLS i
      have hadd : fwdRun 1 H j0 (i + 1) H = fstep 1 H (j0 + i) (fwdRun 1 H j0 i H) := by
        rw [fwdRun_add 1 H i j0 1]; rfl
      rw [hadd]
      have ihi := ih (by omega)
      generalize fwdRun 1 H j0 i H = Y at ihi hY
      by_cases hx : V (P + W + (j0 + i)) < ((P + W : Nat) : Int)
      · have := below (j0 + i) (by omega) hx
        rw [show P + W + (j0 + i) + 1 = P + W + (j0 + (i + 1)) by omega] at this
        unfold fstep
        omega
      · have he := ihi (by omega)
        have hst := hV (P + W + (j0 + i)) (by omega)
        rw [show P + W + (j0 + (i + 1)) = P + W + (j0 + i) + 1 by omega, hst] at hge ⊢
        have hrx := hr (P + W + (j0 + i)) (by omega) (by omega)
        have hsj := sD (j0 + i) (by omega)
        unfold diagStep at hge ⊢
        rw [hsj] at hge ⊢
        unfold fstep
        generalize V (P + W + (j0 + i)) = x at he hrx hge hx ⊢
        have hxb := sD (x.toNat - (P + W)) (by omega)
        rw [show P + W + (x.toNat - (P + W)) = x.toNat by omega] at hxb
        have := step_le_G (show x.toNat - (P + W) ≤ Y by omega)
        unfold step at this
        omega
  have hend : P + W + (j0 + (W - j0)) = P + 2 * W := by omega
  by_cases hx : ((P + W : Nat) : Int) ≤ V (P + 2 * W)
  · have h1 := main (W - j0) (by omega) (by rw [hend]; exact hx)
    rw [hend] at h1
    have := hLS (W - j0)
    omega
  · omega

/-! ## Floors for the late start -/

theorem asc_ret_gen (H c j : Nat) (hZ : ∀ i, ascRun H i < 2 ^ c) (hj : 2 * c + 1 ≤ j) :
    ascRun H (2 ^ j) = H := by
  have hLb : 2 ^ c ≤ 2 ^ j := pow2_mono (by omega)
  generalize hL : 2 ^ c = L at hZ hLb
  have claim : ∀ r, r ≤ L → ascRun H (2 ^ j - L + r) ≤ max H (L - r) := by
    intro r
    induction r with
    | zero => intro _; have := hZ (2 ^ j - L + 0); omega
    | succ r ih =>
      intro hr
      have ihr := ih (by omega)
      rw [show 2 ^ j - L + (r + 1) = (2 ^ j - L + r) + 1 by omega]
      simp only [ascRun]
      have hZr := hZ (2 ^ j - L + r)
      generalize ascRun H (2 ^ j - L + r) = Z at ihr hZr
      have hGZ := G_le_add Z c (by omega)
      have hc := s2_compl j (L - 1 - r) (by omega)
      rw [show 2 ^ j - 1 - (L - 1 - r) = 2 ^ j - L + r by omega] at hc
      have hs := s2_le_of_lt_pow c (L - 1 - r) (by omega)
      omega
  have hfin := claim L (Nat.le_refl _)
  rw [show 2 ^ j - L + L = 2 ^ j by omega, Nat.sub_self, Nat.max_eq_left (Nat.zero_le _)] at hfin
  exact Nat.le_antisymm hfin (ascRun_ge _ _)

/-- The floor 64 (round 3, §5): `Z₆₄ ≤ 2^13 + 68 < 2^14`, back at 64 from `j ≥ 29`. -/
theorem fwd64 : FwdRet 0 64 (2 ^ 14) 29 := by
  have hb := asc_piv 6 13 (by decide) (by decide)
  have h64 : (2 : Nat) ^ 6 = 64 := by decide
  rw [h64] at hb
  refine ⟨fun k _ => ?_, ?_⟩
  · rw [← ascRun_eq]; have := hb k; have : (2 : Nat) ^ 13 + 68 ≤ 2 ^ 14 := by decide
    omega
  · rw [← ascRun_eq]
    exact asc_ret_gen 64 14 29 (fun i => by
      have := hb i; have : (2 : Nat) ^ 13 + 68 < 2 ^ 14 := by decide
      omega) (by decide)

theorem lin7_le_pow (q : Nat) (hq : 6 ≤ q) : 7 * q + 15 ≤ 2 ^ q := by
  induction q with
  | zero => omega
  | succ q ih =>
    rcases Nat.lt_or_ge q 6 with h | h
    · have : q = 5 := by omega
      subst this; decide
    · have := ih h; rw [Nat.pow_succ]; omega

/-- Late-start parameters for `k ≥ 39`: floor `H ≥ k − 2`, bound `Mx ≤ M/4`, exponent `b = k − 4 − p`. -/
theorem late_params' (k : Nat) (hk : 39 ≤ k) : ∃ p Mx J, k ≤ 2 ^ p + 2 ∧ J + p + 4 ≤ k ∧ k + 1 ≤ 2 ^ p ∧
    Mx ≤ 2 ^ (k - 2) ∧ FwdRet 0 (2 ^ p) Mx J := by
  rcases Nat.lt_or_ge k 63 with h | h
  · refine ⟨6, 2 ^ 14, 29, by simp; omega, by omega, by simp; omega, pow2_mono (by omega), ?_⟩
    simpa using fwd64
  · have h1 := @Nat.lt_log2_self (k + 1)
    have h2 := Nat.log2_self_le (show k + 1 ≠ 0 by omega)
    generalize Nat.log2 (k + 1) = q at h1 h2
    have hq6 : 6 ≤ q := by
      rcases Nat.lt_or_ge q 6 with hl | hl
      · have := pow2_mono (show q + 1 ≤ 6 by omega); simp at this; omega
      · exact hl
    have := lin7_le_pow q hq6
    refine ⟨q + 1, (2 ^ (q + 1)) ^ 3, 6 * (q + 1) + 3, by omega, by omega, by omega, ?_,
      asc_fwd (q + 1) (by omega)⟩
    rw [← Nat.pow_mul]; exact pow2_mono (by omega)

/-! ## Eq. `mid` for every `k ≥ 11` -/

theorem gap_17_38 : ∀ k : Nat, k < 39 → 17 ≤ k → 511 * (k + 1) + 68 < 2 ^ (k - 3) := by decide

/-- **Eq. `mid`** (round 3, §8): `v_{P+M} ≤ P + 13` (`k ≤ 14`), `≤ P + M/2 + 68` (`15 ≤ k ≤ 38`),
    `≤ P + 3M/4` (`k ≥ 39`), by induction in steps of two from §8.1. -/
theorem mid_all (V : Nat → Int) (m lo : Nat)
    (hV : ∀ s, lo ≤ s → V (s + 1) = diagStep s (V s))
    (hr : ∀ t, lo ≤ t → t ≤ 2 ^ m → 0 ≤ V t ∧ V t < ((2 ^ m : Nat) : Int))
    (hlag : ∀ t, lo ≤ t → t ≤ 2 ^ m → V t < (t : Int) + 16) :
    ∀ k, 11 ≤ k → ∀ n, Adm n → lo ≤ n * 2 ^ k → n * 2 ^ k + 2 ^ k ≤ 2 ^ m →
      (k ≤ 14 → V (n * 2 ^ k + 2 ^ k) ≤ ((n * 2 ^ k + 13 : Nat) : Int)) ∧
      (15 ≤ k → k ≤ 38 → V (n * 2 ^ k + 2 ^ k) ≤ ((n * 2 ^ k + 2 ^ (k - 1) + 68 : Nat) : Int)) ∧
      (39 ≤ k → 4 * V (n * 2 ^ k + 2 ^ k) ≤ 4 * ((n * 2 ^ k : Nat) : Int) + 3 * ((2 ^ k : Nat) : Int)) := by
  intro k
  induction k using Nat.strongRecOn with
  | ind k ih =>
  intro hk n hn hP hPM
  by_cases hk14 : k ≤ 14
  · exact ⟨fun _ => leaf13 V m lo k n hV hr hlag hk hk14 hn hP hPM, fun h => absurd h (by omega),
      fun h => absurd h (by omega)⟩
  -- the half block `[P + M/4, D]` at exponent `k − 2`
  have h4 : 2 ^ k = 4 * 2 ^ (k - 2) := by
    rw [show (4 : Nat) = 2 ^ 2 from rfl, ← Nat.pow_add, show 2 + (k - 2) = k by omega]
  have h2 : 2 ^ (k - 1) = 2 * 2 ^ (k - 2) := by
    rw [show k - 2 = k - 1 - 1 by omega]; exact pow_half _ (by omega)
  have e1 : (4 * n + 1) * 2 ^ (k - 2) = n * 2 ^ k + 2 ^ (k - 2) := by
    rw [Nat.add_mul, Nat.one_mul, Nat.mul_comm 4 n, Nat.mul_assoc, h4]
  have IH := ih (k - 2) (by omega) (by omega) (4 * n + 1) (adm_four hn) (by rw [e1]; omega)
    (by rw [e1]; omega)
  rw [e1, show n * 2 ^ k + 2 ^ (k - 2) + 2 ^ (k - 2) = n * 2 ^ k + 2 ^ (k - 1) by omega] at IH
  obtain ⟨I1, I2, I3⟩ := IH
  have hk2 : 2 ^ (k - 2) = 2 * 2 ^ (k - 3) := by
    rw [show k - 3 = k - 2 - 1 by omega]; exact pow_half _ (by omega)
  have hp9 : (2 : Nat) ^ 9 = 512 := by decide
  by_cases hk38 : k ≤ 38
  · refine ⟨fun h => absurd h hk14, fun _ _ => ?_, fun h => absurd h (by omega)⟩
    by_cases hk16 : k ≤ 16
    · -- `k = 15, 16`: from the invariance at `k − 2 = 13, 14`
      have hD := I1 (by omega)
      have hW : 2 ^ 13 ≤ 2 ^ (k - 2) := pow2_mono (by omega)
      have hW' : 2 ^ (k - 2) ≤ 2 ^ 14 := pow2_mono (by omega)
      have h13 : (2 : Nat) ^ 13 = 8192 := by decide
      have := mid_gen V m lo k n 36 68 9 9 (2 ^ (k - 2) - 13) hV hr (by omega) hn hP hPM (by omega)
        fwd36 (Nat.le_refl _) (by rw [hp9]; omega) (by omega) (by omega)
        (by rw [hp9]; rcases (show k = 15 ∨ k = 16 by omega) with rfl | rfl <;> decide)
        (by omega)
      exact this
    · -- `17 ≤ k ≤ 38`: from `k − 2 = 15 … 36`
      have hD := I2 (by omega) (by omega)
      rw [show k - 2 - 1 = k - 3 by omega] at hD
      have hgp := gap_17_38 k (by omega) (by omega)
      have hW : 2 ^ 14 ≤ 2 ^ (k - 3) := pow2_mono (by omega)
      have h14 : (2 : Nat) ^ 14 = 16384 := by decide
      have := mid_gen V m lo k n 36 68 9 9 (2 ^ (k - 3) - 68) hV hr (by omega) hn hP hPM (by omega)
        fwd36 (Nat.le_refl _) (by rw [hp9]; omega) (by omega) (by omega)
        (by rw [hp9]; omega) (by omega)
      exact this
  · -- `k ≥ 39`
    refine ⟨fun h => absurd h hk14, fun _ h => absurd h hk38, fun _ => ?_⟩
    have hk3 : 2 ^ (k - 3) = 2 * 2 ^ (k - 4) := by
      rw [show k - 4 = k - 3 - 1 by omega]; exact pow_half _ (by omega)
    have h68 : 136 ≤ 2 ^ (k - 4) := by
      have := pow2_mono (show 8 ≤ k - 4 by omega); simp at this; omega
    have hD : V (n * 2 ^ k + 2 ^ (k - 1)) + ((2 ^ (k - 4) : Nat) : Int) ≤
        ((n * 2 ^ k + 2 ^ (k - 1) : Nat) : Int) := by
      by_cases hk40 : k ≤ 40
      · have := I2 (by omega) (by omega)
        rw [show k - 2 - 1 = k - 3 by omega] at this
        omega
      · have := I3 (by omega)
        have hk4 : 2 ^ (k - 2) = 4 * 2 ^ (k - 4) := by omega
        omega
    obtain ⟨p, Mx, J, hkH, hJ, hk1, hMx, hR⟩ := late_params' k (by omega)
    have hbp : 2 ^ (k - 4 - p) * 2 ^ p = 2 ^ (k - 4) := by
      rw [← Nat.pow_add, show k - 4 - p + p = k - 4 by omega]
    have hgap : (2 ^ (k - 4 - p) - 1) * (k + 1) < 2 ^ (k - 4) := by
      have hpos := Nat.two_pow_pos (k - 4 - p)
      have : (2 ^ (k - 4 - p) - 1) * (k + 1) ≤ (2 ^ (k - 4 - p) - 1) * 2 ^ p :=
        Nat.mul_le_mul_left _ hk1
      have : (2 ^ (k - 4 - p) - 1) * 2 ^ p < 2 ^ (k - 4 - p) * 2 ^ p := by
        apply Nat.mul_lt_mul_of_pos_right (by omega) (Nat.two_pow_pos p)
      omega
    have := mid_gen V m lo k n (2 ^ p) Mx J (k - 4 - p) (2 ^ (k - 4)) hV hr (by omega) hn hP hPM hkH hR
      (by omega) (pow2_mono (by omega)) (by omega) (by omega) hgap hD
    omega

/-! ## Lemma 5 -/

/-- The run of eq. `diag` started from `v` at clock `a`, indexed by the clock. -/
def runFrom (a : Nat) (v : Int) (t : Nat) : Int := diagRun a (t - a) v

theorem runFrom_step (a : Nat) (v : Int) (s : Nat) (hs : a ≤ s) :
    runFrom a v (s + 1) = diagStep s (runFrom a v s) := by
  unfold runFrom
  rw [show s + 1 - a = (s - a) + 1 by omega, diagRun_add, show a + (s - a) = s by omega]
  rfl

/-- The common part of Lemma 5: eq. `mid` with `P = M = B/2`. -/
theorem cap_mid (m : Nat) (v : Int) (hm : 12 ≤ m)
    (hin : ∀ j, j ≤ 2 ^ m / 2 →
      0 ≤ diagRun (2 ^ m / 2) j v ∧ diagRun (2 ^ m / 2) j v < (2 ^ m : Nat)) :
    (m ≤ 15 → diagRun (2 ^ m / 2) (2 ^ m / 2) v ≤ ((2 ^ (m - 1) + 13 : Nat) : Int)) ∧
    (16 ≤ m → m ≤ 39 →
      diagRun (2 ^ m / 2) (2 ^ m / 2) v ≤ ((2 ^ (m - 1) + 2 ^ (m - 2) + 68 : Nat) : Int)) ∧
    (40 ≤ m → 8 * diagRun (2 ^ m / 2) (2 ^ m / 2) v ≤ 7 * ((2 ^ m : Nat) : Int)) := by
  have hh : 2 ^ m = 2 * 2 ^ (m - 1) := by
    exact pow_half _ (by omega)
  have hdiv : 2 ^ m / 2 = 2 ^ (m - 1) := by omega
  rw [hdiv] at hin ⊢
  have hV := runFrom_step (2 ^ (m - 1)) v
  have hr : ∀ t, 2 ^ (m - 1) ≤ t → t ≤ 2 ^ m →
      0 ≤ runFrom (2 ^ (m - 1)) v t ∧ runFrom (2 ^ (m - 1)) v t < ((2 ^ m : Nat) : Int) :=
    fun t h1 h2 => hin (t - 2 ^ (m - 1)) (by omega)
  have hlag : ∀ t, 2 ^ (m - 1) ≤ t → t ≤ 2 ^ m → runFrom (2 ^ (m - 1)) v t < (t : Int) + 16 := by
    intro t h1 h2
    apply Int.not_le.mp
    intro hv
    rcases Nat.lt_or_ge t (2 ^ m) with ht | ht
    · obtain ⟨c, hc1, hc2, hc3, -⟩ := return_from (runFrom (2 ^ (m - 1)) v) m t
        (fun s hs => hV s (by omega))
        (fun Q => no_exception _ m t Q (fun s hs => hV s (by omega)) (Or.inr hv)) ht (by omega)
        (hr t h1 h2).2
      have := hr c (by omega) hc2
      omega
    · have := hr t h1 h2
      omega
  have := mid_all _ m (2 ^ (m - 1)) hV hr hlag (m - 1) (by omega) 1 adm_one (by omega) (by omega)
  have e : runFrom (2 ^ (m - 1)) v (1 * 2 ^ (m - 1) + 2 ^ (m - 1)) =
      diagRun (2 ^ (m - 1)) (2 ^ (m - 1)) v := by
    unfold runFrom
    rw [show 1 * 2 ^ (m - 1) + 2 ^ (m - 1) - 2 ^ (m - 1) = 2 ^ (m - 1) by omega]
  rw [e, Nat.one_mul, show m - 1 - 1 = m - 2 by omega] at this
  obtain ⟨c1, c2, c3⟩ := this
  refine ⟨fun h => c1 (by omega), fun h1 h2 => c2 (by omega) (by omega), fun h => ?_⟩
  have := c3 (by omega)
  omega

/-- **Lemma 5 (cap).** `m ≥ 12`; if `0 ≤ v_i < B` for `B/2 ≤ i ≤ B`, then `v_B ≤ 7B/8`. -/
theorem cap_of (m : Nat) (v : Int) (hm : 12 ≤ m)
    (hin : ∀ j, j ≤ 2 ^ m / 2 →
      0 ≤ diagRun (2 ^ m / 2) j v ∧ diagRun (2 ^ m / 2) j v < (2 ^ m : Nat)) :
    8 * diagRun (2 ^ m / 2) (2 ^ m / 2) v ≤ 7 * ((2 ^ m : Nat) : Int) := by
  obtain ⟨c1, c2, c3⟩ := cap_mid m v hm hin
  have hh : 2 ^ m = 2 * 2 ^ (m - 1) := by
    exact pow_half _ (by omega)
  have hh2 : 2 ^ (m - 1) = 2 * 2 ^ (m - 2) := by
    rw [show m - 2 = m - 1 - 1 by omega]; exact pow_half _ (by omega)
  rcases Nat.lt_or_ge m 16 with h | h
  · have := c1 (by omega)
    have : 2 ^ 11 ≤ 2 ^ (m - 1) := pow2_mono (by omega)
    omega
  rcases Nat.lt_or_ge m 40 with h' | h'
  · have := c2 h (by omega)
    have : 2 ^ 14 ≤ 2 ^ (m - 2) := pow2_mono (by omega)
    omega
  · exact c3 h'

/-- **Lemma 5 at `B = 4096`** (round 3, §8): `v_B ≤ 2061`. -/
theorem cap_4096 (v : Int)
    (hin : ∀ j, j ≤ 2048 → 0 ≤ diagRun 2048 j v ∧ diagRun 2048 j v < 4096) :
    diagRun 2048 2048 v ≤ 2061 := by
  have := (cap_mid 12 v (by decide) (by simpa using hin)).1 (by decide)
  simpa using this

end Cand
end DR
