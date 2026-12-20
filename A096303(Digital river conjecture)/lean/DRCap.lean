/-
  A096303 proof candidate, Lemmas 3 and 5: the forward process `asc`, the late-start estimate,
  and the parts of Lemma 5 kept from the manuscript (admissible prefixes, `G(P − 1)`, the leaf
  block below the diagonal). The cap itself is round 3, §8 (`DRMid`).
-/
import DRReturn
import DRFwd

namespace DR
namespace Cand

/-! ## Lemma 3 -/

theorem seven_le_pow (q : Nat) (hq : 6 ≤ q) : 7 * q + 11 ≤ 2 ^ q := by
  obtain ⟨j, rfl⟩ : ∃ j, q = 6 + j := ⟨q - 6, by omega⟩
  clear hq
  induction j with
  | zero => decide
  | succ j ih => rw [← Nat.add_assoc, Nat.pow_succ]; omega

/-- Parameters of Lemma 3 at `p ≥ 16`: `p' = ⌈log₂(3p)⌉` (up to the exact power). -/
theorem asc_params (p : Nat) (hp : 16 ≤ p) :
    ∃ p', 2 ≤ p' ∧ p' + 1 ≤ p ∧ 3 * p < 2 ^ p' ∧ 7 * p' + 4 ≤ 3 * p := by
  have h1 := @Nat.lt_log2_self (3 * p)
  have h2 := Nat.log2_self_le (show 3 * p ≠ 0 by omega)
  generalize Nat.log2 (3 * p) = q at h1 h2
  have hq5 : 5 ≤ q := by
    rcases Nat.lt_or_ge q 5 with h | h
    · have := Nat.pow_le_pow_right (show 0 < 2 by decide) (show q + 1 ≤ 5 by omega)
      have : (2 : Nat) ^ 5 = 32 := by decide
      omega
    · exact h
  have hqp : q + 2 < p := by
    rcases Nat.lt_or_ge q (p - 2) with h | h
    · omega
    · have := Nat.pow_le_pow_right (show 0 < 2 by decide) h
      have := lin_le_pow (p - 2) (by omega)
      omega
  refine ⟨q + 1, by omega, by omega, h1, ?_⟩
  rcases Nat.lt_or_ge q 6 with h | h
  · omega
  · have := seven_le_pow q h; omega


/-- **Lemma 3, induction step at `p ≥ 16`.** Pivot `P = 2^(3p−1)`, `J = 6p' + 2`: first
    crossing up to time `2^J`; on each `[2^j, 2^(j+1))` the excess over `P` is dominated by
    the process at floor `2^p'`, which is back at its floor by time `2^j`. -/
theorem asc_step (p p' : Nat) (hp : 16 ≤ p) (h2 : 2 ≤ p')
    (h3 : 3 * p < 2 ^ p') (h7 : 7 * p' + 4 ≤ 3 * p)
    (IH : ∀ i, ascRun (2 ^ p') i ≤ (2 ^ p') ^ 3) : ∀ i, ascRun (2 ^ p) i ≤ (2 ^ p) ^ 3 := by
  have hL : (2 ^ p') ^ 3 = 2 ^ (3 * p') := by rw [← Nat.pow_mul, Nat.mul_comm]
  have hH3 : (2 ^ p) ^ 3 = 2 ^ (3 * p) := by rw [← Nat.pow_mul, Nat.mul_comm]
  rw [hL] at IH
  rw [hH3]
  have pw := fun (a b : Nat) (h : a ≤ b) => Nat.pow_le_pow_right (show 0 < 2 by decide) h
  have pred : ∀ n, 1 ≤ n → 2 ^ n = 2 * 2 ^ (n - 1) := by
    intro n hn
    have e : n = (n - 1) + 1 := by omega
    conv => lhs; rw [e]
    rw [Nat.pow_succ]; omega
  have hP2 := pred (3 * p) (by omega)
  have hP1 : 2 ^ (3 * p - 1) = 2 * 2 ^ (3 * p - 2) := by
    rw [pred (3 * p - 1) (by omega), show 3 * p - 1 - 1 = 3 * p - 2 by omega]
  have hHle := pw p (3 * p - 2) (by omega)
  have hpos := Nat.two_pow_pos (3 * p - 2)
  have hLle := pw (3 * p') (3 * p - 2) (by omega)
  have hpp' := pw p' (3 * p') (by omega)
  have hL1 : 2 ^ (3 * p' + 1) = 2 * 2 ^ (3 * p') := by rw [Nat.pow_succ]; omega
  have hJ : 3 * p * 2 ^ (6 * p' + 2) ≤ 2 ^ (3 * p - 2) := by
    have e : 2 ^ p' * 2 ^ (6 * p' + 2) = 2 ^ (7 * p' + 2) := by
      rw [← Nat.pow_add]; congr 1; omega
    have := Nat.mul_le_mul_right (2 ^ (6 * p' + 2)) (Nat.le_of_lt h3)
    have := pw (7 * p' + 2) (3 * p - 2) (by omega)
    omega
  -- first crossing: increments ≤ 3p below 2^(3p)
  have first : ∀ i, 2 ^ p + 3 * p * i < 2 ^ (3 * p) → ascRun (2 ^ p) i ≤ 2 ^ p + 3 * p * i := by
    intro i
    induction i with
    | zero => intro _; simp [ascRun]
    | succ i ih =>
      intro h
      have e : 3 * p * (i + 1) = 3 * p * i + 3 * p := Nat.mul_succ _ _
      have hz := ih (by omega)
      have hG := G_le_add (ascRun (2 ^ p) i) (3 * p) (by omega)
      simp only [ascRun]
      omega
  -- the small process is back at its floor at every time 2^j, j ≥ 6p' + 2
  have ret : ∀ j, 6 * p' + 2 ≤ j → ascRun (2 ^ p') (2 ^ j) ≤ 2 ^ p' := by
    intro j hj
    have hLj := pw (3 * p') j (by omega)
    have key : ∀ m, m ≤ 2 ^ (3 * p') →
        ascRun (2 ^ p') (2 ^ j - 2 ^ (3 * p') + m) ≤ max (2 ^ p') (2 ^ (3 * p') - m) := by
      intro m
      induction m with
      | zero => intro _; have := IH (2 ^ j - 2 ^ (3 * p')); simp only [Nat.add_zero]; omega
      | succ m ih =>
        intro hm
        have hX := ih (by omega)
        rw [show 2 ^ j - 2 ^ (3 * p') + (m + 1) = (2 ^ j - 2 ^ (3 * p') + m) + 1 by omega]
        simp only [ascRun]
        have hw := s2_le_of_lt_pow (3 * p') (2 ^ (3 * p') - 1 - m) (by omega)
        have hc := s2_compl j (2 ^ (3 * p') - 1 - m) (by omega)
        rw [show 2 ^ j - 1 - (2 ^ (3 * p') - 1 - m) = 2 ^ j - 2 ^ (3 * p') + m by omega] at hc
        generalize ascRun (2 ^ p') (2 ^ j - 2 ^ (3 * p') + m) = X at hX ⊢
        have hG := G_le_add X (3 * p' + 1) (by omega)
        omega
    have := key (2 ^ (3 * p')) (Nat.le_refl _)
    rw [show 2 ^ j - 2 ^ (3 * p') + 2 ^ (3 * p') = 2 ^ j by omega] at this
    omega
  -- inside [2^j, 2^(j+1)): the excess over P = 2^(3p−1) is dominated by the small process
  have interval : ∀ j, 6 * p' + 2 ≤ j → ascRun (2 ^ p) (2 ^ j) ≤ 2 ^ (3 * p - 1) + 2 ^ p' →
      ∀ t, t ≤ 2 ^ j → ascRun (2 ^ p) (2 ^ j + t) ≤ 2 ^ (3 * p - 1) + ascRun (2 ^ p') t := by
    intro j hj h0 t
    induction t with
    | zero => intro _; exact h0
    | succ t ih =>
      intro ht
      have hZ := ih (by omega)
      have hX := IH t
      rw [← Nat.add_assoc]
      simp only [ascRun]
      rw [s2_add_pow j t (by omega)]
      generalize ascRun (2 ^ p) (2 ^ j + t) = Z at hZ ⊢
      generalize ascRun (2 ^ p') t = X at hZ hX ⊢
      have hGZ : G Z ≤ G (1 * 2 ^ (3 * p - 1) + X) := G_mono (by omega)
      rw [pivot 1 (3 * p - 1) X (Nat.le_refl 1) (by omega), Nat.one_mul, s2_pow] at hGZ
      have hGP := G_pow_sub_one (3 * p - 1)
      omega
  have dbl : ∀ e, ascRun (2 ^ p) (2 ^ (6 * p' + 2 + e)) ≤ 2 ^ (3 * p - 1) + 2 ^ p' := by
    intro e
    induction e with
    | zero => have := first (2 ^ (6 * p' + 2)) (by omega); simp only [Nat.add_zero]; omega
    | succ e ih =>
      have hj : 2 ^ (6 * p' + 2 + (e + 1)) = 2 ^ (6 * p' + 2 + e) + 2 ^ (6 * p' + 2 + e) := by
        rw [← Nat.add_assoc, Nat.pow_succ]; omega
      rw [hj]
      have := interval _ (by omega) ih _ (Nat.le_refl _)
      have := ret (6 * p' + 2 + e) (by omega)
      omega
  intro i
  by_cases hi : i ≤ 2 ^ (6 * p' + 2)
  · have hm := Nat.mul_le_mul_left (3 * p) hi
    have := first i (by omega)
    omega
  · have hi0 : i ≠ 0 := by intro h; rw [h] at hi; exact hi (Nat.zero_le _)
    have h1 := Nat.log2_self_le hi0
    have h2 := @Nat.lt_log2_self i
    generalize Nat.log2 i = j at h1 h2
    have hj2 : 2 ^ (j + 1) = 2 * 2 ^ j := by rw [Nat.pow_succ]; omega
    have hjJ : 6 * p' + 2 ≤ j := by
      rcases Nat.lt_or_ge j (6 * p' + 2) with h | h
      · have := pw (j + 1) (6 * p' + 2) (by omega); omega
      · exact h
    have h0 := dbl (j - (6 * p' + 2))
    rw [show 6 * p' + 2 + (j - (6 * p' + 2)) = j by omega] at h0
    have := interval j hjJ h0 (i - 2 ^ j) (by omega)
    rw [show 2 ^ j + (i - 2 ^ j) = i by omega] at this
    have := IH (i - 2 ^ j)
    omega

/-- **Lemma 3.** `H = 2^p`, `p ≥ 2` ⇒ `Z_i ≤ H³` for all `i`: strong induction on `p`;
    the cases `p ≤ 15` are round 3, §5 (`asc_low`, `asc_mid`). -/
theorem asc (p : Nat) (hp : 2 ≤ p) : ∀ i, ascRun (2 ^ p) i ≤ (2 ^ p) ^ 3 := by
  induction p using Nat.strongRecOn with
  | ind p ih =>
    by_cases h : p ≤ 15
    · by_cases h5 : p ≤ 5
      · exact asc_low p hp h5
      · exact asc_mid p (by omega) h
    · obtain ⟨p', h2, hpp, h3, h7⟩ := asc_params p (by omega)
      exact asc_step p p' (by omega) h2 h3 h7 (ih p' (by omega) h2)

/-! ## Lemma 5: admissible prefixes and `G(P − 1)` -/

/-- Admissible prefixes: odd, no two consecutive zeros in binary (every truncation `n / 2^l`
    has at most one trailing zero). -/
def Adm (n : Nat) : Prop :=
  n % 2 = 1 ∧ ∀ l, 0 < n / 2 ^ l → n / 2 ^ l % 2 = 1 ∨ n / 2 ^ l / 2 % 2 = 1

theorem adm_one : Adm 1 := by
  refine ⟨rfl, fun l hl => ?_⟩
  cases l with
  | zero => left; rfl
  | succ l =>
    exfalso
    have h2 : 2 ≤ 2 ^ (l + 1) := by rw [Nat.pow_succ]; have := Nat.two_pow_pos l; omega
    have : 1 / 2 ^ (l + 1) = 0 := Nat.div_eq_of_lt (by omega)
    omega

theorem adm_four {n : Nat} (h : Adm n) : Adm (4 * n + 1) := by
  refine ⟨by omega, fun l hl => ?_⟩
  match l with
  | 0 => left; simp only [Nat.pow_zero, Nat.div_one]; omega
  | 1 => right; simp only [Nat.pow_one]; have := h.1; omega
  | l + 2 =>
    have e : (4 * n + 1) / 2 ^ (l + 2) = n / 2 ^ l := by
      rw [Nat.pow_add, show (2 : Nat) ^ 2 = 4 from rfl, Nat.mul_comm (2 ^ l) 4,
        ← Nat.div_div_eq_div_mul, show (4 * n + 1) / 4 = n by omega]
    rw [e] at hl ⊢
    exact h.2 l hl

theorem s2_pred_le (h : Nat) (hh : 0 < h) (hodd : h % 2 = 1 ∨ h / 2 % 2 = 1) :
    s2 (h - 1) ≤ s2 h := by
  by_cases he : h % 2 = 1
  · obtain ⟨q, rfl⟩ : ∃ q, h = 2 * q + 1 := ⟨h / 2, by omega⟩
    rw [show 2 * q + 1 - 1 = 2 * q by omega, s2_even, s2_odd]; omega
  · obtain ⟨q, rfl⟩ : ∃ q, h = 2 * (2 * q + 1) := ⟨h / 4, by omega⟩
    rw [show 2 * (2 * q + 1) - 1 = 2 * (2 * q) + 1 by omega, s2_odd, s2_even, s2_even, s2_odd]
    exact Nat.le_refl _

/-- Subtracting `d < 2^l` from an admissible `n` adds at most `l` to the digit sum. -/
theorem s2_sub_adm (n d l : Nat) (hn : Adm n) (hd : d ≤ n) (hl : d < 2 ^ l) :
    s2 (n - d) ≤ s2 n + l := by
  have hprop := hn.2 l
  have hdm := Nat.div_add_mod n (2 ^ l)
  have hr := Nat.mod_lt n (Nat.two_pow_pos l)
  generalize n / 2 ^ l = h at hdm hprop
  generalize n % 2 ^ l = r at hdm hr
  rw [Nat.mul_comm] at hdm
  subst hdm
  rw [s2_prefix h l r hr]
  by_cases hrd : d ≤ r
  · rw [show h * 2 ^ l + r - d = h * 2 ^ l + (r - d) by omega, s2_prefix h l _ (by omega)]
    have := s2_le_of_lt_pow l (r - d) (by omega)
    omega
  · obtain ⟨h', rfl⟩ : ∃ h', h = h' + 1 := ⟨h - 1, by
      rcases Nat.eq_zero_or_pos h with h0 | h0
      · subst h0; simp at hd; omega
      · omega⟩
    rw [Nat.succ_mul, show h' * 2 ^ l + 2 ^ l + r - d = h' * 2 ^ l + (2 ^ l + r - d) by omega,
      s2_prefix h' l _ (by omega)]
    have h1 := s2_le_of_lt_pow l (2 ^ l + r - d) (by omega)
    have h2 := s2_pred_le (h' + 1) (by omega) (hprop (by omega))
    simp only [Nat.add_sub_cancel] at h2
    omega

/-- **`G(P − 1)`** for `P = n·2^k`, `n` admissible: `G(P − 1) ≤ P − 1 + s(n) − 1 + k`. -/
theorem G_pred_adm (n k : Nat) (hn : Adm n) (hk : 2 ≤ k) :
    G (n * 2 ^ k - 1) + 2 ≤ n * 2 ^ k + s2 n + k := by
  have h4 : 4 ≤ 2 ^ k := by
    have := Nat.pow_le_pow_right (show 0 < 2 by decide) hk; simpa using this
  have hn1 : 1 ≤ n := by have := hn.1; omega
  suffices hs : ∀ u, u ≤ n * 2 ^ k - 1 → step u + 2 ≤ n * 2 ^ k + s2 n + k by
    have := G_le (M := n * 2 ^ k + s2 n + k - 2) (x := n * 2 ^ k - 1)
      (fun u hu => by have := hs u hu; omega)
    have : 1 ≤ n * 2 ^ k := Nat.mul_pos hn1 (Nat.two_pow_pos k)
    have := hs 0 (by omega)
    omega
  intro u hu
  have hdm := Nat.div_add_mod u (2 ^ k)
  have hy := Nat.mod_lt u (Nat.two_pow_pos k)
  generalize u / 2 ^ k = q at hdm
  generalize u % 2 ^ k = y at hdm hy
  rw [Nat.mul_comm] at hdm
  subst hdm
  unfold step
  rw [s2_prefix q k y hy]
  have hsy := s2_le_of_lt_pow k y hy
  have hq : q + 1 ≤ n := by
    rcases Nat.lt_or_ge q n with h | h
    · omega
    · have := Nat.mul_le_mul_right (2 ^ k) h
      have := Nat.mul_le_mul_right (2 ^ k) hn1
      omega
  obtain ⟨e, rfl⟩ : ∃ e, n = q + 1 + e := ⟨n - (q + 1), by omega⟩
  have hsplit : (q + 1 + e) * 2 ^ k = q * 2 ^ k + 2 ^ k + e * 2 ^ k := by
    rw [Nat.add_mul, Nat.succ_mul]
  rw [hsplit] at hu ⊢
  rcases Nat.eq_zero_or_pos e with he | he
  · subst he
    have : s2 (q + 1 + 0) = s2 q + 1 := by
      have := hn.1
      obtain ⟨t, ht⟩ : ∃ t, q = 2 * t := ⟨q / 2, by omega⟩
      subst ht; rw [Nat.add_zero, s2_odd, s2_even]
    omega
  · have hsq := s2_sub_adm (q + 1 + e) (e + 1) (e + 1) hn (by omega) Nat.lt_two_pow_self
    rw [show q + 1 + e - (e + 1) = q by omega] at hsq
    have := Nat.mul_le_mul_left e h4
    omega

/-! ## Lemma 5: the leaves `k = 16, 17` -/

theorem pow_mul128 (k : Nat) (hk : 7 ≤ k) : 2 ^ k = 128 * 2 ^ (k - 7) := by
  rw [show (128 : Nat) = 2 ^ 7 from rfl, ← Nat.pow_add, show 7 + (k - 7) = k by omega]

theorem s2_block (n k y : Nat) (hy : y < 2 ^ k) : s2 (n * 2 ^ k + y) = s2 n + s2 y :=
  s2_prefix n k y hy

/-- In a leaf block `[P, P + M)` (`M = 2^k`, `k = 16, 17`, `n` admissible) the run stays strictly
    below the diagonal: otherwise Lemma 4 from that time forces an upper exit. The only obstruction,
    an escape time before the start, is ruled out by `v_e < e + 16` and `G(P − 1)`. -/
theorem leaf_below (V : Nat → Int) (m lo k n : Nat)
    (hV : ∀ s, lo ≤ s → V (s + 1) = diagStep s (V s))
    (hr : ∀ t, lo ≤ t → t ≤ 2 ^ m → 0 ≤ V t ∧ V t < ((2 ^ m : Nat) : Int))
    (hlag : ∀ t, lo ≤ t → t ≤ 2 ^ m → V t < (t : Int) + 16)
    (hk1 : 7 ≤ k) (hk2 : k ≤ 17) (hn : Adm n) (hP : lo ≤ n * 2 ^ k) (hPM : n * 2 ^ k + 2 ^ k ≤ 2 ^ m) :
    ∀ i, n * 2 ^ k ≤ i → i < n * 2 ^ k + 2 ^ k → V i < i := by
  intro i hi1 hi2
  have hp128 := pow_mul128 k hk1
  have hP128 : n * 2 ^ k = 128 * (n * 2 ^ (k - 7)) := by rw [hp128, Nat.mul_left_comm]
  have hG := G_pred_adm n k hn (by omega)
  have hn1 : 1 ≤ n := by have := hn.1; omega
  have hPpos : 2 ^ k ≤ n * 2 ^ k := by have := Nat.mul_le_mul_right (2 ^ k) hn1; omega
  apply Int.not_le.mp
  intro hvi
  have hexc : NoExc V m i := by
    intro Q ha h63 hH hrr
    have hDP : n * 2 ^ k ≤ Q * 128 := by
      rw [hP128]; generalize n * 2 ^ (k - 7) = N at *; omega
    apply no_exception_gen V m lo i Q hV (by omega) (Or.inl (by omega)) ?_ ha h63 hH hrr
    intro e he1 he2 he3 he4 hout hl1 hl2
    have hDM : Q * 128 + 128 ≤ n * 2 ^ k + 2 ^ k := by
      have e1 : n * 2 ^ k + 2 ^ k = 128 * (n * 2 ^ (k - 7) + 2 ^ (k - 7)) := by
        rw [hP128, hp128, Nat.mul_add]
      have e2 : i < 128 * (n * 2 ^ (k - 7) + 2 ^ (k - 7)) := by rw [← e1]; exact hi2
      generalize n * 2 ^ (k - 7) + 2 ^ (k - 7) = N at e1 e2
      omega
    have hre := hr e he1 (by omega)
    have hle := hlag e he1 (by omega)
    have hst := hV e he1
    have hse : s2 n ≤ s2 e := by
      have := s2_block n k (e - n * 2 ^ k) (by omega)
      rw [show n * 2 ^ k + (e - n * 2 ^ k) = e by omega] at this
      omega
    rcases hout with hout | hout
    · unfold diagStep at hst
      rcases Nat.lt_or_ge (V e).toNat (n * 2 ^ k) with hlt | hge
      · have := step_le_G (show (V e).toNat ≤ n * 2 ^ k - 1 by omega)
        unfold step at this
        omega
      · have hb := s2_block n k ((V e).toNat - n * 2 ^ k) (by omega)
        rw [show n * 2 ^ k + ((V e).toNat - n * 2 ^ k) = (V e).toNat by omega] at hb
        have := s2_le_of_lt_pow k ((V e).toNat - n * 2 ^ k) (by omega)
        omega
    · omega
  obtain ⟨c, hc1, hc2, hc3, -⟩ := return_from V m i (fun s hs => hV s (by omega)) hexc (by omega)
    hvi (hr i (by omega) (by omega)).2
  have := hr c (by omega) hc2
  omega

/-! ## Late starts -/

/-- **Late starts.** With a return of Lemma 3's process at exponent `J`, eq. `diag` written as
    `F(v) + 1 − s(j)` with clock `j ≥ 2^b`, `b ≥ J`, restarted from the floor `H`, stays below
    the bound `M` over any number of blocks: the second half of each block is the shifted process,
    which is back at `H` at the block end. -/
theorem late_start (H M J : Nat) (hR : FwdRet 0 H M J) :
    ∀ n b t0, J ≤ b → t0 < 2 ^ b → fwdRun 1 H (2 ^ b + t0) n H ≤ M := by
  have hall := hR.all
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
  intro b t0 hb ht0
  have hret : fwdRun 0 H 0 (2 ^ b) H = H := (hR.up b hb).2
  have inblock : ∀ l, fwdRun 0 H t0 l H ≤ fwdRun 0 H 0 (t0 + l) H := by
    intro l
    rw [fwdRun_add 0 H t0 0 l H, Nat.zero_add]
    exact fwdRun_mono H (Int.le_refl 0) l t0 (fwdRun_ge 0 H t0 0 H (Nat.le_refl H))
  by_cases hn : t0 + n ≤ 2 ^ b
  · rw [fwdRun_shift 1 H b n t0 H hn, show (1 : Int) - 1 = 0 from rfl]
    have h1 := inblock n
    have h2 := hall (t0 + n)
    rw [ascRun_eq] at h2
    omega
  · obtain ⟨n', rfl⟩ : ∃ n', n = (2 ^ b - t0) + n' := ⟨n - (2 ^ b - t0), by omega⟩
    rw [fwdRun_add, fwdRun_shift 1 H b (2 ^ b - t0) t0 H (by omega), show (1 : Int) - 1 = 0 from rfl]
    have h1 : fwdRun 0 H t0 (2 ^ b - t0) H = H := by
      apply Nat.le_antisymm
      · have := inblock (2 ^ b - t0)
        rw [show t0 + (2 ^ b - t0) = 2 ^ b by omega, hret] at this
        exact this
      · exact fwdRun_ge 0 H _ _ H (Nat.le_refl _)
    rw [h1, show 2 ^ b + t0 + (2 ^ b - t0) = 2 ^ (b + 1) + 0 by rw [Nat.pow_succ]; omega]
    exact ih n' (by omega) (b + 1) 0 (by omega) (Nat.two_pow_pos _)

theorem ascRun_ge (H : Nat) : ∀ i, H ≤ ascRun H i
  | 0 => Nat.le_refl H
  | i + 1 => by simp only [ascRun]; omega

/-- Lemma 3's process returns to its floor at `2^b` for `b ≥ 6p + 3`: over the last `H³` clocks
    `s(i) ≥ b − 3p`, so each step lowers it by at least two until the floor. -/
theorem asc_ret (p b : Nat) (hp : 2 ≤ p) (hb : 6 * p + 3 ≤ b) : ascRun (2 ^ p) (2 ^ b) = 2 ^ p := by
  have hA := asc p hp
  have hL : (2 ^ p) ^ 3 = 2 ^ (3 * p) := by rw [← Nat.pow_mul, Nat.mul_comm]
  rw [hL] at hA
  have hLb : 2 ^ (3 * p) ≤ 2 ^ b := Nat.pow_le_pow_right (by decide) (by omega)
  have hL1 : 2 ^ (3 * p + 1) = 2 * 2 ^ (3 * p) := by rw [Nat.pow_succ]; omega
  generalize hLd : 2 ^ (3 * p) = L at hA hLb hL1
  have claim : ∀ r, r ≤ L → ascRun (2 ^ p) (2 ^ b - L + r) ≤ max (2 ^ p) (L - r) := by
    intro r
    induction r with
    | zero => intro _; have := hA (2 ^ b - L + 0); omega
    | succ r ih =>
      intro hr
      have ihr := ih (by omega)
      rw [show 2 ^ b - L + (r + 1) = (2 ^ b - L + r) + 1 by omega]
      simp only [ascRun]
      have hZ := hA (2 ^ b - L + r)
      generalize ascRun (2 ^ p) (2 ^ b - L + r) = Z at ihr hZ
      have hG := G_le_add Z (3 * p + 1) (by omega)
      have hc := s2_compl b (L - 1 - r) (by omega)
      rw [show 2 ^ b - 1 - (L - 1 - r) = 2 ^ b - L + r by omega] at hc
      have hs := s2_le_of_lt_pow (3 * p) (L - 1 - r) (by omega)
      omega
  have hfin := claim L (Nat.le_refl _)
  rw [show 2 ^ b - L + L = 2 ^ b by omega, Nat.sub_self, Nat.max_eq_left (Nat.zero_le _)] at hfin
  exact Nat.le_antisymm hfin (ascRun_ge _ _)

theorem asc_fwd (p : Nat) (hp : 2 ≤ p) : FwdRet 0 (2 ^ p) ((2 ^ p) ^ 3) (6 * p + 3) := by
  refine ⟨fun k _ => ?_, ?_⟩
  · rw [← ascRun_eq]; exact asc p hp k
  · rw [← ascRun_eq]; exact asc_ret p _ hp (Nat.le_refl _)

end Cand
end DR
