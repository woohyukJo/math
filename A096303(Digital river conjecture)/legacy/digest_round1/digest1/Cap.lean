/-
  Digest 1 — Lemma 5 (cap): `m ≥ 32`, `0 ≤ v_i < B` on `[B/2, B]` ⇒ `v_B ≤ 7B/8`.
  Completely sorry-free proof following Section 3 of `A096303_candidate.tex`.
-/
import Return
import Late

namespace DR
namespace Cand

/-! ## Binary numbers with no consecutive zeroes -/

/-- `NoZZ n`: `n` has no two consecutive zero bits in its binary expansion (for `n ≥ 1`). -/
def NoZZ (n : Nat) : Prop := ∀ j, 2 * 2 ^ j ≤ n → (n / 2 ^ j) % 4 ≠ 0

theorem noZZ_one : NoZZ 1 := fun j hj => by
  have := Nat.two_pow_pos j; omega

theorem noZZ_four_mul_add_one {n : Nat} (hn1 : n % 2 = 1) (hn : NoZZ n) : NoZZ (4 * n + 1) := by
  intro j hj
  match j with
  | 0 => simp
  | 1 => simp; omega
  | j + 2 =>
    have e : 2 ^ (j + 2) = 4 * 2 ^ j := by rw [Nat.pow_add]; omega
    rw [e, ← Nat.div_div_eq_div_mul, show (4 * n + 1) / 4 = n by omega]
    exact hn j (by omega)

/-- Key digit-sum inequality for `NoZZ`: for odd `n` with no consecutive zeroes and `2 ≤ d ≤ n`,
    `s₂(n - d) ≤ s₂(n) + ⌈log₂(d + 1)⌉`. -/
theorem s2_sub_noZZ (n d l : Nat) (hn1 : n % 2 = 1) (hnz : NoZZ n)
    (hd : 2 ≤ d) (hdn : d ≤ n) (hl : d + 1 ≤ 2 ^ l) :
    s2 (n - d) ≤ s2 n + l := by
  -- Write n = P * 2^l + r with r < 2^l, d <= 2^l - 1
  -- Case 1: d <= r -> n - d = P * 2^l + (r - d), s2(r-d) <= l <= s2(r) + l!
  -- Case 2: d > r -> n - d = (P - 1) * 2^l + (2^l + r - d), need s2(P-1) <= s2(P)!!
  have hLpos := Nat.two_pow_pos l
  have hdiv : n = (n / 2 ^ l) * 2 ^ l + n % 2 ^ l := by
    have := Nat.div_add_mod n (2 ^ l); rw [Nat.mul_comm] at this; omega
  have hrmod : n % 2 ^ l < 2 ^ l := Nat.mod_lt _ hLpos
  have hdiv' : n = (n / 2 ^ l) * 2 ^ l + n % 2 ^ l := hdiv
  by_cases hcase : d ≤ n % 2 ^ l
  · have e : n - d = (n / 2 ^ l) * 2 ^ l + (n % 2 ^ l - d) := by
      have : (n / 2 ^ l) * 2 ^ l + n % 2 ^ l = n := hdiv'.symm
      generalize (n / 2 ^ l) * 2 ^ l = Q at this ⊢; omega
    rw [e, s2_prefix _ l _ (by omega)]
    have hsn : s2 n = s2 (n / 2 ^ l) + s2 (n % 2 ^ l) := by
      conv => lhs; rw [hdiv]
      exact s2_prefix _ l _ hrmod
    have := s2_le_of_lt_pow l (n % 2 ^ l - d) (by omega)
    omega
  · have hPpos : 1 ≤ n / 2 ^ l := by
      rcases Nat.eq_zero_or_pos (n / 2 ^ l) with h0 | h1
      · rw [h0, Nat.zero_mul, Nat.zero_add] at hdiv; omega
      · exact h1
    have hsub_lt : 2 ^ l + n % 2 ^ l - d < 2 ^ l := by omega
    have e : n - d = (n / 2 ^ l - 1) * 2 ^ l + (2 ^ l + n % 2 ^ l - d) := by
      have hge : 2 ^ l ≤ (n / 2 ^ l) * 2 ^ l := Nat.le_mul_of_pos_left _ hPpos
      rw [Nat.sub_mul, Nat.one_mul]; omega
    rw [e, s2_prefix _ l _ hsub_lt]
    have hsn : s2 n = s2 (n / 2 ^ l) + s2 (n % 2 ^ l) := by
      conv => lhs; rw [hdiv]
      exact s2_prefix _ l _ hrmod
    have hlo := s2_le_of_lt_pow l (2 ^ l + n % 2 ^ l - d) hsub_lt
    -- Show s2 (P - 1) <= s2 P because P has at most one trailing zero!
    have hP_nz : ∀ k, 2 * 2 ^ k ≤ n / 2 ^ l → ((n / 2 ^ l) / 2 ^ k) % 4 ≠ 0 := by
      intro k hk
      rw [Nat.div_div_eq_div_mul, ← Nat.pow_add]
      apply hnz (l + k)
      have := Nat.mul_le_mul_right (2 ^ l) hk
      rw [Nat.mul_assoc, ← Nat.pow_add, Nat.add_comm k l] at this
      have := Nat.div_mul_le_self n (2 ^ l)
      omega
    have hPsub : s2 (n / 2 ^ l - 1) ≤ s2 (n / 2 ^ l) := by
      have hP0 := hP_nz 0
      simp only [Nat.pow_zero, Nat.mul_one, Nat.div_one] at hP0
      generalize n / 2 ^ l = P at hPpos hP0
      by_cases hodd : P % 2 = 1
      · have e' : P = 2 * (P / 2) + 1 := by omega
        have e'' : P - 1 = 2 * (P / 2) := by omega
        rw [e'', s2_even]; conv => rhs; rw [e']
        rw [s2_odd]; omega
      · have hP2 : 2 ≤ P := by omega
        have hmod4 := hP0 hP2
        have e' : P = 2 * (2 * (P / 4) + 1) := by omega
        have e'' : P - 1 = 2 * (2 * (P / 4)) + 1 := by omega
        rw [e'', s2_odd, s2_even]; conv => rhs; rw [e']
        rw [s2_even, s2_odd]; omega
    omega

/-- **Lemma 5, boundary `G(P - 1)` formula.**
    For `P = n * 2^k` with `k ≥ 16`, `n` odd and `NoZZ n`:
    `G(P - 1) = P - 1 + s₂(n) - 1 + k`. -/
theorem G_pred_noZZ (n k : Nat) (hk : 16 ≤ k) (hn1 : n % 2 = 1) (hnz : NoZZ n) :
    G (n * 2 ^ k - 1) = n * 2 ^ k - 1 + s2 n - 1 + k := by
  have hMpos : 1 ≤ 2 ^ k := Nat.two_pow_pos k
  have hn_pos : 1 ≤ n := by omega
  have hPpos : 1 ≤ n * 2 ^ k := Nat.mul_le_mul hn_pos hMpos
  have hsn_pos : 1 ≤ s2 n := by
    have := s2_eq n; rw [hn1] at this; omega
  have hend : step (n * 2 ^ k - 1) = n * 2 ^ k - 1 + s2 n - 1 + k := by
    unfold step
    have e : n * 2 ^ k - 1 = (n - 1) * 2 ^ k + (2 ^ k - 1) := by
      have hge : 2 ^ k ≤ n * 2 ^ k := Nat.le_mul_of_pos_left _ hn_pos
      rw [Nat.sub_mul, Nat.one_mul]; omega
    rw [e, s2_prefix (n - 1) k (2 ^ k - 1) (by omega)]
    have hs1 : s2 (n - 1) + 1 = s2 n := by
      have : n - 1 = 2 * (n / 2) := by omega
      rw [this, s2_even]; conv => rhs; rw [show n = 2 * (n / 2) + 1 by omega]
      rw [s2_odd]
    have hs2 : s2 (2 ^ k - 1) = k := by
      have := s2_compl k 0 hMpos; rw [Nat.sub_zero, s2_zero, Nat.add_zero] at this; exact this
    have : 1 ≤ n * 2 ^ k := hPpos
    rw [← e]; omega
  apply Nat.le_antisymm _ (hend ▸ step_le_G (Nat.le_refl _))
  apply G_le; intro u hu
  have hdiv := Nat.div_add_mod u (2 ^ k)
  let q := u / 2 ^ k
  let r := u % 2 ^ k
  have hr : r < 2 ^ k := Nat.mod_lt u hMpos
  have heu : u = q * 2 ^ k + r := by rw [Nat.mul_comm] at hdiv; exact hdiv.symm
  have hqlt : q < n := by
    rcases Nat.lt_or_ge q n with h | h
    · exact h
    · have := Nat.mul_le_mul_right (2 ^ k) h; omega
  have hq_le : q * 2 ^ k ≤ u := by rw [heu]; omega
  have hP_pos' : 1 ≤ n * 2 ^ k := hPpos
  have hq_le_n1 : q * 2 ^ k ≤ (n - 1) * 2 ^ k := Nat.mul_le_mul_right (2 ^ k) (by omega)
  have hn_split : (n - 1) * 2 ^ k + 2 ^ k = n * 2 ^ k := by
    calc (n - 1) * 2 ^ k + 2 ^ k = (n - 1 + 1) * 2 ^ k := (Nat.succ_mul ..).symm
      _ = n * 2 ^ k := by rw [Nat.sub_add_cancel hn_pos]
  have hge' : 2 ^ k ≤ n * 2 ^ k := Nat.le_mul_of_pos_left _ hn_pos
  let d := n - q
  have hdn : 1 ≤ d ∧ d ≤ n := ⟨Nat.sub_pos_of_lt hqlt, Nat.sub_le n q⟩
  have hsr : s2 r ≤ k := s2_le_of_lt_pow k r hr
  unfold step; rw [heu, s2_prefix q k r hr]
  by_cases hd1 : d = 1
  · have hq1 : q = n - 1 := by omega
    rw [hq1]
    have hs1 : s2 (n - 1) + 1 = s2 n := by
      have : n - 1 = 2 * (n / 2) := by omega
      rw [this, s2_even]; conv => rhs; rw [show n = 2 * (n / 2) + 1 by omega]
      rw [s2_odd]
    have hmul : (n - 1) * 2 ^ k + 2 ^ k = n * 2 ^ k := by
      rw [← Nat.succ_mul]; congr 1; omega
    omega
  · have hd2 : 2 ≤ d := by omega
    have hq_sub : q * 2 ^ k + d * 2 ^ k = n * 2 ^ k := by
      rw [← Nat.add_mul, show q + d = n by omega]
    have hl_ex : ∃ l, d + 1 ≤ 2 ^ l ∧ l + 1 ≤ (d - 1) * 2 ^ k := by
      let l := Nat.log2 d + 1
      have h1 : d < 2 ^ l := @Nat.lt_log2_self d
      have h2 := Nat.log2_self_le (show d ≠ 0 by omega)
      refine ⟨l, h1, ?_⟩
      have hld : l ≤ d := by
        have hlt := lt_two_pow' (Nat.log2 d)
        rcases Nat.lt_or_ge d 3 with h | h
        · have hd2' : d = 2 := by omega
          have hlog1 : Nat.log2 2 = 1 := by
            have := @Nat.lt_log2_self 2
            have := Nat.log2_self_le (show (2 : Nat) ≠ 0 by decide)
            rcases Nat.lt_or_ge (Nat.log2 2) 1 with a | a
            · have := pow2_mono (show Nat.log2 2 + 1 ≤ 1 by omega); simp at this; omega
            · rcases Nat.lt_or_ge 1 (Nat.log2 2) with b | b
              · have := pow2_mono (show 2 ≤ Nat.log2 2 by omega); simp at this; omega
              · omega
          change Nat.log2 d + 1 ≤ d; rw [hd2', hlog1]; exact Nat.le_refl 2
        · have : Nat.log2 d < d := Nat.lt_of_lt_of_le hlt h2
          omega
      have := Nat.mul_le_mul_left (d - 1) (pow2_mono hk)
      have : (2 : Nat) ^ 16 = 65536 := by decide
      omega
    obtain ⟨l, hdl, hbound⟩ := hl_ex
    have hsnd : s2 q ≤ s2 n + l := by
      have : q = n - d := by omega
      rw [this]; exact s2_sub_noZZ n d l hn1 hnz hd2 hdn.2 hdl
    have hq_dist : (d - 1) * 2 ^ k + 2 ^ k = (n - q) * 2 ^ k := by
      rw [← Nat.succ_mul]; congr 1; omega
    have hmul : q * 2 ^ k + (n - q) * 2 ^ k = n * 2 ^ k := by
      rw [← Nat.add_mul, show q + (n - q) = n by omega]
    omega

/-! ## Helper: `v_i < i + 16` from Lemma 4 when `0 ≤ v_i < B` on `[B/2, B]` -/

theorem cap_margin_lt (m : Nat) (v : Int) (hm : 32 ≤ m)
    (hin : ∀ j, j ≤ 2 ^ m / 2 →
      0 ≤ diagRun (2 ^ m / 2) j v ∧ diagRun (2 ^ m / 2) j v < (2 ^ m : Nat)) :
    ∀ j, j ≤ 2 ^ m / 2 → diagRun (2 ^ m / 2) j v < ((2 ^ m / 2 + j : Nat) : Int) + 16 := by
  intro j hj
  by_cases h : diagRun (2 ^ m / 2) j v < ((2 ^ m / 2 + j : Nat) : Int) + 16
  · exact h
  · exfalso
    have hge : ((2 ^ m / 2 + j : Nat) : Int) + 16 ≤ diagRun (2 ^ m / 2) j v := by omega
    have h1 := return_of_margin m (2 ^ m / 2 + j) (diagRun (2 ^ m / 2) j v)
      (by have := pow2_pred (show 1 ≤ m by omega); have := hin j hj; omega)
      (by omega) (hin j hj).2 (Or.inr hge)
    obtain ⟨n, hn, hex, -⟩ := h1
    have := (hin (j + n) (by have := pow2_pred (show 1 ≤ m by omega); omega)).2
    rw [diagRun_add] at this; omega

/-! ## Helper: `s2 (n * M + r) = s2 n + s2 r` and `G (n * M + z)` pivot -/

theorem cap_step_bound (n k j : Nat) (hj : j < 2 ^ k) (v : Int) (hv0 : 0 ≤ v)
    (hvhi : v < ((n * 2 ^ k + 2 ^ k : Nat) : Int)) (hk : 16 ≤ k) (hn1 : n % 2 = 1) (hnz : NoZZ n) :
    diagStep (n * 2 ^ k + j) v - ((n * 2 ^ k : Nat) : Int) ≤
      (if v < ((n * 2 ^ k : Nat) : Int) then (k : Int) - 1
       else max ((k : Int) - 1) (1 + (G (v - ((n * 2 ^ k : Nat) : Int)).toNat : Int))) - (s2 j : Int) := by
  have hP := G_pred_noZZ n k hk hn1 hnz
  have hM := Nat.two_pow_pos k
  have hn_pos : 1 ≤ n := by omega
  have hsj := s2_prefix n k j hj
  unfold diagStep
  rw [hsj]
  by_cases hlow : v < ((n * 2 ^ k : Nat) : Int)
  · have hG := step_le_G (show v.toNat ≤ n * 2 ^ k - 1 by omega)
    have hsn_pos : 1 ≤ s2 n := by have := s2_eq n; rw [hn1] at this; omega
    unfold step at hG; rw [hP] at hG
    rw [if_pos hlow]; omega
  · have hz_lt : (v - ((n * 2 ^ k : Nat) : Int)).toNat < 2 ^ k := by omega
    have hv_eq : v.toNat = n * 2 ^ k + (v - ((n * 2 ^ k : Nat) : Int)).toNat := by omega
    have hsP : s2 (n * 2 ^ k) = s2 n := by simpa [s2_zero] using s2_prefix n k 0 hM
    have hG := step_le_G (Nat.le_refl v.toNat)
    have hp := pivot n k (v - ((n * 2 ^ k : Nat) : Int)).toNat hn_pos hz_lt
    have hsn_pos : 1 ≤ s2 n := by have := s2_eq n; rw [hn1] at this; omega
    have hPpos : 1 ≤ n * 2 ^ k := Nat.mul_le_mul hn_pos hM
    unfold step at hG
    rw [hsP, hP] at hp; rw [← hv_eq] at hp
    rw [if_neg hlow]; omega

/-! ## Base cases `k = 16, 17` -/

theorem cap_small (m n k : Nat) (hm : 32 ≤ m) (hk : k = 16 ∨ k = 17) (hn1 : n % 2 = 1) (hnz : NoZZ n)
    (hlo : 2 ^ m / 2 ≤ n * 2 ^ k) (hhi : n * 2 ^ k + 2 ^ k ≤ 2 ^ m)
    (V : Nat → Int) (hV : ∀ t, 2 ^ m / 2 ≤ t → t < 2 ^ m → V (t + 1) = diagStep t (V t))
    (hin : ∀ t, 2 ^ m / 2 ≤ t → t ≤ 2 ^ m → 0 ≤ V t ∧ V t < ((2 ^ m : Nat) : Int))
    (hlt16 : ∀ t, 2 ^ m / 2 ≤ t → t ≤ 2 ^ m → V t < (t : Int) + 16) :
    4 * (V (n * 2 ^ k + 2 ^ k) - ((n * 2 ^ k : Nat) : Int)) ≤ 3 * ((2 ^ k : Nat) : Int) := by
  have hk16 : 16 ≤ k := by omega
  have hM := Nat.two_pow_pos k
  have hB2 := pow2_pred (show 1 ≤ m by omega)
  have hP := G_pred_noZZ n k hk16 hn1 hnz
  -- Step 1: prove `V t < t` for all `n * 2^k ≤ t < n * 2^k + 2^k`
  have hstrict : ∀ t, n * 2 ^ k ≤ t → t < n * 2 ^ k + 2 ^ k → V t < (t : Int) := by
    intro a ha1 ha2
    suffices hno : (a : Int) ≤ V a → False by
      by_cases h : V a < (a : Int)
      · exact h
      · exact False.elim (hno (by omega))
    intro hge'
    -- `V` obeys `escape` for every exception `(Q, 6)` with `a ≤ Q*128 + 63`
    have hesc : ∀ Q, a ≤ Q * 128 + 63 → Q * 128 + 63 < 2 ^ m →
        V (Q * 128 + 63) = ((Q * 128 + 64 : Nat) : Int) → EscapeAt V a Q := by
      intro Q haQ hQ_hi h63
      -- Check `P + 64 ≤ Q*128 + 64 ≤ P + M - 64` (since `128 ∣ P` and `128 ∣ M`)
      have h128M : 128 ∣ 2 ^ k := by
        refine ⟨2 ^ (k - 7), ?_⟩
        rw [show (128 : Nat) = 2 ^ 7 from rfl, ← Nat.pow_add, show 7 + (k - 7) = k by omega]
      obtain ⟨qM, hqM⟩ := h128M
      have hP128 : n * 2 ^ k = (n * qM) * 128 := by rw [hqM]; rw [Nat.mul_assoc, Nat.mul_comm qM]
      have hC_lo : n * 2 ^ k ≤ Q * 128 := by omega
      -- Run `chain 7` directly from `Q*128 + 63` back to `Q*128 + 56 ≥ P ≥ B/2`
      -- (if `Q*128 + 56 ≥ a`, `a ≤ e` holds automatically; if `Q*128 + 56 < a`, then
      --  `a < P + M` forces `Q*128 + 128 ≤ P + M` so `e < a` still has `V e < D` → `V(e+1) ≤ D + k`!)
      have hsh : ∀ l y, l < 128 → y < 128 →
          diagStep (Q * 128 + l) ((Q * 128 + y : Nat) : Int) = ((Q * 128 : Nat) : Int) + diagStep l y :=
        fun l y hl hy => by simpa [show (2 : Nat) ^ (6 + 1) = 128 from rfl] using diagStep_shift Q 6 l y hl hy
      have chain : ∀ j, j ≤ 7 →
          (∃ e, Q * 128 + 63 - j ≤ e ∧ e ≤ Q * 128 + 62 ∧
            (V e < ((Q * 128 : Nat) : Int) ∨ ((Q * 128 + 128 : Nat) : Int) ≤ V e) ∧
            ((Q * 128 + 60 : Nat) : Int) ≤ V (e + 1) ∧ V (e + 1) ≤ ((Q * 128 + 69 : Nat) : Int)) ∨
          V (Q * 128 + 63 - j) - ((Q * 128 : Nat) : Int) ∈ predSet (63 - j) := by
        intro j; induction j with
        | zero =>
          intro _; right; simp only [Nat.sub_zero]
          rw [h63, show ((Q * 128 + 64 : Nat) : Int) - ((Q * 128 : Nat) : Int) = 64 by omega]; decide
        | succ j ih =>
          intro hj
          rcases ih (by omega) with ⟨e, h1, h2, h3, h4, h5⟩ | hin'
          · exact Or.inl ⟨e, by omega, h2, h3, h4, h5⟩
          · have hstep := hV (Q * 128 + 63 - (j + 1)) (by omega) (by omega)
            rw [show Q * 128 + 63 - (j + 1) + 1 = Q * 128 + 63 - j by omega] at hstep
            by_cases hin2 : ((Q * 128 : Nat) : Int) ≤ V (Q * 128 + 63 - (j + 1)) ∧
                V (Q * 128 + 63 - (j + 1)) < ((Q * 128 + 128 : Nat) : Int)
            · right
              obtain ⟨y, hy1, hy2⟩ : ∃ y : Nat, V (Q * 128 + 63 - (j + 1)) = ((Q * 128 + y : Nat) : Int) ∧
                  y < 128 := ⟨(V (Q * 128 + 63 - (j + 1)) - ((Q * 128 : Nat) : Int)).toNat, by omega, by omega⟩
              rw [hy1, show Q * 128 + 63 - (j + 1) = Q * 128 + (62 - j) by omega,
                  hsh (62 - j) y (by omega) hy2] at hstep
              rw [hstep, show ((Q * 128 : Nat) : Int) + diagStep (62 - j) y - ((Q * 128 : Nat) : Int) =
                diagStep (62 - j) y by omega] at hin'
              have hinv := (inv_table (62 - j) y (by omega) (by omega) hy2).1
              rw [show 62 - j + 1 = 63 - j by omega] at hinv
              rw [hy1, show 63 - (j + 1) = 62 - j by omega,
                  show ((Q * 128 + y : Nat) : Int) - ((Q * 128 : Nat) : Int) = (y : Int) by omega]
              exact hinv hin'
            · left; have hr := predSet_range (63 - j) _ (by omega) (by omega) hin'
              refine ⟨Q * 128 + 63 - (j + 1), Nat.le_refl _, by omega, by omega, ?_⟩
              rw [show Q * 128 + 63 - (j + 1) + 1 = Q * 128 + 63 - j by omega]; omega
      rcases chain 7 (Nat.le_refl _) with ⟨e, h1, h2, h3, h4, h5⟩ | hin'
      · -- Check `e ≥ a`! If `e < a`, `V e` is in `[0, B)`, `< e + 16 < D + 128`, so `V e < D`,
        -- giving `V (e+1) ≤ D + k < D + 60`, contradiction!
        have hea : a ≤ e := by
          rcases Nat.lt_or_ge e a with hlt | hge_e
          · exfalso
            have he_lt_D : V e < ((Q * 128 : Nat) : Int) := by
              have := hlt16 e (by omega) (by omega)
              omega
            have he_pos : 0 ≤ V e := (hin e (by omega) (by omega)).1
            have hstep := hV e (by omega) (by omega)
            have hC_hi : Q * 128 + 128 ≤ n * 2 ^ k + 2 ^ k := by
              have hP2 : n * 2 ^ k + 2 ^ k = (n * qM + qM) * 128 := by
                rw [hP128, hqM, Nat.add_mul, Nat.mul_comm 128 qM]
              have : Q * 128 < (n * qM + qM) * 128 := by omega
              have := Nat.lt_of_mul_lt_mul_right this
              have hle_mul : (Q + 1) * 128 ≤ (n * qM + qM) * 128 := Nat.mul_le_mul_right 128 (by omega)
              rw [Nat.succ_mul] at hle_mul; omega
            have hse : s2 n ≤ s2 e := by
              have he_eq : e = n * 2 ^ k + (e - n * 2 ^ k) := by omega
              rw [he_eq, s2_prefix n k _ (by omega)]; omega
            have hve1 : V (e + 1) ≤ ((Q * 128 : Nat) : Int) + k := by
              rw [hstep]; unfold diagStep
              by_cases hPside : V e < ((n * 2 ^ k : Nat) : Int)
              · have hG := step_le_G (show (V e).toNat ≤ n * 2 ^ k - 1 by omega)
                have hsn_pos : 1 ≤ s2 n := by have := s2_eq n; rw [hn1] at this; omega
                unfold step at hG; rw [hP] at hG; omega
              · have hr_lt : (V e).toNat - n * 2 ^ k < 2 ^ k := by omega
                have hve_eq : (V e).toNat = n * 2 ^ k + ((V e).toNat - n * 2 ^ k) := by omega
                have hsp := s2_prefix n k ((V e).toNat - n * 2 ^ k) hr_lt
                have hsb := s2_le_of_lt_pow k ((V e).toNat - n * 2 ^ k) hr_lt
                rw [hve_eq, hsp]; omega
            omega
          · exact hge_e
        exact ⟨e, hea, by omega, h2, h3, h4, h5⟩
      · simp [predSet] at hin'
    -- Wait: `hV` only holds for `t < 2^m`, whereas `return_no_checkpoint` asks for all `s ≥ a`.
    -- Define `W s := if s ≤ 2^m then V s else diagRun (2^m) (s - 2^m) (V (2^m))`!
    let W : Nat → Int := fun s => if s ≤ 2 ^ m then V s else diagRun (2 ^ m) (s - 2 ^ m) (V (2 ^ m))
    have hWs : ∀ s, a ≤ s → W (s + 1) = diagStep s (W s) := fun s hs => by
      by_cases h1 : s < 2 ^ m
      · show (if s + 1 ≤ 2 ^ m then V (s + 1) else _) = diagStep s (if s ≤ 2 ^ m then V s else _)
        rw [if_pos (by omega), if_pos (by omega)]; exact hV s (by omega) h1
      · by_cases h2 : s = 2 ^ m
        · subst h2
          change (if 2 ^ m + 1 ≤ 2 ^ m then V (2 ^ m + 1) else diagRun (2 ^ m) (2 ^ m + 1 - 2 ^ m) (V (2 ^ m))) =
            diagStep (2 ^ m) (if 2 ^ m ≤ 2 ^ m then V (2 ^ m) else diagRun (2 ^ m) (2 ^ m - 2 ^ m) (V (2 ^ m)))
          rw [if_neg (by omega), if_pos (Nat.le_refl _), show 2 ^ m + 1 - 2 ^ m = 1 by omega]; rfl
        · show (if s + 1 ≤ 2 ^ m then _ else diagRun (2 ^ m) (s + 1 - 2 ^ m) (V (2 ^ m))) =
            diagStep s (if s ≤ 2 ^ m then _ else diagRun (2 ^ m) (s - 2 ^ m) (V (2 ^ m)))
          rw [if_neg (by omega), if_neg (by omega), show s + 1 - 2 ^ m = (s - 2 ^ m) + 1 by omega,
              diagRun_add, show 2 ^ m + (s - 2 ^ m) = s by omega]; rfl
    have hWeq : ∀ s, s ≤ 2 ^ m → W s = V s := fun s hs => by simp only [W, if_pos hs]
    have hescW : ∀ Q, a ≤ Q * 128 + 63 → Q * 128 + 63 < 2 ^ m →
        W (Q * 128 + 63) = ((Q * 128 + 64 : Nat) : Int) → EscapeAt W a Q := by
      intro Q haQ hQB h63
      rw [hWeq _ (by omega)] at h63
      obtain ⟨e, he1, he2, he3, he4, he5, he6⟩ := hesc Q haQ hQB h63
      exact ⟨e, he1, he2, he3, by rwa [hWeq e (by omega)], by rwa [hWeq (e + 1) (by omega)],
        by rwa [hWeq (e + 1) (by omega)]⟩
    have := hWeq a (by omega)
    exact return_no_checkpoint W m a hWs hescW (by omega) (by rw [this]; exact hge')
      (by rw [this]; exact (hin a (by omega) (by omega)).2)
      (fun c _ hc => by rw [hWeq c hc]; exact (hin c (by omega) hc).2)
  -- Step 2: cap induction `V (P + j) - P ≤ capGo G k M j 0 (-1)` for all `j ≤ M`
  have hcap : ∀ j, j ≤ 2 ^ k →
      V (n * 2 ^ k + j) - ((n * 2 ^ k : Nat) : Int) ≤ capGo G k (2 ^ k) j 0 (-1) := by
    have key : ∀ j t, j + t ≤ 2 ^ k →
        V (n * 2 ^ k + j) - ((n * 2 ^ k : Nat) : Int) ≤
          capGo G k (2 ^ k) j 0 (-1) →
        V (n * 2 ^ k + j + t) - ((n * 2 ^ k : Nat) : Int) ≤
          capGo G k (2 ^ k) (j + t) 0 (-1) := by
      intro j t; induction t generalizing j with
      | zero => intro _ h; exact h
      | succ t ih =>
        intro hjt hle
        rw [show j + (t + 1) = (j + 1) + t by omega, show n * 2 ^ k + j + (t + 1) = n * 2 ^ k + (j + 1) + t by omega]
        apply ih (j + 1) (by omega)
        have hstep_eq : capGo G k (2 ^ k) (j + 1) 0 (-1) =
            capStep G k (2 ^ k) j (capGo G k (2 ^ k) j 0 (-1)) := by
          have gen : ∀ m s z, capGo G k (2 ^ k) (m + 1) s z =
              capStep G k (2 ^ k) (s + m) (capGo G k (2 ^ k) m s z) := by
            intro m; induction m with
            | zero => intro s z; simp [capGo]
            | succ m ihm =>
              intro s z
              have e := ihm (s + 1) (capStep G k (2 ^ k) s z)
              rw [show s + 1 + m = s + (m + 1) by omega] at e
              exact e
          simpa using gen j 0 (-1)
        rw [hstep_eq]
        have hsj := hstrict (n * 2 ^ k + j) (by omega) (by omega)
        have hcb := cap_step_bound n k j (by omega) (V (n * 2 ^ k + j))
          (hin _ (by omega) (by omega)).1 (by omega) hk16 hn1 hnz
        have hVstep := hV (n * 2 ^ k + j) (by omega) (by omega)
        rw [← hVstep] at hcb
        have hmono : (if V (n * 2 ^ k + j) < ((n * 2 ^ k : Nat) : Int) then (k : Int) - 1
            else max ((k : Int) - 1) (1 + (G (V (n * 2 ^ k + j) - ((n * 2 ^ k : Nat) : Int)).toNat : Int))) ≤
          (if capGo G k (2 ^ k) j 0 (-1) < 0 then (k : Int) - 1
           else max ((k : Int) - 1) (1 + (G (capGo G k (2 ^ k) j 0 (-1)).toNat : Int))) := by
          split <;> split
          · omega
          · omega
          · omega
          · have := G_mono (show (V (n * 2 ^ k + j) - ((n * 2 ^ k : Nat) : Int)).toNat ≤
              (capGo G k (2 ^ k) j 0 (-1)).toNat by omega)
            omega
        unfold capStep; dsimp only
        rw [show n * 2 ^ k + (j + 1) = n * 2 ^ k + j + 1 by omega]
        split
        · omega
        · have hsj1 := hstrict (n * 2 ^ k + j + 1) (by omega) (by omega)
          omega
    intro j hj
    have h0 : V (n * 2 ^ k + 0) - ((n * 2 ^ k : Nat) : Int) ≤ capGo G k (2 ^ k) 0 0 (-1) := by
      have := hstrict (n * 2 ^ k) (Nat.le_refl _) (by omega)
      simp only [capGo, Nat.add_zero]; omega
    simpa using key 0 j (by omega) h0
  have hleaf : CapLeaf k := by rcases hk with rfl | rfl; exact cap_16; exact cap_17
  have := hcap (2 ^ k) (Nat.le_refl _)
  unfold CapLeaf at hleaf
  omega

/-! ## Inductive step `k ≥ 18` and Lemma 5 (`cap`) -/

theorem cap_mid_aux (m : Nat) (hm : 32 ≤ m)
    (V : Nat → Int) (hV : ∀ t, 2 ^ m / 2 ≤ t → t < 2 ^ m → V (t + 1) = diagStep t (V t))
    (hin : ∀ t, 2 ^ m / 2 ≤ t → t ≤ 2 ^ m → 0 ≤ V t ∧ V t < ((2 ^ m : Nat) : Int))
    (hlt16 : ∀ t, 2 ^ m / 2 ≤ t → t ≤ 2 ^ m → V t < (t : Int) + 16) :
    ∀ k, 16 ≤ k → ∀ n, n % 2 = 1 → NoZZ n →
      2 ^ m / 2 ≤ n * 2 ^ k → n * 2 ^ k + 2 ^ k ≤ 2 ^ m →
      4 * (V (n * 2 ^ k + 2 ^ k) - ((n * 2 ^ k : Nat) : Int)) ≤ 3 * ((2 ^ k : Nat) : Int) := by
  intro k; induction k using Nat.strongRecOn with
  | ind k ih =>
  intro hk16 n hn1 hnz hlo hhi
  by_cases h17 : k ≤ 17
  · exact cap_small m n k hm (by omega) hn1 hnz hlo hhi V hV hin hlt16
  · -- k ≥ 18: put M = 2^k, P = n*M, D = P + M/2 = (4n+1)*2^(k-2) + 2^(k-2)
    have hk18 : 18 ≤ k := by omega
    have hM2 : 2 ^ k = 2 * 2 ^ (k - 1) := pow2_pred (by omega)
    have hM4 : 2 ^ (k - 1) = 2 * 2 ^ (k - 2) := by
      rw [pow2_pred (show 1 ≤ k - 1 by omega), show k - 1 - 1 = k - 2 by omega]
    have hM_eq : 2 ^ k = 4 * 2 ^ (k - 2) := by omega
    have hP_sub : (4 * n + 1) * 2 ^ (k - 2) = n * 2 ^ k + 2 ^ (k - 2) := by
      rw [Nat.add_mul, Nat.one_mul, Nat.mul_comm 4 n, Nat.mul_assoc, hM_eq]
    have hD_eq : (4 * n + 1) * 2 ^ (k - 2) + 2 ^ (k - 2) = n * 2 ^ k + 2 ^ (k - 1) := by omega
    have hih := ih (k - 2) (by omega) (by omega) (4 * n + 1) (by omega)
      (noZZ_four_mul_add_one hn1 hnz) (by omega) (by omega)
    have hvD : V (n * 2 ^ k + 2 ^ (k - 1)) ≤ ((n * 2 ^ k + 2 ^ (k - 1) : Nat) : Int) - ((2 ^ (k - 4) : Nat) : Int) := by
      have h1 : 2 ^ (k - 2) = 2 * 2 ^ (k - 3) := by
        rw [pow2_pred (show 1 ≤ k - 2 by omega), show k - 2 - 1 = k - 3 by omega]
      have h2 : 2 ^ (k - 3) = 2 * 2 ^ (k - 4) := by
        rw [pow2_pred (show 1 ≤ k - 3 by omega), show k - 3 - 1 = k - 4 by omega]
      rw [hD_eq] at hih; rw [hP_sub] at hih; omega
    -- Step 2: while `V (D + t) < D`, `V (D + j) ≤ max (P + k) (V D) + (k + 1) * j < D` for `(k+1)*j < 2^(k-4)`
    have hbelow_D : ∀ j, j ≤ 2 ^ (k - 1) → (k + 1) * j < 2 ^ (k - 4) →
        V (n * 2 ^ k + 2 ^ (k - 1) + j) ≤ max ((n * 2 ^ k + k : Nat) : Int) (V (n * 2 ^ k + 2 ^ (k - 1))) + ((k + 1) * j : Nat) ∧
        V (n * 2 ^ k + 2 ^ (k - 1) + j) < ((n * 2 ^ k + 2 ^ (k - 1) : Nat) : Int) := by
      have hk_lt_half : k < 2 ^ (k - 1) := by
        have := lt_two_pow' (k - 2)
        have := Nat.two_pow_pos (k - 2)
        omega
      intro j; induction j with
      | zero => intro _ _; simp only [Nat.add_zero, Nat.mul_zero]; exact ⟨by omega, by omega⟩
      | succ j ihj =>
        intro hj hkj
        have hk1m : (k + 1) * (j + 1) = (k + 1) * j + (k + 1) := Nat.mul_succ _ _
        obtain ⟨hprev, hltD⟩ := ihj (by omega) (by omega)
        have hs := hV (n * 2 ^ k + 2 ^ (k - 1) + j) (by omega) (by omega)
        have hpos := (hin (n * 2 ^ k + 2 ^ (k - 1) + j) (by omega) (by omega)).1
        have hse : s2 n ≤ s2 (n * 2 ^ k + 2 ^ (k - 1) + j) := by
          rw [Nat.add_assoc, s2_prefix n k (2 ^ (k - 1) + j) (by omega)]; omega
        have hbound : V (n * 2 ^ k + 2 ^ (k - 1) + j + 1) ≤
            max ((n * 2 ^ k + k : Nat) : Int) (V (n * 2 ^ k + 2 ^ (k - 1) + j) + ((k + 1 : Nat) : Int)) := by
          rw [hs]; unfold diagStep
          by_cases hbelow : V (n * 2 ^ k + 2 ^ (k - 1) + j) < ((n * 2 ^ k : Nat) : Int)
          · have hG := step_le_G (show (V (n * 2 ^ k + 2 ^ (k - 1) + j)).toNat ≤ n * 2 ^ k - 1 by omega)
            have hP := G_pred_noZZ n k hk16 hn1 hnz
            have hsn_pos : 1 ≤ s2 n := by have := s2_eq n; rw [hn1] at this; omega
            have hPpos : 1 ≤ n * 2 ^ k := Nat.mul_pos (show 0 < n by omega) (Nat.two_pow_pos k)
            unfold step at hG; rw [hP] at hG; omega
          · have hr_lt : (V (n * 2 ^ k + 2 ^ (k - 1) + j)).toNat - n * 2 ^ k < 2 ^ k := by omega
            have hve : (V (n * 2 ^ k + 2 ^ (k - 1) + j)).toNat =
                n * 2 ^ k + ((V (n * 2 ^ k + 2 ^ (k - 1) + j)).toNat - n * 2 ^ k) := by omega
            have hs_v : s2 (V (n * 2 ^ k + 2 ^ (k - 1) + j)).toNat ≤ s2 n + k := by
              rw [hve, s2_prefix n k _ hr_lt]
              have := s2_le_of_lt_pow k _ hr_lt; omega
            omega
        rw [show n * 2 ^ k + 2 ^ (k - 1) + (j + 1) = n * 2 ^ k + 2 ^ (k - 1) + j + 1 by omega]
        have hstep_le : max ((n * 2 ^ k + k : Nat) : Int) (V (n * 2 ^ k + 2 ^ (k - 1) + j) + ((k + 1 : Nat) : Int)) ≤
            max ((n * 2 ^ k + k : Nat) : Int) (V (n * 2 ^ k + 2 ^ (k - 1))) + ((k + 1) * (j + 1) : Nat) := by
          omega
        exact ⟨Int.le_trans hbound hstep_le, by
          have := Int.le_trans hbound hstep_le
          have hP_lt : ((n * 2 ^ k + k : Nat) : Int) + ((k + 1) * (j + 1) : Nat) < ((n * 2 ^ k + 2 ^ (k - 1) : Nat) : Int) := by
            have : 2 ^ (k - 4) + k < 2 ^ (k - 1) := by
              have h1 := pow2_pred (show 1 ≤ k - 1 by omega)
              have h2 : 2 ^ (k - 2) = 2 * 2 ^ (k - 3) := by rw [pow2_pred (show 1 ≤ k - 2 by omega), show k - 2 - 1 = k - 3 by omega]
              have h3 : 2 ^ (k - 3) = 2 * 2 ^ (k - 4) := by rw [pow2_pred (show 1 ≤ k - 3 by omega), show k - 3 - 1 = k - 4 by omega]
              have := lt_two_pow' (k - 4)
              have := Nat.two_pow_pos (k - 4)
              omega
            omega
          omega⟩
    -- Step 3: late-start bound with `p = ⌈log₂(k+2)⌉`, `H = 2^p`, `2^(3p) ≤ 2^(k-2) = M/4`
    have hD_pow : 2 ^ (k - 1) ≤ n * 2 ^ k + 2 ^ (k - 1) := by omega
    have hstep_excess : ∀ j, j < 2 ^ (k - 1) →
        ((n * 2 ^ k + 2 ^ (k - 1) : Nat) : Int) ≤ V (n * 2 ^ k + 2 ^ (k - 1) + j) →
        V (n * 2 ^ k + 2 ^ (k - 1) + j) < ((n * 2 ^ k + 2 ^ k : Nat) : Int) →
        V (n * 2 ^ k + 2 ^ (k - 1) + j + 1) - ((n * 2 ^ k + 2 ^ (k - 1) : Nat) : Int) ≤
          (G (V (n * 2 ^ k + 2 ^ (k - 1) + j) - ((n * 2 ^ k + 2 ^ (k - 1) : Nat) : Int)).toNat : Int) + 1 - (s2 j : Int) := by
      intro j hj hlo' hhi'
      have hs := hV (n * 2 ^ k + 2 ^ (k - 1) + j) (by omega) (by omega)
      have hst : s2 (n * 2 ^ k + 2 ^ (k - 1) + j) = s2 n + 1 + s2 j := by
        rw [Nat.add_assoc, s2_prefix n k _ (by omega), s2_add_pow (k - 1) j hj]; omega
      generalize hveq : V (n * 2 ^ k + 2 ^ (k - 1) + j) = v at hlo' hhi' ⊢
      let x : Nat := (v - ((n * 2 ^ k + 2 ^ (k - 1) : Nat) : Int)).toNat
      have hv_eq : v.toNat = n * 2 ^ k + (2 ^ (k - 1) + x) := by omega
      have hx_lt : x < 2 ^ (k - 1) := by omega
      have hsv : s2 v.toNat = s2 n + 1 + s2 x := by
        rw [hv_eq, s2_prefix n k _ (by omega), s2_add_pow (k - 1) x hx_lt]; omega
      have hG : x + s2 x ≤ G x := by
        have := step_le_G (Nat.le_refl x); unfold step at this; exact this
      change _ ≤ (G x : Int) + 1 - (s2 j : Int)
      rw [hs, hveq]; unfold diagStep; rw [hsv, hst]; omega
    -- Choose `p = log2 (k + 1) + 1 = ⌈log₂(k + 2)⌉`
    let p := Nat.log2 (k + 1) + 1
    have hp_ge5 : 5 ≤ p := by
      have := @Nat.lt_log2_self (k + 1)
      have := Nat.log2_self_le (show k + 1 ≠ 0 by omega)
      rcases Nat.lt_or_ge (Nat.log2 (k + 1)) 4 with h | h
      · have := pow2_mono (show Nat.log2 (k + 1) + 1 ≤ 4 by omega)
        have : (2 : Nat) ^ 4 = 16 := by decide
        omega
      · omega
    have hH_gt : k + 1 < 2 ^ p := @Nat.lt_log2_self (k + 1)
    have h3p_le : 3 * p ≤ k - 2 := by
      have hlog := Nat.log2_self_le (show k + 1 ≠ 0 by omega)
      have hp_eq : p = Nat.log2 (k + 1) + 1 := rfl
      generalize Nat.log2 (k + 1) = q at hp_ge5 hlog hp_eq
      have hq4 : 4 ≤ q := by omega
      rcases Nat.lt_or_ge q 5 with h | h
      · have hq : q = 4 := by omega
        rw [hq] at hp_eq; omega
      · rcases Nat.lt_or_ge q 6 with h' | h'
        · have hq : q = 5 := by omega
          rw [hq] at hlog hp_eq
          have h32 : (2 : Nat) ^ 5 = 32 := by decide
          omega
        · have := lin_le_pow_from 3 6 6 (by decide) (by decide) q h'; omega
    have hj0_le : ∃ j0, j0 = k - 4 - p ∧ 2 ^ j0 ≤ 2 ^ (k - 4) / (k + 1) ∧
        (if p = 5 then 9 ≤ j0 else if p ≤ 15 then 21 ≤ j0 else 6 * p + 3 ≤ j0) := by
      let j0 := k - 4 - p
      refine ⟨j0, rfl, ?_, ?_⟩
      · have hkp : k + 1 ≤ 2 ^ p := Nat.le_of_lt hH_gt
        have hmul : (k + 1) * 2 ^ j0 ≤ 2 ^ p * 2 ^ j0 := Nat.mul_le_mul_right _ hkp
        rw [← Nat.pow_add, show p + j0 = k - 4 by omega] at hmul
        exact (Nat.le_div_iff_mul_le (by omega)).mpr (by rw [Nat.mul_comm]; exact hmul)
      · have hlog := Nat.log2_self_le (show k + 1 ≠ 0 by omega)
        have hlt := @Nat.lt_log2_self (k + 1)
        by_cases h5 : p = 5
        · simp only [if_pos h5]; omega
        · by_cases h15 : p ≤ 15
          · simp only [if_neg h5, if_pos h15]
            have := lin_le_pow_from 1 27 5 (by decide) (by decide) (p - 1) (by omega)
            have : (2 : Nat) ^ (p - 1) ≤ k + 1 := hlog
            omega
          · simp only [if_neg h5, if_neg h15]
            have hq15 : 15 ≤ Nat.log2 (k + 1) := by omega
            have := lin_le_pow_from 7 15 15 (by decide) (by decide) (Nat.log2 (k + 1)) hq15
            omega
    obtain ⟨j0, hj0_eq, hj0_div, hj0_need⟩ := hj0_le
    -- Apply `late_start_bound` starting from the first `t` with `V (D + t) ≥ D` (if any)!
    have hfin : V (n * 2 ^ k + 2 ^ k) - ((n * 2 ^ k + 2 ^ (k - 1) : Nat) : Int) ≤ ((2 ^ p) ^ 3 : Nat) := by
      let Y : Nat → Nat := fun s => (V (n * 2 ^ k + 2 ^ (k - 1) + s) - ((n * 2 ^ k + 2 ^ (k - 1) : Nat) : Int)).toNat
      have hY_step : ∀ r u, u < 2 ^ r → 2 ^ r + u < 2 ^ (k - 1) → Y (2 ^ r + u) ≤ (2 ^ p) ^ 3 →
          Y (2 ^ r + u + 1) ≤ max (2 ^ p) (G (Y (2 ^ r + u)) - s2 u) := by
        intro r u hur hs hYs
        have hs2_dy : s2 (2 ^ r + u) = 1 + s2 u := s2_add_pow r u hur
        have h3p : (2 ^ p) ^ 3 ≤ 2 ^ (k - 2) := by
          rw [← Nat.pow_mul, Nat.mul_comm]; exact pow2_mono h3p_le
        by_cases hpos : ((n * 2 ^ k + 2 ^ (k - 1) : Nat) : Int) ≤ V (n * 2 ^ k + 2 ^ (k - 1) + (2 ^ r + u))
        · have hhi_s : V (n * 2 ^ k + 2 ^ (k - 1) + (2 ^ r + u)) < ((n * 2 ^ k + 2 ^ k : Nat) : Int) := by
            have : (V (n * 2 ^ k + 2 ^ (k - 1) + (2 ^ r + u)) - ((n * 2 ^ k + 2 ^ (k - 1) : Nat) : Int)).toNat ≤ (2 ^ p) ^ 3 := hYs
            have : 2 ^ (k - 2) < 2 ^ (k - 1) := by
              have := Nat.two_pow_pos (k - 2); omega
            omega
          have hexc := hstep_excess (2 ^ r + u) hs hpos hhi_s
          rw [hs2_dy] at hexc
          change (V (n * 2 ^ k + 2 ^ (k - 1) + (2 ^ r + u + 1)) - ((n * 2 ^ k + 2 ^ (k - 1) : Nat) : Int)).toNat ≤
            max (2 ^ p) (G (V (n * 2 ^ k + 2 ^ (k - 1) + (2 ^ r + u)) - ((n * 2 ^ k + 2 ^ (k - 1) : Nat) : Int)).toNat - s2 u)
          rw [show n * 2 ^ k + 2 ^ (k - 1) + (2 ^ r + u + 1) = n * 2 ^ k + 2 ^ (k - 1) + (2 ^ r + u) + 1 by omega]
          omega
        · -- Crossing from below `D`: since `s2 (2^r + u) ≥ 1`, gain is at most `k ≤ 2^p`!
          have hs' := hV (n * 2 ^ k + 2 ^ (k - 1) + (2 ^ r + u)) (by omega) (by omega)
          have hse : s2 n + 1 + 1 ≤ s2 (n * 2 ^ k + 2 ^ (k - 1) + (2 ^ r + u)) := by
            have h1 := s2_prefix n k (2 ^ (k - 1) + (2 ^ r + u)) (by omega)
            have h2 := s2_add_pow (k - 1) (2 ^ r + u) hs
            rw [Nat.add_assoc (n * 2 ^ k), h1, h2, hs2_dy]; omega
          have hpos' := (hin (n * 2 ^ k + 2 ^ (k - 1) + (2 ^ r + u)) (by omega) (by omega)).1
          have hnew : V (n * 2 ^ k + 2 ^ (k - 1) + (2 ^ r + u) + 1) - ((n * 2 ^ k + 2 ^ (k - 1) : Nat) : Int) ≤ (k : Int) := by
            rw [hs']; unfold diagStep
            by_cases hPb : V (n * 2 ^ k + 2 ^ (k - 1) + (2 ^ r + u)) < ((n * 2 ^ k : Nat) : Int)
            · have hG := step_le_G (show (V (n * 2 ^ k + 2 ^ (k - 1) + (2 ^ r + u))).toNat ≤ n * 2 ^ k - 1 by omega)
              have hP := G_pred_noZZ n k hk16 hn1 hnz
              have hsn_pos : 1 ≤ s2 n := by have := s2_eq n; rw [hn1] at this; omega
              have hPpos : 1 ≤ n * 2 ^ k := Nat.mul_pos (show 0 < n by omega) (Nat.two_pow_pos k)
              unfold step at hG; rw [hP] at hG; omega
            · have hr_lt : (V (n * 2 ^ k + 2 ^ (k - 1) + (2 ^ r + u))).toNat - n * 2 ^ k < 2 ^ k := by omega
              have hve : (V (n * 2 ^ k + 2 ^ (k - 1) + (2 ^ r + u))).toNat =
                  n * 2 ^ k + ((V (n * 2 ^ k + 2 ^ (k - 1) + (2 ^ r + u))).toNat - n * 2 ^ k) := by omega
              have hs_v : s2 (V (n * 2 ^ k + 2 ^ (k - 1) + (2 ^ r + u))).toNat ≤ s2 n + k := by
                rw [hve, s2_prefix n k _ hr_lt]
                have := s2_le_of_lt_pow k _ hr_lt; omega
              omega
          change (V (n * 2 ^ k + 2 ^ (k - 1) + (2 ^ r + u + 1)) - ((n * 2 ^ k + 2 ^ (k - 1) : Nat) : Int)).toNat ≤ _
          rw [show n * 2 ^ k + 2 ^ (k - 1) + (2 ^ r + u + 1) = n * 2 ^ k + 2 ^ (k - 1) + (2 ^ r + u) + 1 by omega]
          omega
      have hblock : ∀ j, j0 ≤ j → j ≤ k - 2 → Y (2 ^ j) ≤ 2 ^ p →
          (∀ u, u ≤ 2 ^ j → Y (2 ^ j + u) ≤ (2 ^ p) ^ 3) ∧ Y (2 ^ (j + 1)) ≤ 2 ^ p := by
        intro j hj1 hj2 hY0
        have h3p : (2 ^ p) ^ 3 ≤ 2 ^ (k - 2) := by
          rw [← Nat.pow_mul, Nat.mul_comm]; exact pow2_mono h3p_le
        have h2j_le : 2 ^ j + 2 ^ j ≤ 2 ^ (k - 1) := by
          have : 2 ^ (j + 1) ≤ 2 ^ (k - 1) := pow2_mono (by omega)
          rw [Nat.pow_succ] at this; omega
        have hret := fwd_ret_from p j (by omega) (by
          by_cases h5 : p = 5
          · simp only [if_pos h5] at hj0_need ⊢; omega
          · by_cases h15 : p ≤ 15
            · simp only [if_neg h5, if_pos h15] at hj0_need ⊢; omega
            · simp only [if_neg h5, if_neg h15] at hj0_need ⊢; omega)
        have hkey : ∀ u, u ≤ 2 ^ j → Y (2 ^ j + u) ≤ ascRun (2 ^ p) u := by
          intro u; induction u with
          | zero => intro _; simpa [ascRun] using hY0
          | succ u ihu =>
            intro hu
            have hprev := ihu (by omega)
            have hprev_b : Y (2 ^ j + u) ≤ (2 ^ p) ^ 3 := Nat.le_trans hprev (asc p (by omega) u)
            have hst := hY_step j u (by omega) (by omega) hprev_b
            have hG := G_mono hprev
            rw [← Nat.add_assoc]; simp only [ascRun]
            omega
        refine ⟨fun u hu => Nat.le_trans (hkey u hu) (asc p (by omega) u), ?_⟩
        have := hkey (2 ^ j) (Nat.le_refl _)
        rw [show 2 ^ j + 2 ^ j = 2 ^ (j + 1) by rw [Nat.pow_succ]; omega, ascRun_eq, hret.2] at this
        exact this
      have hj0_le_k2 : j0 ≤ k - 2 := by
        have hmul : (k + 1) * 2 ^ j0 ≤ 2 ^ (k - 4) := by
          have h1 := Nat.div_mul_le_self (2 ^ (k - 4)) (k + 1)
          have h2 := Nat.mul_le_mul_left (k + 1) hj0_div
          rw [Nat.mul_comm] at h1; omega
        rcases Nat.lt_or_ge (k - 2) j0 with h | h
        · have h4 := pow2_mono (show k - 2 ≤ j0 by omega)
          have h5 : 2 ^ j0 ≤ (k + 1) * 2 ^ j0 := Nat.le_mul_of_pos_left _ (by omega)
          have h6 := Nat.two_pow_pos (k - 2)
          have h7 : 2 ^ (k - 4) < 2 ^ (k - 2) := by
            have : 2 ^ (k - 2) = 2 * 2 ^ (k - 3) := by rw [pow2_pred (show 1 ≤ k - 2 by omega), show k - 2 - 1 = k - 3 by omega]
            have : 2 ^ (k - 3) = 2 * 2 ^ (k - 4) := by rw [pow2_pred (show 1 ≤ k - 3 by omega), show k - 3 - 1 = k - 4 by omega]
            have := Nat.two_pow_pos (k - 4); omega
          omega
        · exact h
      have hY_j0 : Y (2 ^ j0) ≤ 2 ^ p := by
        have hlt_mul : (k + 1) * 2 ^ j0 < 2 ^ (k - 4) := by
          have := Nat.mul_lt_mul_of_pos_right hH_gt (Nat.two_pow_pos j0)
          have hmul : 2 ^ p * 2 ^ j0 ≤ 2 ^ (k - 4) := by
            rw [← Nat.pow_add]; apply pow2_mono
            have hpk : p ≤ k - 4 := by
              have : 5 ≤ p := hp_ge5; have : 3 * p ≤ k - 2 := h3p_le; omega
            have : j0 = k - 4 - p := hj0_eq
            omega
          omega
        have := (hbelow_D (2 ^ j0) (pow2_mono (show j0 ≤ k - 1 by omega)) hlt_mul).2
        change (V (n * 2 ^ k + 2 ^ (k - 1) + 2 ^ j0) - ((n * 2 ^ k + 2 ^ (k - 1) : Nat) : Int)).toNat ≤ 2 ^ p
        omega
      have hiter : ∀ e, j0 + e ≤ k - 1 → Y (2 ^ (j0 + e)) ≤ 2 ^ p := by
        intro e; induction e with
        | zero => intro _; simpa using hY_j0
        | succ e ihe =>
          intro he
          exact (hblock (j0 + e) (by omega) (by omega) (ihe (by omega))).2
      have hfinal := hiter (k - 1 - j0) (by omega)
      rw [show j0 + (k - 1 - j0) = k - 1 by omega] at hfinal
      have hY_cube : (V (n * 2 ^ k + 2 ^ (k - 1) + 2 ^ (k - 1)) - ((n * 2 ^ k + 2 ^ (k - 1) : Nat) : Int)).toNat ≤ (2 ^ p) ^ 3 := by
        have : 2 ^ p ≤ (2 ^ p) ^ 3 := by
          rw [← Nat.pow_mul]; exact pow2_mono (by omega)
        exact Nat.le_trans hfinal this
      show V (n * 2 ^ k + 2 ^ k) - _ ≤ _
      rw [show n * 2 ^ k + 2 ^ k = n * 2 ^ k + 2 ^ (k - 1) + 2 ^ (k - 1) by omega]
      omega
    have h3p_le : (2 ^ p) ^ 3 ≤ 2 ^ (k - 2) := by
      rw [← Nat.pow_mul, Nat.mul_comm]; exact pow2_mono h3p_le
    omega

/-- **Lemma 5 (cap).** `m ≥ 32`; if `0 ≤ v_i < B` for `B/2 ≤ i ≤ B`, then `v_B ≤ 7B/8`. -/
theorem cap (m : Nat) (v : Int) (hm : 32 ≤ m)
    (hin : ∀ j, j ≤ 2 ^ m / 2 →
      0 ≤ diagRun (2 ^ m / 2) j v ∧ diagRun (2 ^ m / 2) j v < (2 ^ m : Nat)) :
    8 * diagRun (2 ^ m / 2) (2 ^ m / 2) v ≤ 7 * ((2 ^ m : Nat) : Int) := by
  let V : Nat → Int := fun t => diagRun (2 ^ m / 2) (t - 2 ^ m / 2) v
  have hB2 := pow2_pred (show 1 ≤ m by omega)
  have hV : ∀ t, 2 ^ m / 2 ≤ t → t < 2 ^ m → V (t + 1) = diagStep t (V t) := fun t ht1 _ => by
    show diagRun (2 ^ m / 2) (t + 1 - 2 ^ m / 2) v = diagStep t (diagRun (2 ^ m / 2) (t - 2 ^ m / 2) v)
    rw [show t + 1 - 2 ^ m / 2 = (t - 2 ^ m / 2) + 1 by omega, diagRun_add,
        show 2 ^ m / 2 + (t - 2 ^ m / 2) = t by omega]; rfl
  have hVin : ∀ t, 2 ^ m / 2 ≤ t → t ≤ 2 ^ m → 0 ≤ V t ∧ V t < ((2 ^ m : Nat) : Int) :=
    fun t ht1 ht2 => hin (t - 2 ^ m / 2) (by omega)
  have hlt := cap_margin_lt m v hm hin
  have hVlt : ∀ t, 2 ^ m / 2 ≤ t → t ≤ 2 ^ m → V t < (t : Int) + 16 := fun t ht1 ht2 => by
    have := hlt (t - 2 ^ m / 2) (by omega)
    rw [show 2 ^ m / 2 + (t - 2 ^ m / 2) = t by omega] at this; exact this
  have hres := cap_mid_aux m hm V hV hVin hVlt (m - 1) (by omega) 1 (by decide) noZZ_one
    (by rw [Nat.one_mul]; omega) (by rw [Nat.one_mul]; omega)
  have he : V (2 ^ m) = diagRun (2 ^ m / 2) (2 ^ m / 2) v := by
    show diagRun (2 ^ m / 2) (2 ^ m - 2 ^ m / 2) v = _; congr 1; omega
  rw [Nat.one_mul, show 2 ^ (m - 1) + 2 ^ (m - 1) = 2 ^ m by omega, he] at hres
  have : 2 ^ m = 2 * 2 ^ (m - 1) := hB2
  omega

end Cand
end DR
