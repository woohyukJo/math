/-
  Digest 1 — Precompiled signed recurrence primitives and stamped-array checker for `base`.
  Precompiled so `native_decide` in `Base.lean` runs as native C code.
-/
import Late

namespace DR
namespace Cand

def signedStep (K e t : Nat) (y : Int) : Int :=
  if 0 ≤ y then y + (s2 y.toNat : Int) - (s2 (t - 1) : Int)
  else y + (K : Int) - (s2 (-1 - y).toNat : Int) - (s2 (t - 1 + e) : Int)

def signedRun (K e : Nat) : Nat → Int → Int
  | 0, y => y
  | n + 1, y => signedRun K e n (signedStep K e (n + 1) y)

def Pe (e K : Nat) : Prop :=
  ∀ y₁ y₂ : Int,
    -(((8 * K) ^ 10 : Nat) : Int) ≤ y₁ → y₁ ≤ ((20 * K : Nat) : Int) →
    -(((8 * K) ^ 10 : Nat) : Int) ≤ y₂ → y₂ ≤ ((20 * K : Nat) : Int) →
    signedRun K e (2 ^ (K / 2)) y₁ = signedRun K e (2 ^ (K / 2)) y₂

def signedSeg (K e lo : Nat) : Nat → Int → Int
  | 0, y => y
  | n + 1, y => signedSeg K e lo n (signedStep K e (lo + n + 1) y)

theorem signedRun_eq_seg (K e : Nat) : ∀ n y, signedRun K e n y = signedSeg K e 0 n y
  | 0, _ => rfl
  | n + 1, y => by simp only [signedRun, signedSeg, Nat.zero_add]; exact signedRun_eq_seg K e n _

theorem signedSeg_split (K e lo m : Nat) : ∀ n y,
    signedSeg K e lo (m + n) y = signedSeg K e lo m (signedSeg K e (lo + m) n y)
  | 0, _ => rfl
  | n + 1, y => by
    rw [← Nat.add_assoc]; simp only [signedSeg]
    rw [signedSeg_split K e lo m n, show lo + (m + n) + 1 = lo + m + n + 1 by omega]

theorem signedSeg_step_last (K e lo : Nat) (n : Nat) (y : Int) :
    signedSeg K e lo (n + 1) y = signedStep K e (lo + 1) (signedSeg K e (lo + 1) n y) := by
  have := signedSeg_split K e lo 1 n y
  rw [Nat.add_comm 1 n] at this; rw [this]; rfl

/-! ## Fast stamped-array checker for `P₀(1024)` (`t = 32768 → 22755`) -/

def baseW : Nat := 12289 -- covers `[-4096, 8192]` shifted by `+4096`

def baseStepN (t x : Nat) : Nat :=
  let y : Int := (x : Int) - 4096
  (signedStep 1024 0 t y + 4096).toNat

def stepGo (t : Nat) : List Nat → Array Nat → List Nat → Option (Array Nat × List Nat)
  | [], seen, acc => some (seen, acc)
  | x :: xs, seen, acc =>
    let v := baseStepN t x
    if h : v < seen.size then
      if seen[v] == t then stepGo t xs seen acc
      else stepGo t xs (seen.set v t h) (v :: acc)
    else none

def baseLoop : Nat → Nat → Array Nat → List Nat → Bool
  | _, 0, _, xs => match xs with | [v] => v == 962 + 4096 | _ => false
  | t, m + 1, seen, xs =>
    match stepGo t xs seen [] with
    | none => false
    | some (seen', xs') => baseLoop (t - 1) m seen' xs'

theorem stepGo_sound (t : Nat) : ∀ xs seen acc seen' xs',
    stepGo t xs seen acc = some (seen', xs') →
    seen.size = baseW →
    (∀ u, (hu : u < seen.size) → seen[u] = 0 ∨ t ≤ seen[u]) →
    (∀ u, (hu : u < seen.size) → seen[u] = t → u ∈ acc) →
    seen'.size = baseW ∧ (∀ u, (hu : u < seen'.size) → seen'[u] = 0 ∨ t ≤ seen'[u]) ∧
      (∀ u, u ∈ acc → u ∈ xs') ∧
      (∀ x, x ∈ xs → baseStepN t x ∈ xs' ∧ baseStepN t x < baseW)
  | [], seen, acc, seen', xs', h, hs, hst, _ => by
    simp only [stepGo, Option.some.injEq, Prod.mk.injEq] at h
    exact ⟨h.1 ▸ hs, h.1 ▸ hst, h.2 ▸ fun _ hu => hu, fun _ hx => nomatch hx⟩
  | x :: xs, seen, acc, seen', xs', h, hs, hst, hinv => by
    simp only [stepGo] at h
    by_cases hv : baseStepN t x < seen.size
    · rw [dif_pos hv] at h
      by_cases hmark : seen[baseStepN t x] == t
      · rw [if_pos hmark] at h
        have hmem : baseStepN t x ∈ acc := hinv _ hv (beq_iff_eq.mp hmark)
        obtain ⟨hs', hst', hacc, hxs⟩ := stepGo_sound t xs seen acc seen' xs' h hs hst hinv
        exact ⟨hs', hst', hacc, fun z hz => by
          rcases List.mem_cons.mp hz with rfl | hz'
          · exact ⟨hacc _ hmem, hs ▸ hv⟩
          · exact hxs z hz'⟩
      · rw [if_neg hmark] at h
        have hsz : (seen.set (baseStepN t x) t hv).size = seen.size := Array.size_set ..
        have hst' : ∀ u, (hu : u < (seen.set (baseStepN t x) t hv).size) →
            (seen.set (baseStepN t x) t hv)[u] = 0 ∨ t ≤ (seen.set (baseStepN t x) t hv)[u] := by
          intro u hu
          by_cases heq : u = baseStepN t x
          · subst heq; rw [Array.getElem_set_self]; exact Or.inr (Nat.le_refl _)
          · rw [Array.getElem_set_ne hv (hsz ▸ hu) (by omega)]
            exact hst u (hsz ▸ hu)
        have hinv' : ∀ u, (hu : u < (seen.set (baseStepN t x) t hv).size) →
            (seen.set (baseStepN t x) t hv)[u] = t → u ∈ baseStepN t x :: acc := by
          intro u hu htu
          by_cases heq : u = baseStepN t x
          · subst heq; exact List.mem_cons_self ..
          · rw [Array.getElem_set_ne hv (hsz ▸ hu) (by omega)] at htu
            exact List.mem_cons_of_mem _ (hinv u (hsz ▸ hu) htu)
        obtain ⟨hs', hst'', hacc, hxs⟩ := stepGo_sound t xs _ _ seen' xs' h (hsz.trans hs) hst' hinv'
        exact ⟨hs', hst'', fun u hu => hacc u (List.mem_cons_of_mem _ hu), fun z hz => by
          rcases List.mem_cons.mp hz with rfl | hz'
          · exact ⟨hacc _ (List.mem_cons_self ..), hs ▸ hv⟩
          · exact hxs z hz'⟩
    · rw [dif_neg hv] at h; cases h

theorem baseLoop_sound : ∀ m t seen xs, baseLoop t m seen xs = true → m ≤ t → t ≤ 32768 →
    seen.size = baseW → (∀ u, (hu : u < seen.size) → seen[u] = 0 ∨ t < seen[u]) →
    (∀ y : Int, (y + 4096).toNat ∈ xs → -4096 ≤ y → y < 8193 →
      signedSeg 1024 0 (t - m) m y = 962)
  | 0, t, seen, xs, h, _, _, _, _ => by
    simp only [baseLoop] at h
    cases xs with
    | nil => cases h
    | cons v vs =>
      cases vs with
      | cons _ _ => cases h
      | nil =>
        simp only [beq_iff_eq] at h; subst h
        intro y hy h1 h2; simp only [List.mem_singleton] at hy
        simp only [signedSeg]; omega
  | m + 1, t, seen, xs, h, hmt, ht32, hsize, hfresh => by
    simp only [baseLoop] at h
    cases hs : stepGo t xs seen [] with
    | none => rw [hs] at h; cases h
    | some p =>
      rw [hs] at h
      obtain ⟨hsize', hst', _, hxs⟩ := stepGo_sound t xs seen [] p.1 p.2 hs hsize
        (fun u hu => (hfresh u hu).elim Or.inl (fun hl => Or.inr (Nat.le_of_lt hl)))
        (fun u hu ht => by rcases hfresh u hu with h0 | hgt <;> omega)
      have hfresh' : ∀ u, (hu : u < p.1.size) → p.1[u] = 0 ∨ t - 1 < p.1[u] := fun u hu => by
        rcases hst' u hu with h0 | hge
        · exact Or.inl h0
        · exact Or.inr (by omega)
      have ih := baseLoop_sound m (t - 1) p.1 p.2 h (by omega) (by omega) hsize' hfresh'
      intro y hy h1 h2
      obtain ⟨hmem, hltW⟩ := hxs (y + 4096).toNat hy
      have hseg_eq : signedSeg 1024 0 (t - (m + 1)) (m + 1) y =
          signedSeg 1024 0 (t - 1 - m) m (signedStep 1024 0 t y) := by
        simp only [signedSeg]
        rw [show t - (m + 1) + m + 1 = t by omega, show t - (m + 1) = t - 1 - m by omega]
      rw [hseg_eq]
      have hlo0 : 0 ≤ signedStep 1024 0 t y + 4096 := by
        unfold signedStep
        have : s2 (t - 1) ≤ 15 := s2_le_of_lt_pow 15 (t - 1) (by omega)
        by_cases hyn : y < 0
        · have := s2_le_of_lt_pow 12 (-1 - y).toNat (by omega)
          rw [if_neg (by omega)]; simp only [Nat.add_zero]; omega
        · rw [if_pos (by omega)]; omega
      have hbe : baseStepN t (y + 4096).toNat = (signedStep 1024 0 t y + 4096).toNat := by
        simp only [baseStepN]; rw [show (((y + 4096).toNat : Nat) : Int) - 4096 = y by omega]
      rw [hbe] at hmem hltW; unfold baseW at hltW
      exact ih (signedStep 1024 0 t y) hmem (by omega) (by omega)

def baseOk : Bool := baseLoop 32768 10014 (Array.replicate baseW 0) (List.range baseW)

end Cand
end DR
