import Classification.General.HeightScale
import Classification.General.Layout

/-!
Avoiding translated exceptional sets in VariableHeights §§2, 6. The
negligibility estimate is an explicit hypothesis. The pullback to step-D
progressions, the uniform cutoff, and the bounded union are proved here.
-/

namespace Classification.General.HeightRows

variable {ι : Type} {b D K S B R Z l r q j a h N M H : Nat}
  {Bad : ι → Nat → Prop}

/-- On an interval of length T ending at most at b^p, at most T/k
exceptions can occur once T exceeds M times the digit-length bound. The
finite cover may contain extra points, so exact counts are unnecessary. -/
def SparseAt (b k M : Nat) (bad : Nat → Prop) : Prop :=
  ∀ A T p : Nat, A + T ≤ b ^ p → M * (p+1) < T →
    ∃ xs : List Nat, k * xs.length ≤ T ∧
      ∀ v : Nat, A ≤ v → v < A + T → bad v → v ∈ xs

/-- Reciprocal integers 1/k suffice to express arbitrarily small density. -/
def Negligible (b : Nat) (bad : Nat → Prop) : Prop :=
  ∀ k : Nat, 0 < k → ∃ M : Nat, SparseAt b k M bad

/-- The cutoff is chosen before the member of the family and the location
of the interval. This is the analytic input required for varying shifts. -/
def UniformNegligible (b : Nat) (Bad : ι → Nat → Prop) : Prop :=
  ∀ k : Nat, 0 < k → ∃ M : Nat, ∀ i, SparseAt b k M (Bad i)

theorem SparseAt.weaken {bad : Nat → Prop} {k : Nat} (thin : SparseAt b k M bad)
    (hMN : M ≤ N) : SparseAt b k N bad := by
  intro A T p bound size
  exact thin A T p bound (Nat.lt_of_le_of_lt (Nat.mul_le_mul_right _ hMN) size)

/-- For a fixed finite family the separate estimates already give a single
threshold, including when the family is empty. -/
theorem UniformNegligible.of_fin {F : Nat} {Bad : Fin F → Nat → Prop}
    (each : ∀ i, Negligible b (Bad i)) : UniformNegligible b Bad := by
  intro k hk
  let m := fun i => Classical.choose (each i k hk)
  obtain ⟨L, bound⟩ := fin_bound m
  exact ⟨L, fun i => (Classical.choose_spec (each i k hk)).weaken (bound i)⟩

/-- The shift can be negative. Its input is tested only on the part of
the progression where the original signed value is nonnegative. -/
def translated (D : Nat) (c : Int) (u : Nat) : Nat := (↑(D*u) + c).toNat

def SafeAt (D : Nat) (Bad : ι → Nat → Prop) (moves : List (ι × Int)) (u : Nat) : Prop :=
  ∀ p ∈ moves, 0 ≤ (↑(D*u) : Int) + p.2 → ¬ Bad p.1 (translated D p.2 u)

theorem SafeAt.valid {moves : List (ι × Int)} {u : Nat} (safe : SafeAt D Bad moves u)
    (positive : ∀ p ∈ moves, 0 ≤ (↑(D*u) : Int) + p.2) :
    ∀ p ∈ moves, ¬ Bad p.1 (translated D p.2 u) :=
  fun p hp => safe p hp (positive p hp)

/-- Pull back a cover on the translated interval to the height variable.
The preimage of each listed value uses at most one slot, even if the
given list has repetitions or contains non-progression values. -/
theorem SparseAt.progression {bad : Nat → Prop} {k base T : Nat} {c : Int}
    (thin : SparseAt b (D*k) M bad) (hb : 2 ≤ b) (hD : 0 < D)
    (top : D * (base + T) ≤ b ^ H) (offset : c.natAbs ≤ b ^ H)
    (long : M * (H+1+1) < T) :
    ∃ xs : List Nat, k * xs.length ≤ T ∧
      ∀ u : Nat, base ≤ u → u < base + T → 0 ≤ (↑(D*u) : Int) + c →
        bad (translated D c u) → u ∈ xs := by
  let A := translated D c base
  have hu : A + D*T ≤ b ^ (H+1) := by
    have hA : A ≤ D*base + b^H := by
      have := Int.le_natAbs (a := c)
      unfold A translated
      omega
    have hmul := Nat.mul_le_mul_left (b^H) hb
    rw [Nat.mul_add] at top
    rw [Nat.pow_succ]
    omega
  obtain ⟨ys, size, cover⟩ := thin A (D*T) (H+1) hu
    (Nat.lt_of_lt_of_le long (Nat.le_mul_of_pos_left T hD))
  let back := fun v : Nat => ((v : Int) - c).toNat / D
  refine ⟨ys.map back, ?_, ?_⟩
  · rw [List.length_map]
    rw [Nat.mul_assoc] at size
    exact Nat.le_of_mul_le_mul_left size hD
  intro u hlo hhi hpos hit
  have h1 := Nat.mul_le_mul_left D hlo
  have h2 := Nat.mul_lt_mul_of_pos_left hhi hD
  rw [Nat.mul_add] at h2
  have hcast : (translated D c u : Int) = ↑(D*u) + c := Int.toNat_of_nonneg hpos
  have bounds : A ≤ translated D c u ∧ translated D c u < A + D*T := by
    unfold A translated
    omega
  refine List.mem_map.mpr ⟨_, cover _ bounds.1 bounds.2 hit, ?_⟩
  unfold back
  rw [hcast, Int.add_sub_cancel, Int.toNat_ofNat, Nat.mul_div_cancel_left _ hD]

/- Combine the individual covers before selecting a height. The multiplier
on the length avoids any division or rounding of the per-shift budget. -/
private theorem combine_covers {α : Type} (I : List Nat) (moves : List α)
    (fails : α → Nat → Prop) (k cap : Nat)
    (each : ∀ p ∈ moves, ∃ xs : List Nat, k * xs.length ≤ cap ∧
      ∀ u ∈ I, fails p u → u ∈ xs) :
    ∃ xs : List Nat, k * xs.length ≤ moves.length * cap ∧
      ∀ u ∈ I, (∃ p ∈ moves, fails p u) → u ∈ xs := by
  induction moves with
  | nil => exact ⟨[], by simp, by simp⟩
  | cons p ps ih =>
    obtain ⟨head, hhead, cover⟩ := each p (.head _)
    obtain ⟨tail, htail, rest⟩ := ih (fun q hq => each q (.tail _ hq))
    refine ⟨head ++ tail, ?_, ?_⟩
    · rw [List.length_append, List.length_cons, Nat.mul_add, Nat.succ_mul]
      omega
    · rintro u hu ⟨q, hq, fail⟩
      apply List.mem_append.mpr
      rcases List.mem_cons.mp hq with rfl | hq
      · exact .inl (cover u hu fail)
      · exact .inr (rest u hu ⟨q, hq, fail⟩)

/-- Finite avoidance criterion. The denominator D*(4K)*(N+1) accounts
for the stride, the retained fraction and at most N candidates. -/
theorem Grid.avoid_translates (G : Grid D K S B R) (hb : 2 ≤ b)
    (thin : ∀ i, SparseAt b (D * (4*K*(N+1))) M (Bad i))
    (top : D * (firstHeight D S B Z + (interval D S B Z).length) ≤ b ^ H)
    (long : M * (H+1+1) < (interval D S B Z).length)
    (moves : List (ι × Int)) (count : moves.length ≤ N)
    (offset : ∀ p ∈ moves, p.2.natAbs ≤ b ^ H) :
    ∃ u i x : Nat, u ∈ selected D S B R Z ∧ u ∈ interval D S B Z ∧
      2*B ≤ i ∧ i < 3*B ∧ 3*B ≤ x ∧ x ≤ 4*B ∧ D*u = Z + i*S + x ∧
      SafeAt D Bad moves u := by
  let fails := fun (p : ι × Int) (u : Nat) =>
    0 ≤ (↑(D*u) : Int) + p.2 ∧ Bad p.1 (translated D p.2 u)
  have each (p : ι × Int) (hp : p ∈ moves) :
      ∃ xs : List Nat, (N+1) * xs.length ≤ B*R ∧
        ∀ u ∈ interval D S B Z, fails p u → u ∈ xs := by
    obtain ⟨xs, size, cover⟩ := (thin p.1).progression hb G.modulus top (offset p hp) long
    refine ⟨xs, ?_, ?_⟩
    · have hle := Nat.le_trans size (G.fraction Z).2
      rw [Nat.mul_assoc (4*K)] at hle
      have := G.denominator
      exact Nat.le_of_mul_le_mul_left hle (by omega)
    · intro u hu hfail
      rw [interval_coordinates, List.mem_range'_1] at hu
      exact cover u hu.1 hu.2 hfail.1 hfail.2
  obtain ⟨xs, size, cover⟩ := combine_covers _ moves fails (N+1) (B*R) each
  have small : xs.length < B*R := by
    have hp := Nat.mul_pos (Nat.lt_of_lt_of_le G.modulus G.rows_large) G.count_pos
    exact Nat.lt_of_mul_lt_mul_left (Nat.lt_of_le_of_lt size
      (Nat.mul_lt_mul_of_pos_right (Nat.lt_succ_of_le count) hp))
  obtain ⟨u, i, x, hsel, hI, hi, hi', hx, hx', heq, safe⟩ := G.avoid Z xs cover small
  exact ⟨u, i, x, hsel, hI, hi, hi', hx, hx', heq,
    fun p hp pos bad => safe ⟨p, hp, pos, bad⟩⟩

/-- One cutoff works for all scaled windows and all lists of at most N
translations, even if the offsets and predicate indices depend on h.
The chosen height is available to the outer transfer construction. -/
theorem UniformNegligible.avoid (thin : UniformNegligible b Bad)
    (hb : 2 ≤ b) (slope : q < 2*l) (right : r ≤ q) (hD : 0 < D) (hK : 0 < K)
    (j a N c : Nat) :
    ∃ H0 : Nat, ∀ h : Nat, H0 ≤ h → ∀ S B R Z : Nat,
      Grid D K S B R → Scale b l r q j a h S Z →
      ∀ moves : List (ι × Int), moves.length ≤ N →
        (∀ p ∈ moves, p.2.natAbs ≤ b ^ (h+c)) →
      ∃ u i x : Nat, u ∈ selected D S B R Z ∧ u ∈ interval D S B Z ∧
        2*B ≤ i ∧ i < 3*B ∧ 3*B ≤ x ∧ x ≤ 4*B ∧ D*u = Z + i*S + x ∧
        SafeAt D Bad moves u := by
  have hp : 0 < D * (4*K*(N+1)) :=
    Nat.mul_pos hD (Nat.mul_pos (Nat.mul_pos (by decide) hK) (Nat.succ_pos N))
  obtain ⟨m, estimates⟩ := thin _ hp
  let k := j + 2 + c
  refine ⟨growthCutoff b D K q (m * (k+2)), ?_⟩
  intro h hh S B R Z G W moves count offset
  have htop : D * (firstHeight D S B Z + (interval D S B Z).length) ≤ b^(h+k) :=
    Nat.le_trans (Nat.le_of_lt (W.ambient G hb right))
      (Nat.pow_le_pow_right (by omega) (by unfold k; omega))
  have hlong : m * (h+k+1+1) < (interval D S B Z).length := by
    have hle := Nat.le_mul_of_pos_left h (by omega : 0 < k+2)
    have hsize : h+k+1+1 ≤ (k+2)*(h+1) := by rw [Nat.mul_succ]; omega
    have hlt := W.retained G hb slope hh
    rw [Nat.mul_assoc m] at hlt
    exact Nat.lt_of_le_of_lt (Nat.mul_le_mul_left m hsize)
      (Nat.lt_of_lt_of_le hlt (G.fraction Z).1)
  apply G.avoid_translates hb estimates htop hlong moves count
  intro p hmem
  exact Nat.le_trans (offset p hmem)
    (Nat.pow_le_pow_right (by omega : 0 < b) (by unfold k; omega))

/-- VariableHeights §6 with a fixed finite family of negligible sets.
The signed progressions are assumed nonnegative throughout the window.
The length bound counts shifts, so repeated predicate indices are allowed. -/
theorem avoid_finite_shifts {F : Nat} {Bad : Fin F → Nat → Prop}
    (each : ∀ i, Negligible b (Bad i))
    (hb : 2 ≤ b) (slope : q < 2*l) (right : r ≤ q) (hD : 0 < D) (hK : 0 < K)
    (j a N c : Nat) :
    ∃ H0 : Nat, ∀ h : Nat, H0 ≤ h → ∀ t n X Q S B R Z : Nat,
      b^t ≤ h → h < b^(t+1) → l*t < q*n → q*n < r*t →
      S = b^n → X = Z + Q*S → X ≤ (j+1)*b^(h-a) → Grid D K S B R →
      ∀ moves : List (Fin F × Int), moves.length ≤ N →
        (∀ p ∈ moves, p.2.natAbs ≤ b^(h+c)) →
        (∀ p ∈ moves, ∀ u ∈ interval D S B Z, 0 ≤ (↑(D*u) : Int) + p.2) →
      ∃ u i x : Nat, u ∈ selected D S B R Z ∧ u ∈ interval D S B Z ∧
        2*B ≤ i ∧ i < 3*B ∧ 3*B ≤ x ∧ x ≤ 4*B ∧ D*u = Z + i*S + x ∧
        ∀ p ∈ moves, ¬ Bad p.1 (translated D p.2 u) := by
  obtain ⟨H0, choose⟩ := (UniformNegligible.of_fin each).avoid hb slope right hD hK j a N c
  refine ⟨H0, ?_⟩
  intro h hh t n X Q S B R Z ht ht' hl hr hs hx top G moves count offset nonneg
  have W := Scale.of_window ht ht' hl hr hs hx top
  obtain ⟨u, i, x, hsel, hI, hi, hi', hlow, hhigh, eq, safe⟩ :=
    choose h hh S B R Z G W moves count offset
  exact ⟨u, i, x, hsel, hI, hi, hi', hlow, hhigh, eq,
    safe.valid (fun p hp => nonneg p hp u hI)⟩

end Classification.General.HeightRows
