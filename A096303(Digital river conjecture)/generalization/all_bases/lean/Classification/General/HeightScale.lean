import Classification.General.HeightRows
import Classification.General.Digits

/-!
Integer scale estimates for VariableHeights §§3, 6. The exponent t brackets
the outer height h. The strict lower slope above 1/2 forces the retained
count to dominate every fixed multiple of h, uniformly in the placement.
-/

namespace Classification.General.HeightRows

variable {b l r q j a h t n S Z D K B R M : Nat}

/-- Only the upper bound on Z is used. In particular Q need not be
recovered when a placement is presented as X = Z + Q*S. -/
structure Scale (b l r q j a h S Z : Nat) : Prop where
  window : ∃ t n : Nat, b^t ≤ h ∧ h < b^(t+1) ∧ l*t < q*n ∧ q*n < r*t ∧ S = b^n
  upper : Z ≤ (j+1) * b^(h-a)

theorem Scale.of_window {X Q : Nat} (ht : b^t ≤ h) (ht' : h < b^(t+1))
    (left : l*t < q*n) (right : q*n < r*t) (side : S = b^n)
    (cell : X = Z + Q*S) (top : X ≤ (j+1)*b^(h-a)) : Scale b l r q j a h S Z :=
  ⟨⟨t, n, ht, ht', left, right, side⟩, by omega⟩

/-- Once t reaches q*c, the exponent 2n exceeds t by more than c. -/
theorem exponent_gap (slope : q < 2*l) (left : l*t < q*n) {c : Nat} (ht : q*c ≤ t) :
    c + (t+1) ≤ n+n := by
  have h := Nat.mul_le_mul_right t slope
  rw [Nat.succ_mul, Nat.mul_assoc] at h
  have hgap : q * (c+t) < q * (n+n) := by rw [Nat.mul_add, Nat.mul_add]; omega
  have := Nat.lt_of_mul_lt_mul_left hgap
  omega

def growthCutoff (b D K q M : Nat) := b ^ (q * (8*K*K*D*M))

theorem Scale.retained (W : Scale b l r q j a h S Z) (G : Grid D K S B R)
    (hb : 2 ≤ b) (slope : q < 2*l) (hh : growthCutoff b D K q M ≤ h) :
    M * (h+1) < B*R := by
  obtain ⟨t, n, _, ht, left, _, hs⟩ := W.window
  let c := 8*K*K*D*M
  have hct : q*c ≤ t := Nat.le_of_lt_succ
    ((Nat.pow_lt_pow_iff_right hb).mp (Nat.lt_of_le_of_lt hh ht))
  have gap := exponent_gap slope left hct
  apply G.small_of_square
  rw [← Nat.mul_assoc (8*K*K*D), hs, ← Nat.pow_add]
  calc
    c * (h+1) ≤ c * b^(t+1) := Nat.mul_le_mul_left _ ht
    _ < b^c * b^(t+1) := Nat.mul_lt_mul_of_pos_right (pow_grows hb c) (Nat.pow_pos (by omega))
    _ = b^(c+(t+1)) := (Nat.pow_add _ _ _).symm
    _ ≤ b^(n+n) := Nat.pow_le_pow_right (by omega) gap

theorem Scale.area (W : Scale b l r q j a h S Z) (hb : 2 ≤ b) (right : r ≤ q) :
    S*S ≤ b^h := by
  obtain ⟨t, n, ht, _, _, hnt, hs⟩ := W.window
  have hlt : n < t := Nat.lt_of_mul_lt_mul_left
    (Nat.lt_of_lt_of_le hnt (Nat.mul_le_mul_right t right))
  have hn : n+n ≤ h := by
    have hmul := Nat.mul_le_mul hb (Nat.le_of_lt (pow_grows hb n))
    rw [Nat.two_mul, ← Nat.pow_succ'] at hmul
    exact Nat.le_trans hmul (Nat.le_trans (Nat.pow_le_pow_right (by omega) hlt) ht)
  rw [hs, ← Nat.pow_add]
  exact Nat.pow_le_pow_right (by omega) hn

/-- Write the interval as a half-open range starting at this ceiling. -/
def firstHeight (D S B Z : Nat) := ceilHeight D (Z + 2*B*S)

theorem interval_coordinates :
    interval D S B Z = List.range' (firstHeight D S B Z) (interval D S B Z).length := by
  unfold interval firstHeight
  rw [List.length_range']

/-- Bound even the exclusive upper endpoint after multiplying by D. This
slightly stronger form controls whole translated intervals. -/
theorem Scale.ambient (W : Scale b l r q j a h S Z) (G : Grid D K S B R)
    (hb : 2 ≤ b) (right : r ≤ q) :
    D * (firstHeight D S B Z + (interval D S B Z).length) < b^(h+(j+2)) := by
  have hspan : 2*B*S ≤ 3*B*S := Nat.mul_le_mul_right S (by omega)
  have hupper := ceil_bounds G.modulus (Z + 3*B*S)
  have hceil : ceilHeight D (Z + 2*B*S) ≤ ceilHeight D (Z + 3*B*S) :=
    (ceil_le_iff G.modulus).mpr (Nat.le_trans (Nat.add_le_add_left hspan Z) hupper.1)
  have harea : 3*B*S + D ≤ S*S := by
    have hD := G.modulus
    have hB := G.rows_large
    have hw := G.width
    have hle := Nat.mul_le_mul_right S (by omega : 4*B ≤ S)
    have hp := Nat.le_mul_of_pos_right B (by omega : 0 < S)
    rw [Nat.mul_assoc 4] at hle
    rw [Nat.mul_assoc 3]
    omega
  have hz := Nat.le_trans W.upper
    (Nat.mul_le_mul_left (j+1) (Nat.pow_le_pow_right (by omega : 0 < b) (Nat.sub_le h a)))
  unfold firstHeight interval
  rw [List.length_range', Nat.add_sub_of_le hceil]
  calc
    _ < Z + 3*B*S + D := hupper.2
    _ ≤ Z + S*S := by omega
    _ ≤ (j+1)*b^h + b^h := Nat.add_le_add hz (W.area hb right)
    _ = (j+2)*b^h := (Nat.succ_mul _ _).symm
    _ < b^(j+2)*b^h := Nat.mul_lt_mul_of_pos_right (pow_grows hb _) (Nat.pow_pos (by omega))
    _ = b^(h+(j+2)) := by rw [Nat.pow_add b h (j+2), Nat.mul_comm]

theorem Scale.height_lt (W : Scale b l r q j a h S Z) (G : Grid D K S B R)
    (hb : 2 ≤ b) (right : r ≤ q) {u : Nat} (hu : u ∈ interval D S B Z) :
    u < b^(h+(j+2)) := by
  rw [interval_coordinates, List.mem_range'_1] at hu
  have hr := Nat.le_mul_of_pos_left (firstHeight D S B Z + (interval D S B Z).length)
    G.modulus
  exact Nat.lt_trans (Nat.lt_of_lt_of_le hu.2 hr) (W.ambient G hb right)

/-- The two scale conclusions, with the height cutoff chosen before the
inner fields, the translation, or the particular height interval. -/
theorem interval_growth (hb : 2 ≤ b) (slope : q < 2*l) (right : r ≤ q)
    (D K j a M : Nat) :
    ∃ H0 : Nat, ∀ h : Nat, H0 ≤ h → ∀ S B R Z : Nat,
      Grid D K S B R → Scale b l r q j a h S Z →
        M * (h+1) < B*R ∧ B*R ≤ (interval D S B Z).length ∧
          ∀ u ∈ interval D S B Z, u < b^(h+(j+2)) := by
  refine ⟨growthCutoff b D K q M, ?_⟩
  intro h hh S B R Z G W
  exact ⟨W.retained G hb slope hh, (G.fraction Z).1, fun _ hu => W.height_lt G hb right hu⟩

end Classification.General.HeightRows
