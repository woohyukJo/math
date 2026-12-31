import Classification.General.MatchedIteration
import Classification.General.PositiveLead

/-! Matched-cell induction for a checked row, WeightedBridge §2.
Each group can use its own threshold d, linear constant and onset
height. The comparison hypotheses are stated only for exact portions. -/
namespace Classification.General

open Projection

namespace Matched

def Group (row : Obstruction.Row) (g : Nat) : Int → Prop :=
  RowLabel row (fun j => j = g)

/-- The two analytical inputs for one group. At local target b^(r+1),
the early exclusion only has to cover starts through (r+2)². -/
def GroupInputs (row : Obstruction.Row) (A : Int) (g : Nat) : Prop :=
  ∃ (d : Int) (K N : Nat), LinearPeak row.b d K (Group row g) ∧
    ∀ r ≥ N, Early row.b r A d (Group row g)

variable {row : Obstruction.Row} {A d : Int} {g K N : Nat}

/-- A time prefix divisible by b^r stays in the same group for r ≥ 8. -/
theorem rotates_group (hr : row ∈ Obstruction.rows) {r : Nat} (h : 8 ≤ r) (g : Nat) :
    Rotates (row.b^r) (Group row g) := by
  rintro T hT p ⟨k, hk, rfl⟩
  have div := Nat.dvd_trans (Obstruction.groups_dvd_width hr h) hT
  refine ⟨T+k, ?_, ?_⟩
  · rwa [← Nat.mod_add_mod, Nat.mod_eq_zero_of_dvd div, Nat.zero_add]
  rw [Nat.pow_add, Nat.mul_assoc, Int.ofNat_mul (2^T), Int.natCast_pow, Int.ofNat_two]

/-- A linear bound at just one coefficient. -/
def PeakAt (b : Nat) (a : Int) (K : Nat) (allow : Int → Prop) : Prop :=
  ∀ {p : Int} {lo hi : Nat} {x : Nat → Nat}, lo ≤ hi →
    ExactPortion b a lo hi x → allow p → PortionPhase b a lo hi x p →
      x hi ≤ K*(x lo+1)

theorem rotate_back (hr : row ∈ Obstruction.rows) {p : Int} (ok : Group row g p)
    {T : Nat} (hd : row.groups ∣ T) :
    ∃ q : Int, Group row g q ∧ ((2 : Int)^T*q) % ↑(row.b-1) = p % ↑(row.b-1) := by
  obtain ⟨k, hk, rfl⟩ := ok
  have period := Obstruction.row_period hr
  have le := Nat.le_mul_of_pos_left T period.pos
  let j := k+(row.ell*T-T)
  have div : row.groups ∣ row.ell*T-T :=
    Nat.dvd_sub (Nat.dvd_mul_right_of_dvd (Obstruction.row_groups hr).2.1 T) hd
  refine ⟨↑(2^j*row.x : Nat), ⟨j, ?_, rfl⟩, ?_⟩
  · unfold j
    rwa [← Nat.add_mod_mod, Nat.mod_eq_zero_of_dvd div, Nat.add_zero]
  have he : 2^(T+j)*row.x % (row.b-1) = 2^k*row.x % (row.b-1) := by
    rw [show T+j = k+row.ell*T by unfold j; omega, return_add period.hit]
  have cast := congrArg (fun z : Nat => (z : Int)) he
  dsimp only at cast
  rwa [Int.ofNat_emod, Int.ofNat_emod, Nat.pow_add, Nat.mul_assoc, Int.ofNat_mul (2^T),
      Int.natCast_pow, Int.ofNat_two] at cast

theorem delay_by {b T lo hi : Nat} {a p q : Int} {x : Nat → Nat} (hb : 2 ≤ b)
    (seg : ExactPortion b a lo hi x) (phase : PortionPhase b a lo hi x p)
    (add : ∀ t, T+lo ≤ t → t < T+hi → digits b t = digits b T + digits b (t-T))
    (rot : ((2 : Int)^T*q) % ↑(b-1) = p % ↑(b-1)) :
    ExactPortion b (a+digits b T) (T+lo) (T+hi) (fun t => x (t-T)) ∧
    PortionPhase b (a+digits b T) (T+lo) (T+hi) (fun t => x (t-T)) q := by
  constructor
  · intro t hl hu
    have prev := seg (t-T) (by omega) (by omega)
    have clock := add t hl hu
    unfold Chart.positive at prev ⊢
    dsimp only
    rw [show t+1-T = t-T+1 by omega]
    omega
  · intro t hl hu
    have prev := phase (t-T) (by omega) (by omega)
    have same : Chart.phase (a+digits b T) ⟨t, ↑(x (t-T))⟩ % ↑(b-1) =
        Chart.phase a ⟨t-T, ↑(x (t-T))⟩ % ↑(b-1) := by
      rw [Int.emod_eq_emod_iff_emod_sub_eq_zero,
          show Chart.phase (a+digits b T) ⟨t, ↑(x (t-T))⟩ - Chart.phase a ⟨t-T, ↑(x (t-T))⟩ =
            (digits b T : Int) - T by simp only [Chart.phase]; omega,
          ← Int.emod_eq_emod_iff_emod_sub_eq_zero, ← Int.ofNat_emod, ← Int.ofNat_emod, digits_mod hb]
    have power := congrArg (fun z : Nat => (z : Int)) (show (2 : Nat)^t = 2^(t-T)*2^T by
      rw [← Nat.pow_add, Nat.sub_add_cancel (by omega : T ≤ t)])
    dsimp only at power
    rw [Int.ofNat_mul, Int.natCast_pow, Int.natCast_pow, Int.natCast_pow, Int.ofNat_two] at power
    unfold Chart.Normal at prev ⊢
    rw [same, prev]
    dsimp only
    rw [power, Int.mul_assoc, Int.mul_emod, ← rot, ← Int.mul_emod]

private theorem delay {b T n lo hi : Nat} {a p q : Int} {x : Nat → Nat} (hb : 2 ≤ b)
    (seg : ExactPortion b a lo hi x) (phase : PortionPhase b a lo hi x p)
    (span : hi ≤ b^n) (hd : b^n ∣ T)
    (rot : ((2 : Int)^T*q) % ↑(b-1) = p % ↑(b-1)) :
    ExactPortion b (a+digits b T) (T+lo) (T+hi) (fun t => x (t-T)) ∧
    PortionPhase b (a+digits b T) (T+lo) (T+hi) (fun t => x (t-T)) q :=
  delay_by hb seg phase
    (fun t l r => digits_remove hb hd (by omega : T ≤ t) (by omega)) rot

/-- The exact linear bound at d-1 alone suffices on a group. Prefix
the clock by a multiple of b^(hi+8) with the required digit sum.
Every original value is kept, with a rotated label in the same group. -/
theorem linear_of_top (hr : row ∈ Obstruction.rows)
    (top : PeakAt row.b (d-1) K (Group row g)) : LinearPeak row.b d K (Group row g) := by
  intro a p lo hi x ha le seg ok phase
  have := (Obstruction.row_radix hr).1
  have hb : 2 ≤ row.b := by omega
  obtain ⟨J, hJ⟩ : ∃ J, digits row.b J = (d-1-a).toNat := by
    by_cases h : (d-1-a).toNat = 0
    · exact ⟨0, by rw [digits_zero, h]⟩
    obtain ⟨J, _, _, eq⟩ := choose_block_prefix hb (by omega : 0 < (d-1-a).toNat)
    exact ⟨J, by rwa [Nat.zero_add] at eq⟩
  let T := J*row.b^(hi+8)
  have hd : row.b^(hi+8) ∣ T := Nat.dvd_mul_left _ _
  obtain ⟨q, oq, rot⟩ := rotate_back hr ok
    (Nat.dvd_trans (Obstruction.groups_dvd_width hr (by omega : 8 ≤ hi+8)) hd)
  have space := pow_grows hb (hi+8)
  obtain ⟨path, hp⟩ := delay hb seg phase (by omega : hi ≤ row.b^(hi+8)) hd rot
  have eq : a+digits row.b T = d-1 := by
    unfold T
    rw [digits_shift hb, hJ]
    omega
  rw [eq] at path hp
  have bound := top (by omega : T+lo ≤ T+hi) path oq hp
  simpa only [Nat.add_sub_cancel_left] using bound

theorem GroupInputs.of_top (hr : row ∈ Obstruction.rows)
    (peak : PeakAt row.b (d-1) K (Group row g))
    (early : ∀ r ≥ N, Early row.b r A d (Group row g)) : GroupInputs row A g :=
  ⟨d, K, N, linear_of_top hr peak, early⟩

/-- An exclusion covering all starts through one R-cell is more than
enough. The quadratic allowance fits for sufficiently large r. -/
theorem GroupInputs.of_unit (hr : row ∈ Obstruction.rows)
    (peak : LinearPeak row.b d K (Group row g))
    (early : ∀ r ≥ N, ∀ {lo hi : Nat} {x : Nat → Nat} {τ w : Nat} {p : Int},
      PortionHit row.b A (row.b^(r+1)) lo hi x τ w → x lo ≤ row.b^r →
      Group row g p → PortionPhase row.b A lo hi x p → (A+2-d).toNat*row.b^r < hi) :
    GroupInputs row A g := by
  have := (Obstruction.row_radix hr).1
  obtain ⟨n, big⟩ := eventual_room (by omega : 2 ≤ row.b) A K
  refine ⟨d, K, N+n, peak, ?_⟩
  intro r h lo hi x τ w p hit init ok phase
  exact early r (by omega) hit (Nat.le_trans init (Nat.le_of_lt (big r (by omega)).1)) ok phase

theorem GroupInputs.estimate (input : GroupInputs row A g) (hr : row ∈ Obstruction.rows) :
    ∃ n : Nat, ∀ h ≥ n, CellEstimate row.b A square (Phases row.b A (Group row g)) h := by
  obtain ⟨d, K, N, peak, early⟩ := input
  have := (Obstruction.row_radix hr).1
  exact eventual_estimate (N := N+8) (by omega) peak
    (fun r hr' => early r (by omega)) (fun r hr' => rotates_group hr (by omega) g)

theorem group_of_class (hr : row ∈ Obstruction.rows) {lo hi : Nat} {x : Nat → Nat}
    (ok : RowClass row A lo hi x) :
    ∃ i : Fin row.groups, Phases row.b A (Group row i.val) lo hi x := by
  obtain ⟨p, ⟨k, _, hp⟩, phase⟩ := ok
  exact ⟨⟨k%row.groups, Nat.mod_lt _ (Obstruction.row_groups hr).1⟩, p, ⟨k, rfl, hp⟩, phase⟩

/-- Combine the separate height thresholds after the groupwise proofs.
No common value of d or of the peak constant is required. -/
theorem row_cells (hr : row ∈ Obstruction.rows) (inputs : ∀ g < row.groups, GroupInputs row A g) :
    ∃ n : Nat, ∀ h ≥ n, CellEstimate row.b A square (RowClass row A) h := by
  have individual (i : Fin row.groups) := (inputs i.val i.isLt).estimate hr
  let threshold := fun i => Classical.choose (individual i)
  obtain ⟨n, uniform⟩ := fin_bound threshold
  refine ⟨n, ?_⟩
  intro h hh
  have all (i : Fin row.groups) : CellEstimate row.b A square (Phases row.b A (Group row i.val)) h :=
    Classical.choose_spec (individual i) h (Nat.le_trans (uniform i) hh)
  constructor
  · intro lo hi x τ w hit start ok
    obtain ⟨i, phase⟩ := group_of_class hr ok
    exact (all i).late hit start phase
  · intro lo hi x τ w hit start ok before
    obtain ⟨i, phase⟩ := group_of_class hr ok
    exact (all i).inherited hit start phase before

theorem row_window (hr : row ∈ Obstruction.rows) (ha : A ≤ ↑((row.b+2)/3 : Nat))
    (inputs : ∀ g < row.groups, GroupInputs row A g) :
    ∃ n T W : Nat, Window row.b A square (RowClass row A) n T W := by
  obtain ⟨_, cells⟩ := row_cells hr inputs
  exact row_window_of_cells hr ha cells

end Matched

/-- At the final physical block the two groupwise comparisons suffice
for a fixed rectangle, independent of placement and starting point. -/
theorem FiniteEntrance.eventual_capture_of_groups {r : Obstruction.Row} {A : Int}
    (hr : r ∈ Obstruction.rows) (ha : A ≤ ↑((r.b+2)/3 : Nat))
    (inputs : ∀ g < r.groups, Matched.GroupInputs r A g) :
    ∃ n T W : Nat, ∀ h ≥ n, ∀ {e d0 Y x k : Nat},
      BridgeBoundary r.b e d0 h Y A →
      (2^k*r.x+(x+e)) % (r.b-1) = 0 → FiniteEntrance.FreshMark r.b e h Y x A →
      EarlyHit r.b e (r.b^h) Y T W x := by
  obtain ⟨_, cells⟩ := Matched.row_cells hr inputs
  exact FiniteEntrance.eventual_capture_of_cells hr ha cells

end Classification.General
