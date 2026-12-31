import Classification.General.MatchedBounds

/-! Iterate the exact comparisons across the R-cells, then across the
Q-cells. All constants used for the small-excess induction are fixed
before the height is chosen. -/
namespace Classification.General.Matched

open Projection

variable {b r K i a L lo hi τ w N : Nat} {A d p : Int} {allow : Int → Prop} {x : Nat → Nat}

/-- Cost of moving the spatial pivot ahead by one Q-cell and starting
the clock at its a-th R-cell. -/
theorem adjusted (hb : 2 ≤ b) (hL : L = i*b^(r+1)) (hi : i+1 < b) (ha : a < b) :
    b^r ∣ L+a*b^r ∧ b^(r+1) ∣ L+b^(r+1) ∧
    coefficient b A (L+a*b^r) (L+b^(r+1)) = A+1-a := by
  have clock : L+a*b^r = (b*i+a)*b^r := by
    rw [hL, Nat.add_mul, Nat.mul_comm b i, Nat.mul_assoc, Nat.pow_succ, Nat.mul_comm (b^r)]
  have space : L+b^(r+1) = (i+1)*b^(r+1) := by rw [hL, Nat.succ_mul]
  rw [clock, space]
  refine ⟨Nat.dvd_mul_left _ _, Nat.dvd_mul_left _ _, ?_⟩
  rw [coefficient, digits_shift hb, digits_shift hb, digits_small hb _ hi,
      digits_digit hb _ _ ha, digits_small hb i (by omega)]
  omega

private theorem square_mono (r : Nat) : square (r+1) ≤ square (r+2) :=
  Nat.mul_le_mul (by omega : r+1 ≤ r+2) (by omega)

/-- Advance the inherited estimate by one whole Q-cell. The previous
estimate is needed only on clocks that actually occur in the portion. -/
theorem Control.cell (cfg : Control b r K A d allow)
    (hit : BeforeTop b A (b^(r+2)) lo hi x) (ok : allow p) (hp : PortionPhase b A lo hi x p)
    (hL : L = i*b^(r+1)) (index : i+1 < b) (init : x lo ≤ square (r+2))
    (prev : ∀ t, lo ≤ t → t ≤ hi → t ≤ L → x t ≤ L+square (r+2)) :
    ∀ t, lo ≤ t → t ≤ hi → t ≤ L+b^(r+1) → x t ≤ L+b^(r+1)+square (r+1) := by
  have fit := cfg.fit
  have width : b*b^r = b^(r+1) := by rw [Nat.pow_succ, Nat.mul_comm]
  have early (t : Nat) (hlo : lo ≤ t) (hhi : t ≤ hi) (cell : t ≤ L+b^(r+1))
      (time : t ≤ L+(A+2-d).toNat*b^r) : x t < L+b^(r+1) := by
    by_cases left : t ≤ L
    · have := prev t hlo hhi left
      omega
    have entry : x (max lo L) ≤ L+square (r+2) := by
      by_cases e : lo ≤ L
      · rw [Nat.max_eq_right e]
        exact prev L e (by omega) (Nat.le_refl _)
      rw [Nat.max_eq_left (by omega : L ≤ lo)]
      omega
    exact cfg.early_cell hit ok hp hL entry (by omega) hhi cell time
  have loop (a : Nat) (ha : a ≤ b) :
      ∀ t, lo ≤ t → t ≤ hi → t ≤ L+a*b^r → x t ≤ L+b^(r+1)+budget b r K A a := by
    induction a with
    | zero =>
      intro t hl ht hend
      rw [Nat.zero_mul, Nat.add_zero] at hend
      have := prev t hl ht hend
      omega
    | succ a ih =>
      intro t hl ht hend
      have cell : t ≤ L+b^(r+1) := by
        have := Nat.mul_le_mul_right (b^r) (show a+1 ≤ b from ha)
        omega
      by_cases first : a < (A+2-d).toNat
      · have := Nat.mul_le_mul_right (b^r) (show a+1 ≤ (A+2-d).toNat from first)
        have := early t hl ht cell (by omega)
        omega
      have earlier := ih (by omega)
      have bound := budget_mono (b := b) (r := r) (K := K) (A := A) (Nat.le_succ a)
      let T := L+a*b^r
      by_cases left : t ≤ T
      · exact Nat.le_trans (earlier t hl ht left) (Nat.add_le_add_left bound _)
      have entry : x (max lo T) ≤ L+b^(r+1)+budget b r K A a := by
        by_cases e : lo ≤ T
        · rw [Nat.max_eq_right e]
          exact earlier T e (by omega) (Nat.le_refl _)
        rw [Nat.max_eq_left (by omega : T ≤ lo)]
        omega
      have gain : (b-1)*(r+2)+A.toNat ≤ budget b r K A a := by
        have := budget_ge b r K A a
        unfold jump at this
        omega
      obtain ⟨time, space, cost⟩ := adjusted (A := A) cfg.base hL index ha
      have late : coefficient b A T (L+b^(r+1)) ≤ d-1 := by unfold T; omega
      have room := Nat.lt_of_le_of_lt (cfg.budget_le ha) cfg.room
      rw [Nat.succ_mul, ← Nat.add_assoc] at hend
      exact cfg.late_cell hit ok hp time space late entry gain (budget_step b r K A a)
        room (by unfold T at *; omega) ht hend
  intro t hl ht hend
  have full := loop b (Nat.le_refl _) t hl ht (by rwa [width])
  exact Nat.le_trans full (Nat.add_le_add_left cfg.reserve _)

/-- A common upper bound at each inner pivot. In particular the
bound at a positive pivot already fits the smaller order. -/
theorem Control.grid (cfg : Control b r K A d allow)
    (hit : BeforeTop b A (b^(r+2)) lo hi x) (ok : allow p) (hp : PortionPhase b A lo hi x p)
    (init : x lo ≤ square (r+2)) :
    ∀ i, i < b →
      ∀ t, lo ≤ t → t ≤ hi → t ≤ i*b^(r+1) →
        x t ≤ i*b^(r+1)+square (r+2) ∧ (0 < i → x t ≤ i*b^(r+1)+square (r+1)) := by
    intro i hindex
    induction i with
    | zero =>
      intro t ht _ hend
      rw [Nat.zero_mul] at hend ⊢
      rw [show t = lo by omega]
      exact ⟨by omega, fun h => by omega⟩
    | succ i ih =>
      have prev := ih (by omega)
      have bound := cfg.cell hit ok hp (L := i*b^(r+1)) rfl hindex init
        (fun t l u stop => (prev t l u stop).1)
      intro t hl ht hend
      rw [Nat.succ_mul] at hend ⊢
      have := bound t hl ht hend
      have := square_mono r
      omega

/-- Uniform inherited bounds, including the final output if the hit
were to occur before the last cell. This rules out such a hit. -/
theorem Control.to_pivot (cfg : Control b r K A d allow)
    (hit : PortionHit b A (b^(r+2)) lo hi x τ w) (ok : allow p) (hp : PortionPhase b A lo hi x p)
    (init : x lo ≤ square (r+2)) :
    pivot b (r+1) < hi ∧
    (lo < pivot b (r+1) → x (pivot b (r+1)) ≤ pivot b (r+1)+square (r+1)) := by
  have all := cfg.grid hit.beforeTop ok hp init
  have hb := cfg.base
  have last (t : Nat) (hl : lo ≤ t) (ht : t ≤ hi) (stop : t ≤ pivot b (r+1)) :
      x t ≤ pivot b (r+1)+square (r+1) :=
    (all (b-1) (by omega) t hl ht stop).2 (by omega)
  have late : pivot b (r+1) < hi := by
    by_cases good : pivot b (r+1) < hi
    · exact good
    have h := last hi (Nat.le_of_lt hit.nonempty) (Nat.le_refl _) (by omega)
    have span : pivot b (r+1)+b^(r+1) = b^(r+2) := width hb (r+1)
    have := cfg.room
    have := hit.hit
    omega
  exact ⟨late, fun early => last _ (by omega) (by omega) (Nat.le_refl _)⟩

theorem Control.estimate (cfg : Control b r K A d allow) :
    CellEstimate b A square (Phases b A allow) (r+1) where
  late := by
    rintro _ _ _ _ _ hit init ⟨p, ok, hp⟩
    exact (cfg.to_pivot hit ok hp init).1
  inherited := by
    rintro _ _ _ _ _ hit init ⟨p, ok, hp⟩
    exact (cfg.to_pivot hit ok hp init).2

/-- The b successive applications of the peak bound have a fixed
factor. Their total budget is affine in r and eventually fits below
the quadratic allowance. -/
theorem eventual_room (hb : 2 ≤ b) (A : Int) (K : Nat) :
    ∃ N : Nat, ∀ r ≥ N, square (r+2) < b^r ∧ budget b r K A b ≤ square (r+1) := by
  obtain ⟨n, big⟩ := affine_pow hb 2 3
  let M := (2*K+1)^b
  let C := (b-1)+(b-1)+A.toNat+1
  refine ⟨n+n+M*C, ?_⟩
  intro r hr
  have left : r+2 < b^(r/2) := by have := big (r/2) (by omega); omega
  have right : r+2 < b^(r-r/2) := by have := big (r-r/2) (by omega); omega
  have small := Nat.mul_lt_mul_of_lt_of_lt left right
  rw [← Nat.pow_add, Nat.add_sub_of_le (by omega : r/2 ≤ r)] at small
  have le : M*(b-1) ≤ r+1 :=
    Nat.le_trans (Nat.mul_le_mul_left M (by unfold C; omega : b-1 ≤ C)) (by omega)
  have slope := Nat.mul_le_mul_right r le
  have eq : jump b r A = (b-1)*r+C := by
    unfold jump C
    rw [Nat.mul_add]
    omega
  refine ⟨small, ?_⟩
  change M*jump b r A ≤ (r+1)*(r+1)
  rw [eq, Nat.mul_add, ← Nat.mul_assoc, Nat.mul_succ (r+1)]
  omega

/-- The only comparison inputs are the early exclusion and the
subcritical bound. Rotation records which normalized labels are allowed. -/
theorem eventual_estimate (hb : 2 ≤ b) (peak : LinearPeak b d K allow)
    (early : ∀ r ≥ N, Early b r A d allow) (rot : ∀ r ≥ N, Rotates (b^r) allow) :
    ∃ n : Nat, ∀ h ≥ n, CellEstimate b A square (Phases b A allow) h := by
  obtain ⟨m, room⟩ := eventual_room hb A K
  refine ⟨N+m+1, ?_⟩
  intro h hh
  cases h with
  | zero => omega
  | succ r =>
    obtain ⟨small, fit⟩ := room r (by omega)
    exact Control.estimate (d := d) (K := K) ⟨hb, small, fit,
      rot r (by omega), early r (by omega), peak⟩

end Classification.General.Matched
