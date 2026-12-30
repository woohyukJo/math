import Classification.General.LinePortion
import Classification.General.GridContinuity
import Classification.General.FastCharge
import Classification.General.LinePrice

/-! The high-line obstruction of FastLines §1. A single relative
precision controls both omitted endpoint masses at all larger absolute
depths, without any rate of convergence for the original sequence. -/
namespace Classification.General.LinePortion

open Mass FastGood

variable {b v k p j : Nat} {c : Int} {allow : Int → Prop}
    {z : Weight} {f : Nat → Nat}

/-- A positive jump covers the levels strictly above its initial point
and up to and including its endpoint. The corresponding cuts therefore
use the successor in each endpoint estimate. -/
theorem endpoint_mass (hb : 11 ≤ b) (hz : z.Valid) (M : Nat) :
    ∃ k : Nat, 2 < b^k ∧ ∀ {p j : Nat} {c : Int} {allow : Int → Prop} {f : Nat → Nat},
      Witness b p j k c allow f →
        M*cumulative z b j (f (b^(p-k))+1) ≤ (geom z b)^j ∧
        M*((geom z b)^j - cumulative z b j (f (b^p-b^(p-k))+1)) ≤ (geom z b)^j := by
  have hb2 : 2 ≤ b := by omega
  have pos : 0 < b := by omega
  obtain ⟨d, modulus⟩ := GridContinuity.forward hb2 hz M
  let k := d+1
  have large := Nat.pow_le_pow_right pos (by unfold k; omega : 1 ≤ k)
  rw [Nat.pow_one] at large
  refine ⟨k, by omega, ?_⟩
  intro p j c allow f path
  obtain ⟨left, right⟩ := path.endpoints hb2
  have order := path.position
  have fit := path.inside
  have first := (path.inputs (b^(p-k)) (Nat.le_refl _) (by omega)).2
  have last := (path.inputs (b^p-b^(p-k)) (by omega) (by omega)).2
  have count := Nat.pow_pos (n := j-k) pos
  have width : 5*b^(j-k) ≤ b^(j-d) := by
    rw [show j-d = j-k+1 by unfold k at *; omega, Nat.pow_succ']
    exact Nat.mul_le_mul_right _ (by omega)
  have a := modulus j (by unfold k at *; omega) 0 (f (b^(p-k))+1) (Nat.zero_le _) first (by omega)
  have u := modulus j (by unfold k at *; omega) (f (b^p-b^(p-k))+1) (b^j) last
    (Nat.le_refl _) (by omega)
  rw [cumulative_zero, Nat.sub_zero] at a
  rw [cumulative_top z pos] at u
  exact ⟨a, u⟩

/-- The retained exact portion supplies the clock, length and inputs
needed for the finite charge inequality. -/
theorem Witness.charge_segment (path : Witness b p j k c allow f) :
    ∃ (n lo : Nat) (x : Nat → Nat), n ≤ b^p ∧ x 0 = f (b^(p-k)) ∧
      x n = f (b^p-b^(p-k)) ∧
      ∀ i, i < n → ComparisonStep b (f (b^(p-k))) c (lo+i) (x i) (x (i+1)) := by
  let lo := b^(p-k)
  let hi := b^p-lo
  have fit := path.inside
  have le : lo ≤ hi := by unfold hi lo; omega
  refine ⟨hi-lo, lo, fun i => f (lo+i), by unfold hi; omega, rfl, ?_, ?_⟩
  · dsimp only
    rw [Nat.add_sub_of_le le]
  intro i hi'
  have eq := path.exactSteps (lo+i) (Nat.le_add_right _ _) (by unfold hi lo at *; omega)
  refine .inr ⟨f (lo+i), Nat.le_refl _, ?_⟩
  rw [Chart.positive] at eq
  dsimp only
  rw [show lo+(i+1) = lo+i+1 by omega]
  omega

private theorem strict_margin {left right kept total : Nat}
    (pos : 0 < total) (start : 4000*left ≤ total) (finish : 4000*(total-right) ≤ total)
    (good : 7*total ≤ 8*kept) :
    1000*left + 874*total + 1000*(total-right) < 1000*kept := by omega

/-- A line of speed b^v supplies a finite exact stretch which must
cover strictly more mass than the budget of a cheap coefficient. -/
theorem Realizes.exceeds_charge (line : Realizes b c (v : Int) allow)
    (hb : 11 ≤ b) (hv : 2 ≤ v) :
    ∃ (H h n lo : Nat) (x : Nat → Nat), n ≤ b^h ∧ x 0 ≤ H ∧
      (∀ i, i < n → ComparisonStep b H c (lo+i) (x i) (x (i+1))) ∧ H+1 ≤ b^(h+v) ∧
      let z := fastWeight b v
      let T := (geom z b)^(h+v)
      1000*cumulative z b (h+v) (H+1) + 874*T +
        1000*(T - cumulative z b (h+v) (min (x n+1) (b^(h+v)))) <
      1000*keptMass z b v (h+v) := by
  have hz := fast_valid hb hv
  obtain ⟨k, hk, bound⟩ := endpoint_mass hb hz 4000
  obtain ⟨h, j, f, _, _, order, path⟩ := line k hk 0
  have hj : j = h+v := by omega
  subst j
  obtain ⟨n, lo, x, span, start, finish, steps⟩ := path.charge_segment
  have fit := path.inside
  have first := (path.inputs (b^(h-k)) (Nat.le_refl _) (by omega)).2
  have last := (path.inputs (b^h-b^(h-k)) (by omega) (by omega)).2
  refine ⟨f (b^(h-k)), h, n, lo, x, span, Nat.le_of_eq start, steps, first, ?_⟩
  dsimp only
  rw [finish, Nat.min_eq_left (show f (b^h-b^(h-k))+1 ≤ b^(h+v) from last)]
  have good := good_mass_lower hb hz (fast_heavy hb hv) hv (h+v)
  exact strict_margin (Nat.pow_pos (geom_pos hz (by omega))) (bound path).1 (bound path).2 good

/-- Every exact line of slope b^v with v at least two has coefficient
strictly greater than the integer part of b^v/2. No phase assumption is
needed beyond the existence of the line. -/
theorem Realizes.high_line (line : Realizes b c (v : Int) allow)
    (hb : 11 ≤ b) (hv : 2 ≤ v) : (↑(b^v/2 : Nat) : Int) < c := by
  apply Int.lt_of_not_ge
  intro cheap
  obtain ⟨H, h, n, lo, x, span, start, steps, size, strict⟩ := line.exceeds_charge hb hv
  have upper := finite_charge hb hv (by omega : c.toNat ≤ b^v/2) span start steps size
  exact Nat.not_le_of_gt strict upper

/-- Equivalent strict inequality without division or truncation. -/
theorem Realizes.high_twice (line : Realizes b c (v : Int) allow)
    (hb : 11 ≤ b) (hv : 2 ≤ v) : (↑(b^v : Nat) : Int) < 2*c := by
  have := line.high_line hb hv
  omega

theorem Realizes.fast {s : Int} (line : Realizes b c s allow)
    (hb : 11 ≤ b) (hs : 2 ≤ s) : (↑(b^s.toNat/2 : Nat) : Int) < c := by
  have h : Realizes b c (s.toNat : Int) allow := by
    rwa [Int.toNat_of_nonneg (by omega : 0 ≤ s)]
  exact h.high_line hb (by omega)

/-- A subcritical linear peak bound supplies the slow case as well.
The two remaining cases are the slope exponents zero and one. -/
theorem Realizes.permitted_of_peak {q : Request} {d a s : Int} {K : Nat}
    (line : Realizes q.b c s allow) (hb : 11 ≤ q.b)
    (low : Matched.LinearPeak q.b d K allow)
    (unit : s = 0 → a ≤ c) (first : s = 1 → a+q.p ≤ c) :
    LinePrice.Permitted q d a c s :=
  ⟨fun _ => line.coefficient_lower (by omega) low, unit, first,
    fun hs => Int.le_of_lt (line.fast hb hs)⟩

end Classification.General.LinePortion
