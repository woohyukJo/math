import Classification.General.PeakSeed
import Classification.General.PeakBlocks

/-! From a finite four-digit word at one coefficient to all entry
clocks and all smaller coefficients, then to the first spatial pivot
b^6 of ShortCarry §1. The finite phase classes use gcd(ℓ,b^4). -/
namespace Classification.General.PeakWord

open Matched

variable {b lo hi : Nat} {a c p : Int} {x : Nat → Nat} {allow : Int → Prop}

theorem first_room (hb : 11 ≤ b) (ha : a ≤ 1) :
    b^6/4 + b^4*floor b a < b^6 := by
  have large := Nat.mul_le_mul_right b hb
  have hcap : 4*floor b a < 3*b^2 := by
    rw [floor, Nat.pow_two]
    omega
  have gain := Nat.mul_lt_mul_of_pos_left hcap (Nat.pow_pos (n := 4) (by omega : 0 < b))
  rw [Nat.mul_left_comm (b^4) 4, Nat.mul_left_comm (b^4) 3, ← Nat.pow_add,
      show 4+2 = 6 by decide] at gain
  omega

private theorem positive_digits (hb : 2 ≤ b) {u : Nat} (hu : 0 < u) : 0 < digits b u := by
  induction u using Nat.strongRecOn with
  | ind u ih =>
    rw [digits_eq hb]
    by_cases pos : 0 < u/b
    · have := ih _ (Nat.div_lt_self hu hb) pos
      omega
    have := Nat.div_add_mod u b
    rw [Nat.eq_zero_of_not_pos pos, Nat.mul_zero] at this
    omega

private theorem gain (hb : 11 ≤ b) (hc : c ≤ a) (seg : ExactPortion b c lo hi x)
    {t : Nat} (hl : lo ≤ t) (hu : t < hi) (small : x t < b^6) :
    x (t+1) ≤ x t + floor b a := by
  have := seg.growth (by omega) hl hu small
  rw [floor, Nat.mul_comm 6]
  omega

/-- No crossing of b^6 in the unprefixed first clock block. -/
theorem before_first_pivot (hb : 11 ≤ b) (ha : a ≤ 1) (hc : c ≤ a)
    (seg : ExactPortion b c lo hi x) (init : x lo ≤ b^6/4)
    {t : Nat} (hl : lo ≤ t) (ht : t ≤ hi) (early : t ≤ b^4) : x t < b^6 := by
  have room := first_room hb ha
  have cap (i : Nat) (he : i ≤ b^4) : b^6/4+i*floor b a < b^6 := by
    have := Nat.mul_le_mul_right (floor b a) he
    omega
  have walk (i : Nat) (hlo : lo ≤ i) (hhi : i ≤ hi) (he : i ≤ b^4) :
      x i ≤ b^6/4+i*floor b a := by
    induction i with
    | zero =>
      rw [show lo = 0 by omega] at init
      omega
    | succ i ih =>
      by_cases begin : lo = i+1
      · rw [begin] at init
        omega
      have low : lo ≤ i := by omega
      have prev := ih low (by omega) (by omega)
      have := gain hb hc seg low hhi (Nat.lt_of_le_of_lt prev (cap i (by omega)))
      rw [Nat.succ_mul i]
      omega
  exact Nat.lt_of_le_of_lt (walk t hl ht early) (cap t early)

private theorem last_entry {Y t : Nat} (start : x lo < Y) (hl : lo ≤ t) (stop : Y ≤ x t) :
    ∃ s, lo < s ∧ s ≤ t ∧ x (s-1) < Y ∧ ∀ u, s ≤ u → u ≤ t → Y ≤ x u := by
  induction t with
  | zero =>
    rw [show lo = 0 by omega] at start
    omega
  | succ t ih =>
    have first : lo ≤ t := by
      by_cases e : lo = t+1
      · rw [e] at start
        omega
      omega
    by_cases before : x t < Y
    · refine ⟨t+1, by omega, Nat.le_refl _, before, ?_⟩
      intro u hu hu'
      rwa [show u = t+1 by omega]
    obtain ⟨s, hs, hs', back, above⟩ := ih first (by omega)
    refine ⟨s, hs, by omega, back, ?_⟩
    intro u hu hu'
    by_cases e : u = t+1
    · rwa [e]
    exact above u hu (by omega)

/-- In every later word the nonzero clock prefix pays for the leading
digit of the spatial pivot. Stop at the first proposed excess b^6. -/
theorem Checked.small_peak (check : Checked b a allow) (hb : 11 ≤ b) (ha : a ≤ 1)
    (rot : Rotates (b^4) allow) : SmallPeak b a allow := by
  intro c p lo hi x hc le seg ok phase init
  have hb2 : 2 ≤ b := by omega
  have pos : 0 < b^6 := Nat.pow_pos (by omega)
  have first : x lo < b^6 := by omega
  have one : digits b (b^6) = 1 := by
    simpa only [Nat.one_mul, digits_small hb2 1 hb2] using digits_shift hb2 1 6
  have all (t : Nat) (hl : lo ≤ t) (ht : t ≤ hi) : x t < 2*b^6 := by
    induction t using Nat.strongRecOn with
    | ind t ih =>
      by_cases small : x t < b^6
      · omega
      obtain ⟨s, hs, hs', prev, above⟩ := last_entry first hl (Nat.le_of_not_lt small)
      have late : b^4 < s := by
        apply Nat.lt_of_not_ge
        intro he
        have := before_first_pivot hb ha hc seg init (Nat.le_of_lt hs) (by omega) he
        have := above s (Nat.le_refl _) hs'
        omega
      have entry : x s ≤ b^6+floor b a := by
        have h := gain hb hc seg (by omega : lo ≤ s-1) (by omega) prev
        rw [show s-1+1 = s by omega] at h
        omega
      have pay (T : Nat) (_ : b^4 ∣ T) (left : s < T+b^4) (_ : T < t) :
          coefficient b c T (b^6) ≤ a := by
        have := positive_digits hb2 (by omega : 0 < T)
        rw [coefficient, one]
        omega
      have below (u : Nat) (hu : s ≤ u) (hu' : u < t) : x u < b^6+b^6 := by
        have := ih u hu' (by omega) (by omega)
        omega
      have bound := check.across hb ha rot pay hs' (seg.restrict (Nat.le_of_lt hs) ht)
        ok (phase.restrict (Nat.le_of_lt hs) ht) (Nat.dvd_refl _) above below entry
      have := upper_room hb
      omega
  exact all hi le (Nat.le_refl _)

/-- A word sees a label only through its residue. -/
theorem Upper.congr {q : Int} (word : Upper b a p x)
    (eq : p % ↑(b-1) = q % ↑(b-1)) : Upper b a q x :=
  ⟨fun _ hz norm => word.initial _ hz (norm.congr eq.symm),
   fun _ ht _ hz norm => word.restart _ ht _ hz (norm.congr eq.symm),
   fun _ ht _ hz norm => word.step _ ht _ hz (norm.congr eq.symm),
   word.small, word.last⟩

/-- The finite word is aligned to four digits, so it uses a possibly
coarser class than the full rotation group. -/
def fourGroups (r : Obstruction.Row) := Nat.gcd r.ell (r.b^4)

def Class (r : Obstruction.Row) (g : Nat) (p : Int) : Prop :=
  ∃ k : Nat, k % fourGroups r = g % fourGroups r ∧ p = ↑(2^k*r.x : Nat)

/-- Exactly the phase representatives required at order four. -/
def Rotations (r : Obstruction.Row) (g : Nat) (a : Int) : Prop :=
  ∀ k < r.ell, k % fourGroups r = g % fourGroups r →
    ∃ y : Nat → Nat, Upper r.b a ↑(2^k*r.x : Nat) y

variable {r : Obstruction.Row} {g : Nat}

theorem four_divides (hr : r ∈ Obstruction.rows) : fourGroups r ∣ r.groups := by
  have h := Obstruction.row_metadata hr
  simp only [Obstruction.Row.metadata, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
  obtain ⟨⟨⟨⟨⟨_, _⟩, _⟩, eq⟩, _⟩, _⟩ := h
  rw [Obstruction.Row.groups, ← eq, fourGroups]
  exact Nat.dvd_gcd (Nat.gcd_dvd_left _ _)
    (Nat.dvd_trans (Nat.gcd_dvd_right _ _) (Nat.pow_dvd_pow _ (by decide : 4 ≤ 8)))

theorem group_in_class (hr : r ∈ Obstruction.rows) (ok : Group r g p) : Class r g p := by
  obtain ⟨k, hk, rfl⟩ := ok
  refine ⟨k, ?_, rfl⟩
  rw [← Nat.mod_mod_of_dvd k (four_divides hr), hk]

theorem class_rotates (r : Obstruction.Row) (g : Nat) : Rotates (r.b^4) (Class r g) := by
  rintro T hT p ⟨k, hk, rfl⟩
  have div : fourGroups r ∣ T := Nat.dvd_trans (Nat.gcd_dvd_right _ _) hT
  refine ⟨T+k, ?_, ?_⟩
  · rwa [← Nat.mod_add_mod, Nat.mod_eq_zero_of_dvd div, Nat.zero_add]
  rw [Nat.pow_add, Nat.mul_assoc, Int.ofNat_mul (2^T), Int.natCast_pow, Int.ofNat_two]

theorem Rotations.checked (words : Rotations r g a) (hr : r ∈ Obstruction.rows) :
    Checked r.b a (Class r g) := by
  rintro p ⟨k, hk, rfl⟩
  have period := Obstruction.row_period hr
  have same : k % r.ell % fourGroups r = g % fourGroups r := by
    rw [Nat.mod_mod_of_dvd k (show fourGroups r ∣ r.ell from Nat.gcd_dvd_left _ _), hk]
  obtain ⟨y, word⟩ := words _ (Nat.mod_lt _ period.pos) same
  refine ⟨y, word.congr ?_⟩
  rw [← Int.ofNat_emod, ← Int.ofNat_emod, return_mod period.hit]

/-- At a site for which the full group count already divides b^4, the
four-digit test uses only representatives in that one group. -/
theorem Rotations.of_group (hr : r ∈ Obstruction.rows) (hg : g < r.groups)
    (div : r.groups ∣ r.b^4)
    (words : ∀ k < r.ell, k % r.groups = g → ∃ y : Nat → Nat, Upper r.b a ↑(2^k*r.x : Nat) y) :
    Rotations r g a := by
  have eq : fourGroups r = r.groups := Nat.dvd_antisymm (four_divides hr)
    (Nat.dvd_gcd (Obstruction.row_groups hr).2.1 div)
  intro k hk phase
  rw [eq, Nat.mod_eq_of_lt hg] at phase
  exact words k hk phase

theorem Rotations.small_peak (words : Rotations r g a) (hr : r ∈ Obstruction.rows) (ha : a ≤ 1) :
    SmallPeak r.b a (Group r g) := by
  intro c p lo hi x hc le seg ok phase init
  exact (words.checked hr).small_peak (Obstruction.row_radix hr).1 ha (class_rotates r g)
    hc le seg (group_in_class hr ok) phase init

end Classification.General.PeakWord
