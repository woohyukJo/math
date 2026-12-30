import Classification.General.LevelCrossing

/-!
Arithmetic of a single barrier loss in SpeedB §2. Use the barrier
x + 4b ≥ bi + (b-B+4) for every b ≥ 11. The output y of each lower
update is signed, so a first negative output is not ruled out by fiat.
-/

namespace Classification.General.Barrier

variable {b B i x T k v u j q h : Nat} {y : Int}

/-- The deadline T has one fewer trailing zero than the spatial boundary
Z = b*T. The prefix p has nonzero units digit. -/
structure Carry (b k T : Nat) : Prop where
  order : 6 ≤ k
  base : 11 ≤ b
  «prefix» : ∃ p : Nat, 0 < p ∧ ¬ b ∣ p ∧ T = p*b^(k-1)

/-- A step below the line preserves the barrier. At distance four rows
the incoming barrier supplies the extra units-digit margin. -/
theorem preserve_below (hb : 11 ≤ b) (hB : min (b-2) ((b+1)/2+8) ≤ B)
    (below : x < b*i) (barrier : b*i + (b-B+4) ≤ x + 4*b)
    (step : (x : Int) + digits b x + B - digits b i ≤ y) :
    (↑(b*(i+1) : Nat) : Int) + ↑(b-B+4 : Nat) ≤ y + 4*(b : Int) := by
  have hp : 0 < b := by omega
  have hb2 : 2 ≤ b := by omega
  have hx := Nat.div_add_mod x b
  have hrem := Nat.mod_lt x hp
  have hi : x/b < i := (Nat.div_lt_iff_lt_mul hp).mpr (by rwa [Nat.mul_comm])
  have near : i ≤ x/b + 4 := by
    by_cases far : x/b + 5 ≤ i
    · have hmul := Nat.mul_le_mul_left b far
      rw [Nat.mul_add, Nat.mul_comm b 5] at hmul
      omega
    omega
  have cost := digits_add_le b (x/b) (i-x/b)
  rw [Nat.add_sub_of_le (Nat.le_of_lt hi), digits_small hb2 (i-x/b) (by omega)] at cost
  rw [digits_eq hb2 x] at step
  rw [Nat.mul_succ]
  by_cases last : i = x/b+4
  · have heq : b*i = b*(x/b)+4*b := by rw [last, Nat.mul_add, Nat.mul_comm b 4]
    omega
  · have hmul := Nat.mul_le_mul_left b (by omega : i ≤ x/b+3)
    rw [Nat.mul_add, Nat.mul_comm b 3] at hmul
    omega

private theorem div_mono {m n : Nat} (hp : 0 < b) (le : m ≤ n) : m/b ≤ n/b :=
  (Nat.le_div_iff_mul_le hp).mpr (Nat.le_trans (Nat.div_mul_le_self _ _) le)

/-- The first multiple of b^l after i, where l is the highest differing
digit of i and q. Both numbers still agree above that position. -/
theorem highest_boundary (hb : 2 ≤ b) (lt : i < q) :
    ∃ l p : Nat, 0 < p ∧ ¬ b ∣ p ∧ i < p*b^l ∧ p*b^l ≤ i+b^l ∧ p*b^l ≤ q ∧
      i / b^(l+1) = q / b^(l+1) ∧ digits b p ≤ digits b q := by
  have hp : 0 < b := by omega
  induction q using Nat.strongRecOn generalizing i with
  | ind q ih =>
    have hle := div_mono hp (Nat.le_of_lt lt)
    by_cases same : i/b = q/b
    · have middle : (i+1)/b = q/b :=
        Nat.le_antisymm (div_mono hp lt) (by rw [← same]; exact div_mono hp (Nat.le_succ _))
      have h1 := Nat.div_add_mod i b
      have h2 := Nat.div_add_mod (i+1) b
      have h3 := Nat.div_add_mod q b
      rw [same] at h1
      rw [middle] at h2
      have nonzero : 0 < (i+1)%b := by
        have := Nat.zero_le (i%b)
        omega
      refine ⟨0, i+1, Nat.succ_pos _, fun h => Nat.ne_of_gt nonzero
        (Nat.mod_eq_zero_of_dvd h), by simp, by simp, by simpa using lt,
        by simpa using same, ?_⟩
      rw [digits_eq hb (i+1), digits_eq hb q, middle]
      omega
    have smaller : q/b < q := Nat.div_lt_self (by omega) hb
    obtain ⟨l, p, pos, unit, after, close, before, eq, cost⟩ :=
      ih (q/b) smaller (i := i/b) (by omega)
    refine ⟨l+1, p, pos, unit, ?_, ?_, ?_, ?_, ?_⟩
    · rw [Nat.pow_succ, ← Nat.mul_assoc]
      exact (Nat.div_lt_iff_lt_mul hp).mp after
    · have h := Nat.mul_le_mul_right b close
      rw [Nat.add_mul] at h
      have := Nat.div_mul_le_self i b
      rw [Nat.pow_succ, ← Nat.mul_assoc]
      omega
    · rw [Nat.pow_succ, ← Nat.mul_assoc]
      exact (Nat.le_div_iff_mul_le hp).mp before
    · rw [Nat.div_div_eq_div_mul, Nat.div_div_eq_div_mul, ← Nat.pow_succ'] at eq
      exact eq
    · rw [digits_eq hb q]
      exact Nat.le_trans cost (Nat.le_add_right _ _)

private theorem decrement (hb : 2 ≤ b) {p : Nat} (hn : ¬ b ∣ p) :
    digits b (p-1) + 1 = digits b p := by
  have hp := Nat.emod_pos_of_not_dvd hn
  have hlt := Nat.mod_lt p (by omega : 0 < b)
  have he := Nat.div_add_mod p b
  rw [show p-1 = b*(p/b)+(p%b-1) by omega, digits_digit hb _ _ (by omega), digits_eq hb p]
  omega

theorem Carry.spatial (h : Carry b k T) :
    ∃ p : Nat, 0 < p ∧ ¬ b ∣ p ∧ T = p*b^(k-1) ∧ b*T = p*b^k := by
  obtain ⟨p, hp, hn, ht⟩ := h.prefix
  have hk := h.order
  refine ⟨p, hp, hn, ht, ?_⟩
  rw [ht, Nat.mul_left_comm b p, ← Nat.pow_succ', show (k-1).succ = k by omega]

theorem Carry.large (h : Carry b k T) : b^k ≤ b*T := by
  obtain ⟨p, hp, _, _, he⟩ := h.spatial
  rw [he]
  exact Nat.le_mul_of_pos_left _ hp

theorem Carry.aligned (h : Carry b k T) : b^k ∣ b*T := by
  obtain ⟨p, _, _, _, he⟩ := h.spatial
  exact ⟨p, he.trans (Nat.mul_comm _ _)⟩

/-- Every such carry interval precedes the simple target by at least one
full block of its own order. -/
theorem Carry.target (carry : Carry b k T) (_hq : 1 ≤ q) (hqb : q < b)
    (start : b*T ≤ x) (below : x < q*b^h) :
    k ≤ h ∧ b*T < q*b^h ∧ b^k ≤ q*b^h-b*T := by
  have hp : 0 < b := by have := carry.base; omega
  have room := Nat.lt_of_le_of_lt start below
  have before := Nat.lt_of_le_of_lt carry.large room
  have hk : k ≤ h := by
    by_cases gt : h < k
    · have hi := Nat.mul_lt_mul_of_pos_right hqb (Nat.pow_pos (n := h) hp)
      rw [← Nat.pow_succ'] at hi
      exact False.elim (Nat.not_le_of_gt (Nat.lt_trans before hi) (Nat.pow_le_pow_right hp gt))
    omega
  have hd := Nat.dvd_mul_left_of_dvd (Nat.pow_dvd_pow b hk) q
  exact ⟨hk, room, Nat.le_of_dvd (Nat.sub_pos_of_lt room) (Nat.dvd_sub hd carry.aligned)⟩

/-- In the first step from the line that breaks the barrier, the highest
differing place is at least six. The signed output lies below the carry
boundary with deficit smaller than (b-1)*k. -/
theorem carry_of_loss (hb : 11 ≤ b) (hB : min (b-2) ((b+1)/2+8) ≤ B)
    (above : b*i ≤ x) (step : (x : Int) + digits b x + B - digits b i ≤ y)
    (loss : y + 4*(b : Int) < ↑(b*(i+1) : Nat) + ↑(b-B+4 : Nat)) :
    ∃ k T : Nat, Carry b k T ∧ i < T ∧ T-i ≤ k ∧ T-i ≤ b^(k-1) ∧
      b*T ≤ x ∧ y < ↑(b*T : Nat) ∧ ↑(b*T : Nat)-1-y < ↑((b-1)*k) := by
  have hb2 : 2 ≤ b := by omega
  have hp : 0 < b := by omega
  have hi : i ≤ x/b := (Nat.le_div_iff_mul_le hp).mpr (by rwa [Nat.mul_comm])
  have hd := digits_eq hb2 x
  have hdiff : i < x/b := by
    by_cases same : i = x/b
    · rw [← same] at hd
      rw [Nat.mul_succ] at loss
      have := Nat.zero_le (x%b)
      omega
    omega
  obtain ⟨l, p, hpos, unit, later, near, bound, _, low⟩ := highest_boundary hb2 hdiff
  let T := p*b^l
  change i < T at later
  change T ≤ i + b^l at near
  have htx : b*T ≤ x := Nat.le_trans (Nat.mul_le_mul_left _ bound) (Nat.mul_div_le _ _)
  have paid := decrement hb2 unit
  have clock := digits_before_boundary hb2 hpos l (T-1-i) (by omega)
  rw [show p*b^l - 1 - (T-1-i) = i by change T - 1 - (T-1-i) = i; omega] at clock
  have hzero := Nat.zero_le (x%b)
  have rise : (↑(b*T : Nat) : Int) + 1 + B - ↑((b-1)*l) ≤ y := by omega
  have deadline := Nat.mul_le_mul_left b (show i+1 ≤ T from later)
  have order : 6 ≤ l+1 := by
    by_cases short : l ≤ 4
    · have := Nat.mul_le_mul_left (b-1) short
      omega
    omega
  have delay : T-i ≤ l+1 := by
    by_cases late : i+1+l ≤ T
    · have gap := Nat.mul_le_mul_left b late
      rw [Nat.mul_add b (i+1) l] at gap
      have := Nat.mul_le_mul_right l (Nat.sub_le b 1)
      omega
    omega
  refine ⟨l+1, T, ⟨order, hb, p, hpos, unit, rfl⟩, later, delay, ?_, htx, by omega, ?_⟩
  · rw [Nat.add_sub_cancel]
    omega
  · rw [Nat.mul_succ]
    omega

/-- The first loss itself cannot be a negative output. -/
theorem Carry.positive (carry : Carry b k T)
    (small : (↑(b*T : Nat) : Int)-1-y < ↑((b-1)*k)) : 0 < y := by
  have hk := carry.order
  have hb := carry.base
  have := Nat.le_trans (pow_margin (by omega : 2 ≤ b) (by omega : 0 < k)) carry.large
  omega

/-- The same spacing in clock units. -/
theorem Carry.deadline_gap (carry : Carry b k T) (hq : 1 ≤ q) (hqb : q < b)
    (start : b*T ≤ x) (below : x < q*b^h) :
    T + b^(k-1) ≤ q*b^(h-1) := by
  obtain ⟨hk, strict, space⟩ := carry.target hq hqb start below
  have order := carry.order
  have base := carry.base
  apply Nat.le_of_mul_le_mul_left (c := b) _ (by omega)
  rw [Nat.mul_add, ← Nat.pow_succ', show (k-1).succ = k by omega,
      Nat.mul_left_comm b q, ← Nat.pow_succ', show (h-1).succ = h by omega]
  omega

/-- Before the deadline the long common prefixes cancel completely.
The recurrence bounds the signed next deficit even when y is negative
or has already passed the carry boundary. -/
theorem Carry.before (carry : Carry b k T) (hv : v = b*T-1-x)
    (below : x < b*T) (small : v < b^k) (hu : 1 ≤ u) (fit : u ≤ b^(k-1))
    (clock : i+u = T) (step : (x : Int) + digits b x + B - digits b i ≤ y) :
    (↑(b*T : Nat) : Int)-1-y ≤ ↑(v + digits b v) - ↑(b-1 : Nat) - ↑B - ↑(digits b (u-1)) := by
  obtain ⟨p, hp, _, hT, hZ⟩ := carry.spatial
  have base := carry.base
  have order := carry.order
  have hb : 2 ≤ b := by omega
  have pos := digits_before_boundary hb hp k v small
  rw [← hZ, show b*T-1-v = x by omega] at pos
  have cost := digits_before_boundary hb hp (k-1) (u-1) (by omega)
  rw [← hT, show T-1-(u-1) = i by omega] at cost
  have length : (b-1)*(k-1) + (b-1) = (b-1)*k := by
    rw [← Nat.mul_succ, show (k-1).succ = k by omega]
  omega

/-- After the deadline the clock reads the new prefix and an ordinary
low field. This works for the whole first block after T. -/
theorem Carry.after_of_lt (carry : Carry b k T) (hv : v = b*T-1-x)
    (below : x < b*T) (small : v < b^k) (hj : j < b^(k-1))
    (step : (x : Int) + digits b x + B - digits b (T+j) ≤ y) :
    (↑(b*T : Nat) : Int)-1-y ≤ ↑(v + digits b v) - ↑((b-1)*k) + 1 - ↑B + ↑(digits b j) := by
  obtain ⟨p, hp, unit, hT, hZ⟩ := carry.spatial
  have base := carry.base
  have hb : 2 ≤ b := by omega
  have pos := digits_before_boundary hb hp k v small
  rw [← hZ, show b*T-1-v = x by omega] at pos
  have cost := digits_prefix hb p (k-1) j hj
  rw [← hT] at cost
  have prefixCost := decrement hb unit
  omega

theorem Carry.after (carry : Carry b k T) (hv : v = b*T-1-x)
    (below : x < b*T) (small : v < b^k) (hj : j ≤ 2)
    (step : (x : Int) + digits b x + B - digits b (T+j) ≤ y) :
    (↑(b*T : Nat) : Int)-1-y ≤ ↑(v + digits b v) - ↑((b-1)*k) + 1 - ↑B + ↑(digits b j) := by
  have base := carry.base
  have order := carry.order
  have limit := Nat.pow_le_pow_right (by omega : 0 < b) (by omega : 1 ≤ k-1)
  rw [Nat.pow_one] at limit
  exact carry.after_of_lt hv below small (by omega) step

end Classification.General.Barrier
