import Classification.General.WaitChain
import Classification.General.ReverseCeiling
import Classification.General.ShiftedPortion

/-!
The successive changes of shift in WeightedBridge §4. At shift
`U = b^p` the physical time has a one at each digit from p+1 through
h-1. The shifted clock is one full cell earlier.
-/
namespace Classification.General.ChangingShift

open WaitLevel

variable {b h p m Y E : Nat} {x : Int}

private def ones (b : Nat) : Nat → Nat
  | 0 => 0
  | n+1 => b*ones b n + 1

private theorem geometric (hb : 2 ≤ b) (n : Nat) : (b-1)*ones b n + 1 = b^n := by
  induction n with
  | zero => simp [ones]
  | succ n ih =>
    rw [ones, Nat.mul_add, Nat.mul_one, Nat.mul_left_comm,
      Nat.pow_succ', ← ih, Nat.mul_add, Nat.mul_one]
    omega

private theorem ones_unit (hb : 2 ≤ b) {n : Nat} (hn : 0 < n) :
    0 < ones b n ∧ ¬ b ∣ ones b n := by
  obtain ⟨m,rfl⟩ := Nat.exists_eq_add_one_of_ne_zero (by omega : n ≠ 0)
  rw [ones, Nat.dvd_iff_mod_eq_zero, Nat.mul_add_mod, Nat.mod_eq_of_lt hb]
  omega

/-- Physical time at which to reduce the shift of order p. -/
def clock (b h p : Nat) := ones b (h-(p+1))*b^(p+1)

/-- Time in the comparison shifted by the current cell width. -/
def shifted (b h p : Nat) := clock b h p - b^p

private theorem prefix_sum (hb : 2 ≤ b) (hm : m ≤ h) :
    (b-1)*(ones b (h-m)*b^m) + b^m = b^h := by
  have sum := congrArg (fun n => n*b^m) (geometric hb (h-m))
  dsimp only at sum
  rw [Nat.add_mul,Nat.one_mul,Nat.mul_assoc,Nat.pow_sub_mul_pow _ hm] at sum
  exact sum

theorem clock_sum (hb : 2 ≤ b) (hp : p+1 ≤ h) :
    (b-1)*clock b h p + b^(p+1) = b^h :=
  prefix_sum hb hp

theorem clock_first (b : Nat) (hh : 2 ≤ h) : clock b h (h-2) = b^(h-1) := by
  simp [clock, show h-2+1 = h-1 by omega, show h-(h-1) = 1 by omega, ones]

theorem clock_next (b : Nat) (pos : 1 ≤ p) (hp : p+1 ≤ h) :
    clock b h (p-1) = clock b h p + b^p := by
  unfold clock
  rw [show p-1+1 = p by omega, show h-p = (h-(p+1))+1 by omega,
    ones, Nat.add_mul, Nat.one_mul, Nat.pow_succ', Nat.mul_comm b (ones _ _),
    Nat.mul_assoc]

theorem clock_order (hb : 2 ≤ b) (hp : p+2 ≤ h) :
    Exact b (clock b h p) (p+1) := by
  have unit := ones_unit hb (by omega : 0 < h-(p+1))
  exact ⟨_,unit.1,unit.2,rfl⟩

/-- With digit zero the units digit, precisely the positions from
`p+1` through `h-1` contain a one. -/
theorem clock_digit (hb : 2 ≤ b) (hp : p+2 ≤ h) (j : Nat) :
    clock b h p / b^j % b = if p < j ∧ j < h then 1 else 0 := by
  have power : 0 < b^j := Nat.pow_pos (by omega)
  have total := clock_sum hb (by omega : p+1 ≤ h)
  by_cases low : j ≤ p
  · obtain ⟨q,hq⟩ := Nat.dvd_trans (Nat.pow_dvd_pow b (Nat.succ_le_succ low))
      (clock_order hb hp).dvd
    rw [if_neg (by omega),hq,Nat.pow_succ,Nat.mul_assoc,
      Nat.mul_div_cancel_left _ power,Nat.mul_mod_right]
  by_cases high : h ≤ j
  · have := Nat.pow_le_pow_right (by omega : 0 < b) high
    have := Nat.le_mul_of_pos_left (clock b h p) (by omega : 0 < b-1)
    have := Nat.pow_pos (n := p+1) (by omega : 0 < b)
    rw [if_neg (by omega),Nat.div_eq_of_lt (by omega),Nat.zero_mod]
  let q := ones b (h-j)
  have head : (b-1)*(q*b^j)+b^j = b^h := prefix_sum hb (by omega)
  have move := Nat.pow_le_pow_right (by omega : 0 < b) (by omega : p+1 ≤ j)
  have left : q ≤ clock b h p / b^j := (Nat.le_div_iff_mul_le power).mpr
    (Nat.le_of_mul_le_mul_left (by omega : (b-1)*(q*b^j) ≤ (b-1)*clock b h p) (by omega))
  have right : clock b h p / b^j < q+1 := by
    apply (Nat.div_lt_iff_lt_mul power).mpr
    apply Nat.lt_of_mul_lt_mul_left (a := b-1)
    rw [Nat.succ_mul,Nat.mul_add]
    have := Nat.le_mul_of_pos_left (b^j) (by omega : 0 < b-1)
    have := Nat.pow_pos (n := p+1) (by omega : 0 < b)
    omega
  rw [if_pos (by omega), show clock b h p / b^j = q by omega]
  unfold q
  rw [show h-j = h-j-1+1 by omega,ones,Nat.mul_add_mod,Nat.mod_eq_of_lt hb]

theorem clock_room (hb : 11 ≤ b) (hp : p+2 ≤ h) :
    clock b h p + b^p < b^h-b^(h-1) := by
  have sum := clock_sum (by omega : 2 ≤ b) (by omega : p+1 ≤ h)
  have lower := Nat.mul_le_mul_right (clock b h p) (by omega : 3 ≤ b-1)
  have unit := Nat.mul_lt_mul_of_pos_right (by omega : 3 < b)
    (Nat.pow_pos (n := p) (by omega : 0 < b))
  rw [← Nat.pow_succ'] at unit
  change 3*b^p < b^(p+1) at unit
  have high := Nat.mul_le_mul_right (b^(h-1)) (by omega : 3 ≤ b)
  rw [← Nat.pow_succ',show (h-1).succ = h by omega] at high
  omega

theorem clock_lower (hb : 2 ≤ b) (hp : p+2 ≤ h) :
    b^p < clock b h p :=
  Nat.lt_of_lt_of_le (Nat.pow_lt_pow_of_lt hb (Nat.lt_succ_self p))
    (clock_order hb hp).lower

theorem shifted_add (hb : 2 ≤ b) (hp : p+2 ≤ h) :
    shifted b h p + b^p = clock b h p :=
  Nat.sub_add_cancel (Nat.le_of_lt (clock_lower hb hp))

theorem shifted_pos (hb : 2 ≤ b) (hp : p+2 ≤ h) : 0 < shifted b h p :=
  Nat.sub_pos_of_lt (clock_lower hb hp)

theorem order_unique (hb : 2 ≤ b) (hm : Exact b Y m) (hp : Exact b Y p) : m = p := by
  rcases Nat.lt_trichotomy m p with lt|eq|lt
  · exact False.elim (hm.next hb (Nat.dvd_trans (Nat.pow_dvd_pow b lt) hp.dvd))
  · exact eq
  exact False.elim (hp.next hb (Nat.dvd_trans (Nat.pow_dvd_pow b lt) hm.dvd))

/-- One cell before any higher-order aligned endpoint the order is
exactly that of the cell. -/
theorem prior_order (hb : 2 ≤ b) (pos : 0 < E) (aligned : b^(p+1) ∣ E) :
    Exact b (E-b^p) p := by
  have old := Nat.le_of_dvd pos aligned
  have small : b^p < b^(p+1) := Nat.pow_lt_pow_of_lt hb (Nat.lt_succ_self p)
  have dvd := Nat.dvd_trans (Nat.pow_dvd_pow b (Nat.le_succ p)) aligned
  obtain ⟨k,le,order⟩ := Exact.of_dvd hb (by omega : 0 < E-b^p)
    (Nat.dvd_sub dvd (Nat.dvd_refl _))
  by_cases lt : p < k
  · have prev := Nat.dvd_trans (Nat.pow_dvd_pow b lt) order.dvd
    have eq := Nat.dvd_sub aligned prev
    rw [show E-(E-b^p) = b^p by omega] at eq
    have := Nat.le_of_dvd (Nat.pow_pos (by omega : 0 < b)) eq
    omega
  rwa [show k = p by omega] at order

theorem shifted_order (hb : 2 ≤ b) (hp : p+2 ≤ h) : Exact b (shifted b h p) p :=
  prior_order hb (Nat.lt_of_le_of_lt (Nat.zero_le _) (clock_lower hb hp)) (clock_order hb hp).dvd

/-- The coefficient boost in the shifted cell is exactly one copy of
the digit modulus. -/
theorem boosted (hb : 2 ≤ b) (hp : p+2 ≤ h) :
    Exact b (shifted b h p / b^p + 1) 1 := by
  obtain ⟨q,hq,unit,e⟩ := clock_order hb hp
  have eq := shifted_add hb hp
  rw [e,Nat.pow_succ',← Nat.mul_assoc] at eq
  have split : (shifted b h p / b^p + 1)*b^p = q*b*b^p := by
    rw [Nat.succ_mul,Nat.div_mul_cancel (shifted_order hb hp).dvd,eq]
  refine ⟨q,hq,unit,?_⟩
  rw [Nat.pow_one]
  exact Nat.eq_of_mul_eq_mul_right (Nat.pow_pos (by omega : 0 < b)) split

theorem boost_digits (hb : 2 ≤ b) (hp : p+2 ≤ h) {j : Nat} (hj : j < b^p) :
    digits b (shifted b h p + j) + 1 = digits b (clock b h p + j) + (b-1) := by
  let q := shifted b h p / b^p
  have exactQ : Exact b (q+1) 1 := boosted hb hp
  have diff := digits_pred hb exactQ.dvd (exactQ.next hb)
  have first : q*b^p = shifted b h p := Nat.div_mul_cancel (shifted_order hb hp).dvd
  have second : (q+1)*b^p = clock b h p := by
    rw [Nat.succ_mul,first,shifted_add hb hp]
  have start := digits_prefix hb q p j hj
  have finish := digits_prefix hb (q+1) p j hj
  rw [first] at start
  rw [second] at finish
  rw [Nat.add_sub_cancel, Nat.mul_one] at diff
  omega

theorem coefficient (hb : 2 ≤ b) (hp : p+2 ≤ h) (C : Int) :
    Matched.coefficient b (C+1) (clock b h p) (shifted b h p) =
      C + ↑(b-1 : Nat) := by
  have cost := boost_digits hb hp (Nat.pow_pos (by omega : 0 < b) : 0 < b^p)
  simp only [Nat.add_zero] at cost
  unfold Matched.coefficient
  omega

private theorem spacing {U a c : Nat} (lt : a < c) (da : U ∣ a) (dc : U ∣ c) :
    a+U ≤ c := by
  have := Nat.le_of_dvd (Nat.sub_pos_of_lt lt) (Nat.dvd_sub dc da)
  omega

/-- The low part of the clock below digit m has size at most
`b^m/(b-1)`. Clear the denominator in the resulting gap estimate. -/
theorem gap (hb : 3 ≤ b) (hp : p+2 ≤ h) (above : clock b h p < Y)
    (order : Exact b Y m) :
    (b-2)*b^m ≤ (b-1)*(Y-clock b h p) := by
  have hb2 : 2 ≤ b := by omega
  by_cases low : m ≤ p+1
  · have div := Nat.dvd_trans (Nat.pow_dvd_pow b low) (clock_order hb2 hp).dvd
    have := spacing above div order.dvd
    exact Nat.mul_le_mul (by omega) (by omega)
  have total := clock_sum hb2 (by omega : p+1 ≤ h)
  have split : (b-2)*b^m + b^m = (b-1)*b^m := by
    rw [← Nat.succ_mul,show (b-2).succ = b-1 by omega]
  rw [Nat.mul_sub]
  by_cases large : h ≤ m
  · have := Nat.pow_le_pow_right (by omega : 0 < b) large
    have := Nat.mul_le_mul_left (b-1) order.lower
    omega
  let M := ones b (h-m)*b^m
  have top : (b-1)*M+b^m = b^h := prefix_sum hb2 (by omega)
  have high := Nat.pow_le_pow_right (by omega : 0 < b) (by omega : p+1 ≤ m)
  have le : M ≤ clock b h p := Nat.le_of_mul_le_mul_left
    (by omega : (b-1)*M ≤ (b-1)*clock b h p) (by omega)
  have jump := spacing (Nat.lt_of_le_of_lt le above) (Nat.dvd_mul_left _ _) order.dvd
  have paid := Nat.mul_le_mul_left (b-1) jump
  rw [Nat.mul_add] at paid
  omega

/-- Every order at least three has a deficit allowance smaller than a
single cell of the immediately preceding order. -/
theorem room (hb : 11 ≤ b) (hm : 3 ≤ m) :
    1 + 5*((b-1)*m)/4 ≤ b^(m-1) := by
  have base : 2*1+4 ≤ b^1 := by rw [Nat.pow_one]; omega
  have grow := Reverse.power_affine (by omega : 2 ≤ b) (by decide : 0 < 1) base
    (by omega : 1 ≤ m-2)
  have big := Nat.mul_le_mul_left b (by omega : 2*m ≤ b^(m-2))
  rw [Nat.mul_left_comm, ← Nat.pow_succ', show (m-2).succ = m-1 by omega] at big
  have := Nat.mul_le_mul_right m (Nat.sub_le b 1)
  have := Nat.le_mul_of_pos_left m (by omega : 0 < b)
  omega

theorem gap_covers (hb : 11 ≤ b) (hp : p+2 ≤ h) (hm : 3 ≤ m)
    (above : clock b h p < Y) (order : Exact b Y m) :
    clock b h p + 1 + 5*((b-1)*m)/4 ≤ Y := by
  have lower := gap (by omega) hp above order
  have pay := Nat.le_mul_of_pos_left (b^m) (by omega : 0 < b-2)
  have upper := Nat.mul_le_mul_right (Y-clock b h p) (Nat.sub_le b 1)
  have full : b*b^(m-1) ≤ b*(Y-clock b h p) := by
    rw [← Nat.pow_succ',show (m-1).succ = m by omega]
    omega
  have := Nat.le_of_mul_le_mul_left full (by omega)
  have := room hb hm
  omega

theorem above_clock (hb : 11 ≤ b) (hp : p+2 ≤ h) (hm : 3 ≤ m)
    (above : clock b h p < Y) (order : Exact b Y m) (close : Close b Y m x) :
    (clock b h p : Int) ≤ x := by
  have := gap_covers hb hp hm above order
  unfold Close at close
  omega

/-- For a level adopted during the wait at I itself, the deficit
estimate still holds at I with its own order p+1. -/
theorem at_clock (hb : 11 ≤ b) (hp : p+2 ≤ h) (hm : 3 ≤ m)
    (above : clock b h p ≤ Y) (order : Exact b Y m) (close : Close b Y m x) :
    Close b (clock b h p) (p+1) x := by
  rcases Nat.eq_or_lt_of_le above with eq|lt
  · subst Y
    have same := order_unique (by omega) order (clock_order (by omega) hp)
    rwa [← same]
  have := above_clock hb hp hm lt order close
  unfold Close
  omega

/-- Even a one-step delay in the previous fast crossing leaves
strict room to launch before the next change of shift. -/
theorem next_room (hb : 11 ≤ b) (pos : 1 ≤ p) (hp : p+2 ≤ h) :
    clock b h p + b^(p-1) + 1 < clock b h (p-1) ∧
    clock b h p + 1 < shifted b h (p-1) := by
  have big := Nat.mul_le_mul_right (b^(p-1)) (by omega : 3 ≤ b)
  rw [← Nat.pow_succ',show (p-1).succ = p by omega] at big
  have := Nat.pow_pos (n := p-1) (by omega : 0 < b)
  unfold shifted
  rw [clock_next b pos (by omega : p+1 ≤ h)]
  omega

/-- There is no other multiple of the stride in the final half-open
cell before E. The exact order at its left endpoint is p. -/
theorem before_endpoint (hb : 2 ≤ b) (pos : 0 < E) (aligned : b^(p+1) ∣ E)
    (above : E-b^p ≤ Y) (below : Y < E) (hm : p ≤ m) (order : Exact b Y m) :
    Y = E-b^p ∧ m = p := by
  have dvd := Nat.dvd_trans (Nat.pow_dvd_pow b (Nat.le_succ p)) aligned
  have := spacing below (Nat.dvd_trans (Nat.pow_dvd_pow b hm) order.dvd) dvd
  have eq : Y = E-b^p := by omega
  subst Y
  exact ⟨rfl, order_unique hb order (prior_order hb pos aligned)⟩

/-- From the previous cell, either the next target is already met,
or the deficit can be repaired at the shifted launch clock. -/
theorem for_boost (hb : 11 ≤ b) (hp : p+2 ≤ h) (large : 3 ≤ p)
    (above : shifted b h p ≤ Y) (hm : p ≤ m) (order : Exact b Y m)
    (close : Close b Y m x) :
    (clock b h p : Int) ≤ x ∨ Close b (shifted b h p) p x := by
  have hb2 : 2 ≤ b := by omega
  have exactI := clock_order hb2 hp
  have small := clock_lower hb2 hp
  rcases Nat.lt_trichotomy Y (clock b h p) with lt|eq|gt
  · obtain ⟨same,rfl⟩ := before_endpoint hb2 (by omega) exactI.dvd above lt hm order
    rw [same] at close
    exact .inr close
  · subst Y
    have same := order_unique hb2 order exactI
    subst m
    have cost := room hb (by omega : 3 ≤ p+1)
    rw [Nat.add_sub_cancel] at cost
    have add := shifted_add hb2 hp
    right
    unfold Close at *
    omega
  exact .inl (above_clock hb hp (by omega) gt order close)

theorem close_for_boost (hb : 11 ≤ b) (hp : p+2 ≤ h) (large : 3 ≤ p)
    (above : shifted b h p ≤ Y) (hm : p ≤ m) (order : Exact b Y m)
    (close : Close b Y m x) : Close b (shifted b h p) p x := by
  rcases for_boost hb hp large above hm order close with hit|ready
  · have := shifted_add (by omega : 2 ≤ b) hp
    unfold Close
    omega
  exact ready

/-! The two possible final times. -/

theorem short_order (hb : 2 ≤ b) (hh : 1 ≤ h) :
    Exact b (b^h-b^(h-1)) (h-1) := by
  have eq : (b-1)*b^(h-1) = b^h-b^(h-1) := by
    rw [Nat.sub_mul, Nat.one_mul, ← Nat.pow_succ', show (h-1).succ = h by omega]
  rw [← eq]
  exact Exact.simple (by omega) (by omega)

theorem short_prior_order (hb : 2 ≤ b) (hp : p+2 ≤ h) :
    Exact b (b^h-b^(h-1)-b^p) p := by
  have high := short_order hb (by omega : 1 ≤ h)
  exact prior_order hb (Nat.lt_of_lt_of_le (Nat.pow_pos (by omega)) high.lower)
    (Nat.dvd_trans (Nat.pow_dvd_pow b (by omega : p+1 ≤ h-1)) high.dvd)

theorem top_prior_order (hb : 2 ≤ b) (hp : p+1 ≤ h) :
    Exact b (b^h-b^p) p :=
  prior_order hb (Nat.pow_pos (by omega)) (Nat.pow_dvd_pow b hp)

/-- At the full endpoint the watched level can only be the start of
the last cell, so the loss depends solely on the fixed shift. -/
theorem finish_top (hb : 2 ≤ b) (hp : p+1 ≤ h)
    (above : b^h-b^p ≤ Y) (below : Y < b^h) (hm : p ≤ m)
    (order : Exact b Y m) (close : Close b Y m x) :
    Close b (b^h-b^p) p x := by
  obtain ⟨rfl,rfl⟩ := before_endpoint hb (Nat.pow_pos (by omega))
    (Nat.pow_dvd_pow _ hp) above below hm order
  exact close

/-- The penultimate endpoint is divisible by every stride that can
occur below the top. Higher watched levels leave a whole such stride. -/
theorem above_short (hb : 11 ≤ b) (hh : 1 ≤ h) (hm : 3 ≤ m)
    (above : b^h-b^(h-1) < Y) (below : Y < b^h) (order : Exact b Y m)
    (close : Close b Y m x) : ↑(b^h-b^(h-1) : Nat) ≤ x := by
  have lt : m < h := by
    by_cases le : h ≤ m
    · have := Nat.pow_le_pow_right (by omega : 0 < b) le
      have := order.lower
      omega
    omega
  have dvd := (short_order (by omega : 2 ≤ b) hh).dvd
  have div := Nat.dvd_trans (Nat.pow_dvd_pow b (by omega : m ≤ h-1)) dvd
  have := spacing above div order.dvd
  have := room hb hm
  have := Nat.pow_le_pow_right (by omega : 0 < b) (Nat.sub_le m 1)
  unfold Close at close
  omega

theorem finish_short (hb : 11 ≤ b) (hp : p+2 ≤ h) (large : 3 ≤ p)
    (above : b^h-b^(h-1)-b^p ≤ Y) (below : Y < b^h) (hm : p ≤ m)
    (order : Exact b Y m) (close : Close b Y m x) :
    Close b (b^h-b^(h-1)-b^p) p x ∨ Close b (b^h-b^(h-1)) (h-1) x := by
  have hb2 : 2 ≤ b := by omega
  have high := short_order hb2 (by omega : 1 ≤ h)
  rcases Nat.lt_trichotomy Y (b^h-b^(h-1)) with lt|eq|gt
  · have pos := Nat.lt_of_lt_of_le (Nat.pow_pos (by omega)) high.lower
    have div := Nat.dvd_trans (Nat.pow_dvd_pow b (by omega : p+1 ≤ h-1)) high.dvd
    obtain ⟨rfl,rfl⟩ := before_endpoint hb2 pos div above lt hm order
    exact .inl close
  · subst Y
    have eq := order_unique hb2 order high
    subst m
    exact .inr close
  have := above_short hb (by omega) (by omega) gt below order close
  right
  unfold Close
  omega

/-- Fixed loss at the full endpoint when the last shift is b^p. -/
def loss (b p : Nat) := b^p + 1 + 5*((b-1)*p)/4

theorem top_bound (hb : 2 ≤ b) (hp : p+1 ≤ h)
    (above : b^h-b^p ≤ Y) (below : Y < b^h) (hm : p ≤ m)
    (order : Exact b Y m) (close : Close b Y m x) :
    ↑(b^h : Nat) ≤ x + loss b p := by
  have := finish_top hb hp above below hm order close
  unfold Close at this
  unfold loss
  omega

/-- The last short wait fits the allowance required for the next
left entrance as soon as H covers the fixed loss. -/
theorem short_bound (hb : 11 ≤ b) (hp : p+2 ≤ h) (large : 3 ≤ p)
    (fit : loss b p ≤ (b-1)*h)
    (above : b^h-b^(h-1)-b^p ≤ Y) (below : Y < b^h) (hm : p ≤ m)
    (order : Exact b Y m) (close : Close b Y m x) :
    2*↑(b^h-b^(h-1) : Nat) ≤ 2*x + 3*↑((b-1)*h : Nat) := by
  rcases finish_short hb hp large above below hm order close with under|high
  · unfold Close at under
    unfold loss at fit
    omega
  have := Nat.mul_le_mul_left (b-1) (Nat.sub_le h 1)
  have := Nat.le_mul_of_pos_left h (by omega : 0 < b-1)
  unfold Close at high
  omega

/-! Forms accepting the end of a wait chain directly. -/

variable {A : Int} {K P : Nat}

theorem boost_of_wait (hb : 11 ≤ b) (hp : p+2 ≤ h) (large : 3 ≤ p)
    (ready : WaitLevel.Ready b A K) (hk : K ≤ p)
    (w : InWait b (shifted b h p) p P (shifted b h p) A x) :
    Close b (shifted b h p) p x := by
  obtain ⟨_,Y,m,ge,_,hm,order,close⟩ := InWait.finish (X := fun _ => x) ready hk w
  exact close_for_boost hb hp large ge hm order close

theorem top_of_wait (hb : 2 ≤ b) (hp : p+1 ≤ h)
    (ready : WaitLevel.Ready b A K) (hk : K ≤ p)
    (w : InWait b (b^h-b^p) p (b^h) (b^h-b^p) A x) :
    ↑(b^h : Nat) ≤ x + loss b p := by
  obtain ⟨_,Y,m,ge,lt,hm,order,close⟩ := InWait.finish (X := fun _ => x) ready hk w
  exact top_bound hb hp ge lt hm order close

theorem short_of_wait (hb : 11 ≤ b) (hp : p+2 ≤ h) (large : 3 ≤ p)
    (fit : loss b p ≤ (b-1)*h) (ready : WaitLevel.Ready b A K) (hk : K ≤ p)
    (w : InWait b (b^h-b^(h-1)-b^p) p (b^h) (b^h-b^(h-1)-b^p) A x) :
    2*↑(b^h-b^(h-1) : Nat) ≤ 2*x + 3*↑((b-1)*h : Nat) := by
  obtain ⟨_,Y,m,ge,lt,hm,order,close⟩ := InWait.finish (X := fun _ => x) ready hk w
  exact short_bound hb hp large fit ge lt hm order close

end Classification.General.ChangingShift
