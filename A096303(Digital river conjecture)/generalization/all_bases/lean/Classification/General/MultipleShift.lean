import Classification.General.ChangingShift
import Classification.General.LeftLaunch

/-!
The integer shifts of CenteredCells §6.1. The times of the changes
are independent of d. For a shift d*b^p, every watched level in the
last d cells before a higher-order endpoint has order exactly p.
-/
namespace Classification.General.MultipleShift

open ChangingShift WaitLevel

variable {b h p d m E Y : Nat} {x : Int}

def offset (b h p d : Nat) := clock b h p - d*b^p

theorem width_lt (hb : 2 ≤ b) (small : d < b) (p : Nat) : d*b^p < b^(p+1) := by
  rw [Nat.pow_succ']
  exact Nat.mul_lt_mul_of_pos_right small (Nat.pow_pos (by omega))

theorem offset_add (hb : 2 ≤ b) (hp : p+2 ≤ h) (small : d < b) :
    offset b h p d + d*b^p = clock b h p :=
  Nat.sub_add_cancel (Nat.le_trans (Nat.le_of_lt (width_lt hb small p))
    (clock_order hb hp).lower)

theorem offset_pos (hb : 2 ≤ b) (hp : p+2 ≤ h) (small : d < b) :
    0 < offset b h p d :=
  Nat.sub_pos_of_lt (Nat.lt_of_lt_of_le (width_lt hb small p) (clock_order hb hp).lower)

theorem before_order (hb : 2 ≤ b) (small : d < b) (aligned : b^(p+1) ∣ E)
    (ge : E-d*b^p ≤ Y) (lt : Y < E) (hm : p ≤ m) (order : Exact b Y m) : m = p := by
  by_cases high : p < m
  · have dvd := Nat.dvd_trans (Nat.pow_dvd_pow b (show p+1 ≤ m from high)) order.dvd
    have := Nat.le_of_dvd (Nat.sub_pos_of_lt lt) (Nat.dvd_sub aligned dvd)
    have := width_lt hb small p
    omega
  omega

theorem prior_order (hb : 2 ≤ b) (hd : 1 ≤ d) (small : d < b) (pos : 0 < E)
    (aligned : b^(p+1) ∣ E) : Exact b (E-d*b^p) p := by
  have le := Nat.le_of_dvd pos aligned
  have lt := width_lt hb small p
  have width := Nat.mul_pos hd (Nat.pow_pos (n := p) (by omega : 0 < b))
  have div := Nat.dvd_trans (Nat.pow_dvd_pow b (Nat.le_succ p)) aligned
  obtain ⟨m,hm,ord⟩ := Exact.of_dvd hb (by omega : 0 < E-d*b^p)
    (Nat.dvd_sub div (Nat.dvd_mul_left _ d))
  have eq := before_order hb small aligned (Nat.le_refl _) (by omega) hm ord
  rwa [eq] at ord

theorem offset_order (hb : 2 ≤ b) (hp : p+2 ≤ h) (hd : 1 ≤ d) (small : d < b) :
    Exact b (offset b h p d) p :=
  prior_order hb hd small (Nat.lt_of_le_of_lt (Nat.zero_le _) (clock_lower hb hp))
    (clock_order hb hp).dvd

theorem top_prior_order (hb : 2 ≤ b) (hp : p+1 ≤ h) (hd : 1 ≤ d) (small : d < b) :
    Exact b (b^h-d*b^p) p :=
  prior_order hb hd small (Nat.pow_pos (by omega)) (Nat.pow_dvd_pow b hp)

theorem short_prior_order (hb : 2 ≤ b) (hp : p+2 ≤ h) (hd : 1 ≤ d) (small : d < b) :
    Exact b (b^h-b^(h-1)-d*b^p) p := by
  have ord := short_order hb (by omega : 1 ≤ h)
  exact prior_order hb hd small (Nat.lt_of_lt_of_le (Nat.pow_pos (by omega)) ord.lower)
    (Nat.dvd_trans (Nat.pow_dvd_pow b (by omega : p+1 ≤ h-1)) ord.dvd)

private theorem split (hb : 2 ≤ b) (small : d < b) {q : Nat} (pos : 0 < q)
    (eq : clock b h p = q*b^(p+1)) :
    offset b h p d = (q-1)*b^(p+1) + (b-d)*b^p := by
  have lt := width_lt hb small p
  have big := Nat.le_mul_of_pos_left (b^(p+1)) pos
  have rem : (b-d)*b^p = b^(p+1)-d*b^p := by
    rw [Nat.sub_mul,Nat.pow_succ']
  rw [offset,eq,rem,Nat.sub_mul,Nat.one_mul]
  omega

/-- The leading unshifted prefix ends in a nonzero digit. Decrease
that digit once, then put b-d in the next position. -/
theorem offset_digits (hb : 2 ≤ b) (hp : p+2 ≤ h) (hd : 1 ≤ d) (small : d < b) :
    digits b (offset b h p d) + d = digits b (clock b h p) + (b-1) := by
  obtain ⟨q,pos,unit,eq⟩ := clock_order hb hp
  have dec := digits_pred hb (x := q) (r := 0) (by simp) (by simpa using unit)
  rw [split hb small pos eq, digits_prefix hb _ _ _ (width_lt hb (by omega : b-d < b) p),
    digits_shift hb, digits_small hb (b-d) (by omega), eq, digits_shift hb]
  omega

theorem coefficient (hb : 2 ≤ b) (hp : p+2 ≤ h) (hd : 1 ≤ d) (small : d < b) (C : Int) :
    Matched.coefficient b (C+d) (clock b h p) (offset b h p d) = C+↑(b-1 : Nat) := by
  have := offset_digits hb hp hd small
  unfold Matched.coefficient
  omega

/-- The spatial excess may occupy d cells. Even its leading digit
does not carry past the digit b-d of the offset. -/
theorem digits_offset_add (hb : 2 ≤ b) (hp : p+2 ≤ h) (hd : 1 ≤ d) (small : d < b)
    {v : Nat} (hv : v < d*b^p) :
    digits b (offset b h p d + v) = digits b (offset b h p d) + digits b v := by
  obtain ⟨q,pos,_,eq⟩ := clock_order hb hp
  have bound : (b-d)*b^p+v < b^(p+1) := by
    have w := Nat.add_lt_add_left hv ((b-d)*b^p)
    rw [← Nat.add_mul,Nat.sub_add_cancel (Nat.le_of_lt small),← Nat.pow_succ'] at w
    exact w
  rw [split hb small pos eq, Nat.add_assoc, digits_prefix hb _ _ _ bound,
    LeftLaunch.digits_above hb small hv,
    digits_prefix hb _ _ _ (width_lt hb (by omega : b-d < b) p),
    digits_shift hb, digits_small hb (b-d) (by omega),Nat.add_assoc]

/-- The extra step in the fast estimate is still inside the same
time cell. The next change leaves room for an entire smaller cell. -/
theorem fast_room (hb : 2 ≤ b) (pos : 1 ≤ p) (small : d+2 ≤ b) :
    d*b^(p-1)+1 < b^p ∧ b^(p-1)+d*b^(p-1) ≤ b^p := by
  have le := Nat.mul_le_mul_right (b^(p-1)) small
  rw [Nat.add_mul, ← Nat.pow_succ', show (p-1).succ = p by omega] at le
  have := Nat.pow_pos (n := p-1) (by omega : 0 < b)
  omega

theorem next_room (hb : 11 ≤ b) (pos : 1 ≤ p) (hp : p+2 ≤ h) (small : d ≤ 2) :
    clock b h p + d*b^(p-1) + 1 < clock b h (p-1) ∧
    clock b h p + b^(p-1) ≤ offset b h (p-1) d := by
  have := fast_room (by omega : 2 ≤ b) pos (by omega : d+2 ≤ b)
  unfold offset
  rw [clock_next b pos (by omega : p+1 ≤ h)]
  omega

theorem for_boost (hb : 11 ≤ b) (hp : p+2 ≤ h) (large : 3 ≤ p)
    (hd : 1 ≤ d) (small : d < b)
    (above : offset b h p d ≤ Y) (hm : p ≤ m) (order : Exact b Y m)
    (close : Close b Y m x) :
    (clock b h p : Int) ≤ x ∨ Close b (offset b h p d) p x := by
  have hb2 : 2 ≤ b := by omega
  have exactI := clock_order hb2 hp
  rcases Nat.lt_trichotomy Y (clock b h p) with lt|eq|gt
  · have same := before_order hb2 small exactI.dvd above lt hm order
    subst m
    right
    unfold Close at *
    omega
  · subst Y
    have same := order_unique hb2 order exactI
    subst m
    have cost := room hb (by omega : 3 ≤ p+1)
    rw [Nat.add_sub_cancel] at cost
    have := Nat.le_mul_of_pos_left (b^p) hd
    have := offset_add hb2 hp small
    right
    unfold Close at *
    omega
  exact .inl (above_clock hb hp (by omega) gt order close)

theorem close_for_boost (hb : 11 ≤ b) (hp : p+2 ≤ h) (large : 3 ≤ p)
    (hd : 1 ≤ d) (small : d < b)
    (above : offset b h p d ≤ Y) (hm : p ≤ m) (order : Exact b Y m)
    (close : Close b Y m x) : Close b (offset b h p d) p x := by
  rcases for_boost hb hp large hd small above hm order close with hit|ready
  · have := offset_add (by omega : 2 ≤ b) hp small
    unfold Close
    omega
  exact ready

/-- Fixed endpoint error for d cells at the final shift. -/
def loss (b p d : Nat) := d*b^p + 1 + 5*((b-1)*p)/4

theorem prior_bound (hb : 2 ≤ b) (small : d < b) (aligned : b^(p+1) ∣ E)
    (above : E-d*b^p ≤ Y) (below : Y < E) (hm : p ≤ m)
    (order : Exact b Y m) (close : Close b Y m x) :
    (E : Int) ≤ x + loss b p d := by
  have same := before_order hb small aligned above below hm order
  subst m
  unfold Close at close
  unfold loss
  omega

theorem top_bound (hb : 2 ≤ b) (hp : p+1 ≤ h) (small : d < b)
    (above : b^h-d*b^p ≤ Y) (below : Y < b^h) (hm : p ≤ m)
    (order : Exact b Y m) (close : Close b Y m x) :
    ↑(b^h : Nat) ≤ x + loss b p d :=
  prior_bound hb small (Nat.pow_dvd_pow _ hp) above below hm order close

/-- In the penultimate block the order at the endpoint is h-1.
This sharper form also supplies the initial condition for a launch
from that same cut. -/
theorem short_close (hb : 11 ≤ b) (hp : p+2 ≤ h) (large : 3 ≤ p)
    (small : d < b) (fit : loss b p d ≤ (b-1)*h)
    (above : b^h-b^(h-1)-d*b^p ≤ Y) (below : Y < b^h) (hm : p ≤ m)
    (order : Exact b Y m) (close : Close b Y m x) :
    Close b (b^h-b^(h-1)) (h-1) x := by
  have hb2 : 2 ≤ b := by omega
  have high := short_order hb2 (by omega : 1 ≤ h)
  by_cases low : Y < b^h-b^(h-1)
  · have aligned := Nat.dvd_trans (Nat.pow_dvd_pow b (by omega : p+1 ≤ h-1)) high.dvd
    have bound := prior_bound hb2 small aligned above low hm order close
    have le := Nat.mul_le_mul_left (b-1) (by omega : 4*h ≤ 5*(h-1))
    rw [Nat.mul_left_comm (b-1) 4, Nat.mul_left_comm (b-1) 5] at le
    unfold Close
    omega
  have lt : m < h := by
    by_cases le : h ≤ m
    · have := Nat.pow_le_pow_right (by omega : 0 < b) le
      have := order.lower
      omega
    omega
  have := Nat.mul_le_mul_left (b-1) (by omega : m ≤ h-1)
  unfold Close at *
  omega

theorem short_bound (hb : 11 ≤ b) (hp : p+2 ≤ h) (large : 3 ≤ p)
    (small : d < b) (fit : loss b p d ≤ (b-1)*h)
    (above : b^h-b^(h-1)-d*b^p ≤ Y) (below : Y < b^h) (hm : p ≤ m)
    (order : Exact b Y m) (close : Close b Y m x) :
    2*↑(b^h-b^(h-1) : Nat) ≤ 2*x + 3*↑((b-1)*h : Nat) := by
  have high := short_close hb hp large small fit above below hm order close
  have := Nat.mul_le_mul_left (b-1) (Nat.sub_le h 1)
  have := Nat.le_mul_of_pos_left h (by omega : 0 < b-1)
  unfold Close at high
  omega

variable {A : Int} {K P : Nat}

theorem boost_of_wait (hb : 11 ≤ b) (hp : p+2 ≤ h) (large : 3 ≤ p)
    (hd : 1 ≤ d) (small : d < b) (ready : WaitLevel.Ready b A K) (hk : K ≤ p)
    (w : InWait b (offset b h p d) p P (offset b h p d) A x) :
    Close b (offset b h p d) p x := by
  obtain ⟨_,Y,m,ge,_,hm,order,close⟩ := InWait.finish (X := fun _ => x) ready hk w
  exact close_for_boost hb hp large hd small ge hm order close

theorem top_of_wait (hb : 2 ≤ b) (hp : p+1 ≤ h) (small : d < b)
    (ready : WaitLevel.Ready b A K) (hk : K ≤ p)
    (w : InWait b (b^h-d*b^p) p (b^h) (b^h-d*b^p) A x) :
    ↑(b^h : Nat) ≤ x + loss b p d := by
  obtain ⟨_,Y,m,ge,lt,hm,order,close⟩ := InWait.finish (X := fun _ => x) ready hk w
  exact top_bound hb hp small ge lt hm order close

theorem short_of_wait (hb : 11 ≤ b) (hp : p+2 ≤ h) (large : 3 ≤ p)
    (small : d < b) (fit : loss b p d ≤ (b-1)*h)
    (ready : WaitLevel.Ready b A K) (hk : K ≤ p)
    (w : InWait b (b^h-b^(h-1)-d*b^p) p (b^h) (b^h-b^(h-1)-d*b^p) A x) :
    Close b (b^h-b^(h-1)) (h-1) x ∧
      2*↑(b^h-b^(h-1) : Nat) ≤ 2*x + 3*↑((b-1)*h : Nat) := by
  obtain ⟨_,Y,m,ge,lt,hm,order,close⟩ := InWait.finish (X := fun _ => x) ready hk w
  exact ⟨short_close hb hp large small fit ge lt hm order close,
    short_bound hb hp large small fit ge lt hm order close⟩

end Classification.General.MultipleShift
