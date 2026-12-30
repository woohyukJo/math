import Classification.General.LevelPair

/-!
The inverse is affine on all terminating subdivisions of the segment
chosen by LevelPair. The endpoints may have several representations.
Positive mass differences to a common higher level fix the inverse even
at the left endpoint, where the difference to itself vanishes.
-/

namespace Classification.General.InverseLine

open Mass LevelPair TerminatingLimit

variable {b C n i m j k a H R P Q : Nat} {z : Weight} {d p : Nat → Nat → Nat}

private theorem pad (hb : 2 ≤ b) (z : Weight) (hn : n ≤ H) (hR : H ≤ R) (hi : i ≤ b^n) :
    cumulative z b R (lift b R n i) =
      cumulative z b H (lift b H n i) * (geom z b)^(R-H) := by
  rw [cumulative_lift hb z (Nat.le_trans hn hR) hi, cumulative_lift hb z hn hi,
      Nat.mul_assoc, ← Nat.pow_add, show H-n+(R-H) = R-n by omega]

/-- Change to any other grid containing both levels and both clocks.
    The original witness depth need not be at most the requested depth. -/
theorem change_grid (eq : MassEq b z P Q d p n i m j R)
    (hb : 2 ≤ b) (hz : z.Valid) (inv : Inverse b C d p)
    (hi : Interior b n i) (hj : Interior b m j)
    (hn : n ≤ H) (hm : m ≤ H) (hu : d n i ≤ H) (hv : d m j ≤ H) :
    MassEq b z P Q d p n i m j H := by
  have left := Nat.le_of_lt hi.2
  have right := Nat.le_of_lt hj.2
  have start := inv.range n i hi
  have stop := inv.range m j hj
  refine ⟨hn, hm, hu, hv, ?_⟩
  rcases Nat.le_total R H with le | le
  · rw [pad hb z eq.level₂ le right, pad hb z eq.level₁ le left,
      pad hb z eq.clock₂ le stop, pad hb z eq.clock₁ le start, ← Nat.sub_mul,
      ← Nat.sub_mul, ← Nat.mul_assoc, ← Nat.mul_assoc, eq.delta]
  · have same := eq.delta
    rw [pad hb z hm le right, pad hb z hn le left, pad hb z hv le stop, pad hb z hu le start,
      ← Nat.sub_mul, ← Nat.sub_mul, ← Nat.mul_assoc, ← Nat.mul_assoc] at same
    exact Nat.mul_right_cancel (Nat.pow_pos (geom_pos hz (by omega))) same

theorem on_grid (hb : 2 ≤ b) (hz : z.Valid) (inv : Inverse b C d p)
    (law : Proportional b z P Q d p)
    (hi : Interior b n i) (hj : Interior b m j) (nm : n ≤ m) (lt : lift b m n i < j)
    (hm : m ≤ H) (hu : d n i ≤ H) (hv : d m j ≤ H) :
    MassEq b z P Q d p n i m j H := by
  obtain ⟨_, eq⟩ := law n i m j hi hj nm lt
  exact change_grid eq hb hz inv hi hj (Nat.le_trans nm hm) hm hu hv

theorem strict (hb : 2 ≤ b) (hz : z.Valid) (hq : 0 < Q) (inv : Inverse b C d p)
    (hi : Interior b n i) (hj : Interior b m j) (nm : n ≤ m) (lt : lift b m n i < j)
    (eq : MassEq b z P Q d p n i m j H) :
    0 < P ∧ lift b H (d n i) (p n i) < lift b H (d m j) (p m j) := by
  have bp : 0 < b := by omega
  have higher : lift b H n i < lift b H m j := by
    rw [← lift_lift nm eq.level₂ b i]
    exact Nat.mul_lt_mul_of_pos_right lt (Nat.pow_pos bp)
  have pos := Nat.mul_pos hq (Nat.sub_pos_of_lt (cumulative_strict hz bp higher
    (lift_le eq.level₂ (Nat.le_of_lt hj.2))))
  rw [eq.delta] at pos
  refine ⟨Nat.pos_of_mul_pos_right pos, ?_⟩
  have mass := Nat.sub_pos_iff_lt.mp (Nat.pos_of_mul_pos_left pos)
  exact Nat.lt_of_not_le fun back => Nat.not_le_of_gt mass
    (cumulative_mono hz bp back (lift_le eq.clock₁ (inv.range _ _ hi)))

/-- The same terminating level has the same inverse clock on every
    sufficiently fine grid, even with trailing zeros in the level index. -/
theorem same_clock (hb : 2 ≤ b) (hz : z.Valid) (hq : 0 < Q) (inv : Inverse b C d p)
    (law : Proportional b z P Q d p) (hi : Interior b n i) (hj : Interior b m j)
    (nm : n ≤ m) (same : lift b m n i = j) (hu : d n i ≤ H) (hv : d m j ≤ H) :
    lift b H (d n i) (p n i) = lift b H (d m j) (p m j) := by
  let l := m+1
  let x := next b m j l
  have ml : m < l := Nat.lt_succ_self _
  have hx : Interior b l x := next_interior hb hj ml
  have later : lift b l m j < x := Nat.lt_succ_self _
  have later' : lift b l n i < x := by
    rw [← lift_lift nm (Nat.le_of_lt ml), same]
    exact later
  let T := max H (max l (d l x))
  have ht : H ≤ T := Nat.le_max_left _ _
  have hl : l ≤ T := Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_right _ _)
  have hw : d l x ≤ T := Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_right _ _)
  have h₁ := on_grid hb hz inv law hi hx (by omega) later' hl (Nat.le_trans hu ht) hw
  have h₂ := on_grid hb hz inv law hj hx (by omega) later hl (Nat.le_trans hv ht) hw
  have delta := h₁.delta
  rw [← lift_lift nm (by omega : m ≤ T) b i, same, h₂.delta] at delta
  obtain ⟨hp, lt⟩ := strict hb hz hq inv hj hx (by omega) later h₂
  have mass := Nat.mul_left_cancel hp delta
  have bp : 0 < b := by omega
  have positive := cumulative_strict hz bp lt (lift_le hw (inv.range _ _ hx))
  have eqT : lift b T (d n i) (p n i) = lift b T (d m j) (p m j) :=
    Rigidity.cumulative_injective hb hz (lift_le h₁.clock₁ (inv.range _ _ hi))
      (lift_le h₂.clock₁ (inv.range _ _ hj)) (by omega)
  rw [← lift_lift hu ht, ← lift_lift hv ht] at eqT
  exact Nat.mul_right_cancel (Nat.pow_pos bp (n := T-H)) eqT

/-- The non-strict version includes identical output levels and also
    supplies the order of the two lifted clock values. -/
theorem weak (hb : 2 ≤ b) (hz : z.Valid) (hq : 0 < Q) (inv : Inverse b C d p)
    (law : Proportional b z P Q d p)
    (hi : Interior b n i) (hj : Interior b m j) (nm : n ≤ m) (le : lift b m n i ≤ j)
    (hm : m ≤ H) (hu : d n i ≤ H) (hv : d m j ≤ H) :
    MassEq b z P Q d p n i m j H ∧ lift b H (d n i) (p n i) ≤ lift b H (d m j) (p m j) := by
  rcases Nat.lt_or_eq_of_le le with lt | eq
  · have he := on_grid hb hz inv law hi hj nm lt hm hu hv
    exact ⟨he, Nat.le_of_lt (strict hb hz hq inv hi hj nm lt he).2⟩
  · have clock := same_clock hb hz hq inv law hi hj nm eq hu hv
    refine ⟨⟨Nat.le_trans nm hm, hm, hu, hv, ?_⟩, Nat.le_of_eq clock⟩
    rw [← lift_lift nm hm b i, eq, clock, Nat.sub_self, Nat.sub_self, Nat.mul_zero, Nat.mul_zero]

/-- The marked pair fixes the clock displacement of every intermediate
    point satisfying the same mass proportion. -/
theorem compare_cuts {y u x t : Nat}
    (hb : 2 ≤ b) (hz : z.Valid) (hp : 0 < P) (hq : 0 < Q)
    (hy : b^m ∣ y) (ey : y+b^m ≤ b^H) (hu : b^k ∣ u) (eu : u+b^k ≤ b^H)
    (hx : x ≤ b^m) (start : u ≤ t) (last : t ≤ b^H)
    (whole : Q * Rigidity.inc z b H y (b^m) = P * Rigidity.inc z b H u (b^k))
    (part : Q * Rigidity.inc z b H y x =
      P * (cumulative z b H t - cumulative z b H u)) :
    x*b^k = (t-u)*b^m := by
  have bp : 0 < b := by omega
  have le : Rigidity.inc z b H y x ≤ Rigidity.inc z b H y (b^m) :=
    Nat.sub_le_sub_right (cumulative_mono hz bp (Nat.add_le_add_left hx _) ey) _
  have small := Nat.mul_le_mul_left Q le
  rw [part, whole] at small
  have lower := Nat.le_of_mul_le_mul_left small hp
  have right : t ≤ u+b^k := by
    apply Nat.le_of_not_gt
    intro bad
    have high := cumulative_strict hz bp bad last
    have first := cumulative_mono hz bp (Nat.le_add_right u _) eu
    unfold Rigidity.inc at lower
    omega
  have bound : t-u ≤ b^k := by omega
  have localEq : Q * Rigidity.inc z b H y x = P * Rigidity.inc z b H u (t-u) := by
    rw [part, Rigidity.inc, Nat.add_sub_of_le start]
  apply Rigidity.equal_fractions hb hz hy ey hu eu hx bound
  apply Nat.mul_left_cancel hq
  rw [← Nat.mul_assoc, localEq, Nat.mul_left_comm Q, whole]
  ac_rfl

def index (b n i m a j : Nat) := lift b (m+a) n i + j

/-- A common clock grid of depth k+a for all subdivisions of depth a. -/
def clock (b : Nat) (d p : Nat → Nat → Nat) (n i k a j : Nat) :=
  lift b (k+a) (d n i) (p n i) + j

def threshold (b : Nat) (d : Nat → Nat → Nat) (n i m k a j : Nat) :=
  max (max (m+a) (k+a))
    (max (d m (next b n i m)) (d (m+a) (index b n i m a j)))

theorem inside (hb : 2 ≤ b) (pair : Pair b d p n i m k) (hj : j ≤ b^a) :
    Interior b (m+a) (index b n i m a j) := by
  have bp : 0 < b := by omega
  have low : 0 < lift b (m+a) n i :=
    Nat.mul_pos pair.least.interior.1 (Nat.pow_pos bp)
  have high := Nat.mul_lt_mul_of_pos_right pair.inside.2 (Nat.pow_pos bp (n := a))
  rw [← Nat.pow_add] at high
  have top := lift_next (Nat.le_of_lt pair.finer) (Nat.le_add_right m a) b i
  rw [Nat.add_sub_cancel_left] at top
  change next b n i m * b^((m+a)-m) = _ at top
  rw [Nat.add_sub_cancel_left] at top
  unfold index
  exact ⟨Nat.lt_add_right _ low, by omega⟩

theorem lift_index (hn : n ≤ m) (hm : m+a ≤ H) (b i j : Nat) :
    lift b H (m+a) (index b n i m a j) =
      lift b H n i + j*b^(H-(m+a)) := by
  rw [index, lift, Nat.add_mul, ← lift_lift (by omega : n ≤ m+a) hm b i]
  rfl

theorem lift_clock (pair : Pair b d p n i m k) (hk : k+a ≤ H) (j : Nat) :
    lift b H (k+a) (clock b d p n i k a j) =
      lift b H (d n i) (p n i) + j*b^(H-(k+a)) := by
  have hd := pair.step.finer
  rw [clock, lift, Nat.add_mul, ← lift_lift (by omega : d n i ≤ k+a) hk b (p n i)]
  rfl

/-- At each subdivision the output advances j steps on the depth m+a grid,
    and the clock advances exactly j steps on the depth k+a grid. -/
theorem affine (hb : 2 ≤ b) (hz : z.Valid) (hq : 0 < Q)
    (inv : Inverse b C d p) (law : Proportional b z P Q d p)
    (pair : Pair b d p n i m k) (hj : j ≤ b^a) (deep : threshold b d n i m k a j ≤ H) :
    let I := index b n i m a j
    lift b H (d (m+a) I) (p (m+a) I) =
      lift b H (d n i) (p n i) + j*b^(H-k-a) := by
  have bp : 0 < b := by omega
  let I := index b n i m a j
  have hI : Interior b (m+a) I := inside hb pair hj
  have hi := pair.least.interior
  have hn := pair.finer
  have hd := pair.step.finer
  unfold threshold at deep
  have hl : m+a ≤ H := by omega
  have hm : m ≤ H := by omega
  have hk : k+a ≤ H := by omega
  have hU : d m (next b n i m) ≤ H := by omega
  have hV : d (m+a) I ≤ H := by unfold I; omega
  have start : d n i ≤ H := by omega
  have old := on_grid hb hz inv law hi pair.inside (Nat.le_of_lt hn)
    (Nat.lt_succ_self _) hm start hU
  have hp := (strict hb hz hq inv hi pair.inside (Nat.le_of_lt hn)
    (Nat.lt_succ_self _) old).1
  obtain ⟨mid, le⟩ := weak hb hz hq inv law hi hI (by omega)
    (Nat.le_add_right _ j) hl start hV
  obtain ⟨ay, au, dy, du, ey, eu⟩ := pair.on_grid inv hm hU
  have full := old.delta
  rw [dy, du] at full
  have part := mid.delta
  have dx : lift b H (m+a) I = lift b H n i + j*b^(H-(m+a)) :=
    lift_index (Nat.le_of_lt hn) hl b i j
  rw [dx] at part
  have short : j*b^(H-(m+a)) ≤ b^(H-m) := by
    have bound := Nat.mul_le_mul_right (b^(H-(m+a))) hj
    rwa [← Nat.pow_add, show a+(H-(m+a)) = H-m by omega] at bound
  have alignedY := Nat.dvd_trans (Nat.pow_dvd_pow b (Nat.le_succ _)) ay
  have alignedU := Nat.dvd_trans (Nat.pow_dvd_pow b (Nat.le_succ _)) au
  have ratio := compare_cuts hb hz hp hq alignedY ey alignedU eu short le
    (lift_le hV (inv.range _ _ hI)) full part
  have eq : lift b H (d (m+a) I) (p (m+a) I) - lift b H (d n i) (p n i) =
      j*b^(H-k-a) := by
    apply Nat.mul_right_cancel (Nat.pow_pos bp (n := H-m))
    rw [← ratio, Nat.mul_assoc, Nat.mul_assoc, ← Nat.pow_add, ← Nat.pow_add,
      show H-(m+a)+(H-k) = H-k-a+(H-m) by omega]
  exact (Nat.add_sub_of_le le).symm.trans (congrArg (_ + ·) eq)

theorem affine_clock (hb : 2 ≤ b) (hz : z.Valid) (hq : 0 < Q)
    (inv : Inverse b C d p) (law : Proportional b z P Q d p)
    (pair : Pair b d p n i m k) (hj : j ≤ b^a) (deep : threshold b d n i m k a j ≤ H) :
    let I := index b n i m a j
    lift b H (d (m+a) I) (p (m+a) I) = lift b H (k+a) (clock b d p n i k a j) := by
  have eq := affine hb hz hq inv law pair hj deep
  unfold threshold at deep
  rw [lift_clock pair (by omega : k+a ≤ H), ← Nat.sub_sub]
  exact eq

theorem clock_bound (hb : 2 ≤ b) (inv : Inverse b C d p)
    (pair : Pair b d p n i m k) (hj : j ≤ b^a) :
    clock b d p n i k a j ≤ b^(k+a) := by
  have hd := pair.step.finer
  have bp : 0 < b := by omega
  have endLe : p n i*b^(k-d n i)+1 ≤ b^k := by
    apply Nat.le_of_mul_le_mul_right _ (Nat.pow_pos bp (n := d m (next b n i m)))
    rw [← pair.step.fraction, Nat.mul_comm (b^k)]
    exact Nat.mul_le_mul_right _ (inv.range m _ pair.inside)
  have full := Nat.mul_le_mul_right (b^a) endLe
  rw [Nat.succ_mul, Nat.mul_assoc, ← Nat.pow_add, ← Nat.pow_add,
    show k-d n i+a = k+a-d n i by omega] at full
  exact Nat.le_trans (Nat.add_le_add_left hj _) full

/-- Each numerator gains the same digit sum. There is no carry, including
    at the endpoint j = b^a, because both starting indices are aligned
    one digit more than the respective cell widths. -/
theorem digit_shifts (hb : 2 ≤ b) (pair : Pair b d p n i m k) (hj : j ≤ b^a) :
    digits b (index b n i m a j) = digits b i + digits b j ∧
    digits b (clock b d p n i k a j) = digits b (p n i) + digits b j := by
  have hn := pair.finer
  have hd := pair.step.finer
  exact ⟨digits_prefix hb _ _ _ (Nat.lt_of_le_of_lt hj (Nat.pow_lt_pow_of_lt hb (by omega))),
    digits_prefix hb _ _ _ (Nat.lt_of_le_of_lt hj (Nat.pow_lt_pow_of_lt hb (by omega)))⟩

theorem constant_difference (hb : 2 ≤ b) (hz : z.Valid) (hq : 0 < Q)
    (inv : Inverse b C d p) (law : Proportional b z P Q d p)
    (pair : Pair b d p n i m k) (hj : j ≤ b^a) :
    let I := index b n i m a j
    digits b I + digits b (p n i) = digits b i + digits b (p (m+a) I) := by
  have eq := congrArg (digits b) (affine_clock hb hz hq inv law pair hj (Nat.le_refl _))
  simp only [lift, digits_shift hb] at eq
  obtain ⟨out, time⟩ := digit_shifts hb pair hj
  dsimp only
  rw [out, eq, time]
  omega

variable {depth : Nat → Nat} {samples : Nat → Nat → Nat → Nat}

def Clocks (b : Nat) (d p : Nat → Nat → Nat) (depth : Nat → Nat)
    (samples : Nat → Nat → Nat → Nat) :=
  ∀ n i, Interior b n i → Converges b depth (samples n i) (d n i) (p n i)

/-- Transfer the limiting inverse clocks to the uniform mesh k+a. -/
theorem converges (hb : 2 ≤ b) (hz : z.Valid) (hq : 0 < Q)
    (inv : Inverse b C d p) (law : Proportional b z P Q d p)
    (pair : Pair b d p n i m k) (deep : Deep depth)
    (clocks : Clocks b d p depth samples) (a : Nat) :
    ∀ j ≤ b^a, Converges b depth (samples (m+a) (index b n i m a j))
      (k+a) (clock b d p n i k a j) := by
  intro j hj l
  have lim := clocks (m+a) _ (inside hb pair hj) l
  apply ((deep (threshold b d n i m k a j)).and lim).imp
  rintro t ⟨ht, close⟩
  change dist _ (lift b (depth t) (k+a) (clock b d p n i k a j)) ≤ _
  rw [← affine_clock hb hz hq inv law pair hj ht]
  exact close

private theorem eventually_all {N : Nat} {R : Nat → Nat → Prop}
    (h : ∀ j ≤ N, Eventually (R j)) :
    Eventually fun t => ∀ j ≤ N, R j t := by
  induction N with
  | zero =>
    apply (h 0 (Nat.le_refl _)).imp
    intro t ht j hj
    rwa [Nat.eq_zero_of_le_zero hj]
  | succ N ih =>
    have prev := ih (fun j hj => h _ (by omega))
    apply (prev.and (h _ (Nat.le_refl _))).imp
    intro t ht j hj
    rcases Nat.lt_or_eq_of_le hj with lt | rfl
    · exact ht.1 _ (by omega)
    · exact ht.2

/-- For each subdivision depth and precision, one sample threshold works
    at every cut of the segment, including both endpoints. -/
theorem simultaneous (hb : 2 ≤ b) (hz : z.Valid) (hq : 0 < Q)
    (inv : Inverse b C d p) (law : Proportional b z P Q d p)
    (pair : Pair b d p n i m k) (deep : Deep depth)
    (clocks : Clocks b d p depth samples) (a l : Nat) :
    Eventually fun t => ∀ j ≤ b^a,
      dist (samples (m+a) (index b n i m a j) t)
        (clock b d p n i k a j * b^(depth t-(k+a))) ≤ b^(depth t-l) :=
  eventually_all (fun j hj => converges hb hz hq inv law pair deep clocks a j hj l)

end Classification.General.InverseLine
