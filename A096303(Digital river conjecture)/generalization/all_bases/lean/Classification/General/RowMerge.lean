import Classification.General.Digits

/-! The increasing rows of FiniteBridge, §4. One translation can make
two congruent offsets meet at the next update. A finite family can be
merged by translating only at rows having no other occurrence. -/
namespace Classification.General

variable {b : Nat}

private theorem gap_dvd {D x y : Nat} (h : x % D = y % D) (hle : x ≤ y) :
    D ∣ y - x := by
  have hx := Nat.mod_add_div x D
  have hy := Nat.mod_add_div y D
  rw [show y - x = D*(y/D) - D*(x/D) by omega]
  exact Nat.dvd_sub (Nat.dvd_mul_right _ _) (Nat.dvd_mul_right _ _)

private theorem carry_power_bound (hb : 2 ≤ b) (k : Nat) : (b-1)*k < b^k := by
  induction k with
  | zero => simp
  | succ k ih =>
    have h := Nat.le_mul_of_pos_left (b-1) (Nat.pow_pos (n := k) (by omega : 0 < b))
    have eq : b^k*b = b^k*(b-1)+b^k := by
      rw [← Nat.mul_succ, show (b-1).succ = b by omega]
    rw [Nat.pow_succ, eq, Nat.mul_succ]
    omega

/-- The upper input is `x+(t+1)`. Choose the carry length so the lost
digit sum exactly cancels the gap. The leading block `b*x+1` guarantees
that the required translation is nonnegative and the units digit is one. -/
theorem carry_gap (hb : 2 ≤ b) (x t : Nat) (hd : b-1 ∣ t+1) :
    ∃ L : Nat, b-1 ∣ L ∧ step b 1 (x+L) = step b 1 (x+(t+1)+L) := by
  have hd' : b-1 ∣ digits b t + 1 := by
    apply Nat.dvd_of_mod_eq_zero
    rw [← Nat.mod_add_mod, digits_mod hb, Nat.mod_add_mod, Nat.mod_eq_zero_of_dvd hd]
  obtain ⟨k, hk⟩ := Nat.dvd_add hd hd'
  have ht : t+1 < b^k := by
    have := carry_power_bound hb k
    omega
  let U := (b*x+1)*b^k
  have hu : x+1 ≤ U := by
    have hx := Nat.le_mul_of_pos_left x (by omega : 0 < b)
    exact Nat.le_trans (by omega : x+1 ≤ b*x+1) (Nat.le_mul_of_pos_right _ (by omega))
  have hγ := digits_digit hb x 1 (by omega)
  have hm : (x+1) % (b-1) = U % (b-1) := by
    rw [← digits_mod hb U, digits_shift hb, hγ, ← Nat.mod_add_mod (digits b x),
        digits_mod hb, Nat.mod_add_mod]
  let L := U - (x+1)
  refine ⟨L, gap_dvd hm hu, ?_⟩
  have hd0 : digits b (b*x) = digits b x := by
    simpa using digits_digit hb x 0 (by omega)
  have hc : digits b (b^k-1) = (b-1)*k := by
    simpa [digits_zero] using digits_complement hb k 0 (by omega)
  have hlow : digits b (U-1) = digits b x + (b-1)*k := by
    have eq : U-1 = b*x*b^k + (b^k-1) := by
      unfold U
      rw [Nat.succ_mul]
      omega
    rw [eq, digits_prefix hb _ k _ (by omega), hd0, hc]
  have hhigh : digits b (U+t) = digits b x + 1 + digits b t := by
    rw [digits_prefix hb _ k _ (by omega), hγ]
  rw [show x+L = U-1 by unfold L; omega, show x+(t+1)+L = U+t by unfold L; omega,
      step, step, hlow, hhigh]
  omega

/-- A common translation by a multiple of `b-1` joins the given pair
after one further application of `step b 1`. -/
theorem single_carry (hb : 2 ≤ b) {x y : Nat} (h : x % (b-1) = y % (b-1)) :
    ∃ L : Nat, b-1 ∣ L ∧ step b 1 (x+L) = step b 1 (y+L) := by
  have ordered (u v : Nat) (hlt : u < v) (hm : u % (b-1) = v % (b-1)) :
      ∃ L : Nat, b-1 ∣ L ∧ step b 1 (u+L) = step b 1 (v+L) := by
    have hd := gap_dvd hm (Nat.le_of_lt hlt)
    rw [show v-u = v-u-1+1 by omega] at hd
    have := carry_gap hb u _ hd
    rwa [show u+(v-u-1+1) = v by omega] at this
  by_cases heq : x = y
  · exact ⟨0, Nat.dvd_zero _, by rw [heq]⟩
  rcases Nat.lt_or_gt_of_ne heq with hlt | hgt
  · exact ordered x y hlt h
  obtain ⟨L, hd, he⟩ := ordered y x hgt h.symm
  exact ⟨L, hd, he.symm⟩

/-- Starting at row `j` with offset `y`, perform the given number of
increasing updates, with `L` indexed by the absolute row number. -/
def rowRun (b : Nat) (L : Nat → Nat) (j y : Nat) : Nat → Nat
  | 0 => y
  | n+1 => step b 1 (rowRun b L j y n) + L (j+n)

theorem rowRun_add (b : Nat) (L : Nat → Nat) (j y m n : Nat) :
    rowRun b L j y (m+n) = rowRun b L (j+m) (rowRun b L j y m) n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Nat.add_succ, rowRun, ih, rowRun, Nat.add_assoc j m n]

theorem rowRun_congr {L L' : Nat → Nat} {j n : Nat}
    (h : ∀ i, i < n → L (j+i) = L' (j+i)) (y : Nat) :
    rowRun b L j y n = rowRun b L' j y n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [rowRun, rowRun, ih (fun i hi => h i (by omega)), h n (by omega)]

/-- Later rows preserve all equalities already obtained. -/
theorem rowRun_eq_of_le {L : Nat → Nat} {j x y m n : Nat} (hle : m ≤ n)
    (h : rowRun b L j x m = rowRun b L j y m) :
    rowRun b L j x n = rowRun b L j y n := by
  obtain ⟨k, rfl⟩ := Nat.le.dest hle
  rw [rowRun_add, rowRun_add b L j y, h]

private theorem add_mod_congr {D x y u v : Nat} (hx : x % D = y % D)
    (hu : u % D = v % D) : (x+u) % D = (y+v) % D := by
  rw [Nat.add_mod, hx, hu, ← Nat.add_mod]

private theorem step_one_congr (hb : 2 ≤ b) {x y : Nat} (h : x % (b-1) = y % (b-1)) :
    step b 1 x % (b-1) = step b 1 y % (b-1) := by
  unfold step
  exact add_mod_congr (add_mod_congr h (by rw [digits_mod hb, digits_mod hb, h])) rfl

theorem rowRun_mod_congr (hb : 2 ≤ b) (L : Nat → Nat) (j n : Nat) {x y : Nat}
    (h : x % (b-1) = y % (b-1)) :
    rowRun b L j x n % (b-1) = rowRun b L j y n % (b-1) := by
  induction n with
  | zero => exact h
  | succ n ih =>
    rw [rowRun, rowRun]
    exact add_mod_congr (step_one_congr hb ih) rfl

private theorem free_row (hb : 2 ≤ b) (J m : Nat) :
    ∃ n, m ≤ n ∧ n+2 ≤ m+4 ∧ ¬ b ∣ J+n := by
  by_cases hd : b ∣ J+m
  · refine ⟨m+1, by omega, by omega, ?_⟩
    rw [← Nat.add_assoc]
    intro hd'
    have := Nat.eq_one_of_dvd_one ((Nat.dvd_add_iff_right hd).mpr hd')
    omega
  exact ⟨m, Nat.le_refl _, by omega, hd⟩

/-- Merge each input with its own congruent reference, taking one free row
and its successor from each disjoint block of four. All pairs use the
same translations, even when different pairs have different residues. -/
theorem merge_pairs (hb : 2 ≤ b) (J : Nat) {M : Nat} (y z : Fin M → Nat)
    (hy : ∀ i, y i % (b-1) = z i % (b-1)) :
    ∃ L : Nat → Nat, (∀ j, b-1 ∣ L j) ∧
      (∀ j, (j < J ∨ J+4*M ≤ j ∨ b ∣ j) → L j = 0) ∧
      (∀ i, rowRun b L J (y i) (4*M) = rowRun b L J (z i) (4*M)) := by
  induction M with
  | zero => exact ⟨fun _ => 0, fun _ => Nat.dvd_zero _, fun _ _ => rfl, fun i => Fin.elim0 i⟩
  | succ M ih =>
    obtain ⟨L, hdiv, hsupp, hmerged⟩ :=
      ih (fun i => y i.succ) (fun i => z i.succ) (fun i => hy i.succ)
    obtain ⟨n, hn, hend, hfree⟩ := free_row hb J (4*M)
    have hm := step_one_congr hb (rowRun_mod_congr hb L J n (hy 0))
    obtain ⟨l, hl, hjoin⟩ := single_carry hb hm
    let L' := fun j => if j = J+n then l else L j
    have same (v r : Nat) (hr : r ≤ n) : rowRun b L' J v r = rowRun b L J v r := by
      apply rowRun_congr
      intro i hi
      exact if_neg (by omega)
    refine ⟨L', ?_, ?_, ?_⟩
    · intro j
      unfold L'
      split
      · exact hl
      exact hdiv j
    · intro j hj
      have hne : j ≠ J+n := by
        intro he
        subst j
        exact hfree (by omega)
      rw [show L' j = L j from if_neg hne]
      apply hsupp j
      omega
    · intro i
      refine Fin.cases ?_ (fun k => ?_) i
      · apply rowRun_eq_of_le (by omega : n+2 ≤ 4*(M+1))
        have last (v : Nat) : rowRun b L' J v (n+2) =
            step b 1 (step b 1 (rowRun b L J v n) + l) + L' (J+(n+1)) := by
          rw [rowRun, rowRun, same v n (Nat.le_refl _), show L' (J+n) = l from if_pos rfl]
        rw [last, last, hjoin]
      · apply rowRun_eq_of_le (by omega : 4*M ≤ 4*(M+1))
        rw [same _ _ hn, same _ _ hn]
        exact hmerged k

/-- Starting at row `J`, merge every congruent family by row `2*J`.
Translations vanish off the interval and on rows divisible by the base. -/
theorem exists_row_merge (hb : 3 ≤ b) {M J : Nat} (hJ : 4*M ≤ J) (y : Fin M → Nat)
    (hy : ∀ i k, y i % (b-1) = y k % (b-1)) :
    ∃ L : Nat → Nat, (∀ j, b-1 ∣ L j) ∧
      (∀ j, (j < J ∨ 2*J ≤ j ∨ b ∣ j) → L j = 0) ∧
      (∀ i k, rowRun b L J (y i) J = rowRun b L J (y k) J) := by
  have hz : ∃ z, ∀ i, y i % (b-1) = z % (b-1) := by
    by_cases hp : 0 < M
    · exact ⟨y ⟨0, hp⟩, fun i => hy i _⟩
    refine ⟨0, fun i => ?_⟩
    have := i.isLt
    omega
  obtain ⟨z, hz⟩ := hz
  obtain ⟨L, hd, hs, hm⟩ := merge_pairs (by omega : 2 ≤ b) J y (fun _ => z) hz
  refine ⟨L, hd, fun j hj => hs j (by omega), ?_⟩
  intro i k
  exact rowRun_eq_of_le hJ ((hm i).trans (hm k).symm)

/-- Any schedule with this support satisfies the interpolation constraint.
Indeed a positive row `j` with `b*j ≤ 2*J` must be strictly below `J`. -/
theorem row_merge_repeat (hb : 3 ≤ b) {J : Nat} {L : Nat → Nat}
    (hs : ∀ j, (j < J ∨ 2*J ≤ j ∨ b ∣ j) → L j = 0) (j : Nat) (hj : b*j ≤ 2*J) :
    L (b*j) = L j := by
  have := Nat.mul_le_mul_right j hb
  rw [hs _ (.inr (.inr (Nat.dvd_mul_right _ _)))]
  apply Eq.symm
  apply hs
  omega

/-- On an interval of zero translations the offset follows the ordinary
iteration with drift one. -/
theorem rowRun_zero {L : Nat → Nat} {j n : Nat}
    (h : ∀ i, i < n → L (j+i) = 0) (y : Nat) :
    rowRun b L j y n = term b 1 y n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [rowRun, term, ih (fun i hi => h i (by omega)), h n (by omega), Nat.add_zero]

/-- Offsets may enter at different rows. They follow drift one up to the
common row `J`, at which only the congruence of their values is needed. -/
theorem exists_increasing_merge (hb : 3 ≤ b) {M J : Nat} (hJ : 4*M ≤ J)
    (a y : Fin M → Nat) (ha : ∀ i, a i ≤ J)
    (hy : ∀ i k, term b 1 (y i) (J-a i) % (b-1) = term b 1 (y k) (J-a k) % (b-1)) :
    ∃ L : Nat → Nat, (∀ j, b-1 ∣ L j) ∧
      (∀ j, (j < J ∨ 2*J ≤ j ∨ b ∣ j) → L j = 0) ∧
      (∀ i k, rowRun b L (a i) (y i) (2*J-a i) = rowRun b L (a k) (y k) (2*J-a k)) := by
  obtain ⟨L, hd, hs, hm⟩ := exists_row_merge hb hJ (fun i => term b 1 (y i) (J-a i)) hy
  have split (i : Fin M) : rowRun b L (a i) (y i) (2*J-a i) =
      rowRun b L J (term b 1 (y i) (J-a i)) J := by
    have hi := ha i
    have hz : ∀ r, r < J-a i → L (a i+r) = 0 := fun r hr => hs _ (.inl (by omega))
    rw [show 2*J-a i = (J-a i)+J by omega, rowRun_add, rowRun_zero hz,
        Nat.add_sub_of_le hi]
  exact ⟨L, hd, hs, fun i k => (split i).trans ((hm i k).trans (split k).symm)⟩

end Classification.General
