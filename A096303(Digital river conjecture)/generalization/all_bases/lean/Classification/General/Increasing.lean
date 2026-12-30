import Classification.General.RowMerge
import Classification.General.Interpolation

/-! The increasing part of FiniteBridge, §4. The row identity and the
phase calculation are independent of the interpolation theorem. -/
namespace Classification.General

variable {b : Nat}

/-- An ordinary step at drift `d` advances one row, realizing the prescribed
translation `r` on offsets with at most `l` low digits. -/
theorem increasing_step (hb : 2 ≤ b) {W Z l d v j r y : Nat}
    (hW : W = Z*b^l) (hd : d+v = W+1) (hs : digits b (j*Z) = v+r) (hy : y < b^l) :
    step b d (j*W+y) = (j+1)*W + (step b 1 y + r) := by
  have sep : digits b (j*W+y) = v+r + digits b y := by
    rw [hW, ← Nat.mul_assoc, digits_prefix hb _ _ _ hy, hs]
  rw [step, step, sep, Nat.succ_mul]
  omega

/-- Realize all increasing updates through a chosen row. Only the inputs
to the updates need the strict bound on their low digits. -/
theorem term_rowRun (hb : 2 ≤ b) {J W Z l d v j y n : Nat} {L : Nat → Nat}
    (hW : W = Z*b^l) (hd : d+v = W+1)
    (hs : ∀ i, 0 < i → i ≤ 2*J → digits b (i*Z) = v+L i)
    (hj : 0 < j) (hend : j+n ≤ 2*J)
    (hsmall : ∀ r, r < n → rowRun b L j y r < b^l) :
    term b d (j*W+y) n = (j+n)*W + rowRun b L j y n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [term, ih (by omega) (fun r hr => hsmall r (by omega)),
        increasing_step hb hW hd (hs (j+n) (by omega) (by omega)) (hsmall n (by omega)),
        rowRun, Nat.add_succ j n]

/-- The actual trajectories have a specified common endpoint at row `2*J`. -/
theorem increasing_common (hb : 2 ≤ b) {M J W Z l d v z : Nat}
    {L : Nat → Nat} {a y : Fin M → Nat}
    (hW : W = Z*b^l) (hd : d+v = W+1)
    (hs : ∀ i, 0 < i → i ≤ 2*J → digits b (i*Z) = v+L i)
    (ha : ∀ i, 0 < a i ∧ a i ≤ 2*J)
    (hsmall : ∀ i r, r < 2*J-a i → rowRun b L (a i) (y i) r < b^l)
    (hmerge : ∀ i, rowRun b L (a i) (y i) (2*J-a i) = z) :
    ∀ i, term b d (a i*W+y i) (2*J-a i) = 2*J*W+z := by
  intro i
  obtain ⟨hi, hi'⟩ := ha i
  rw [term_rowRun hb hW hd hs hi (by omega) (hsmall i), Nat.add_sub_of_le hi', hmerge]

/-- Offsets increase at every row, so bounding the last one suffices. -/
theorem rowRun_mono (b : Nat) (L : Nat → Nat) (j y : Nat) {r n : Nat} (hr : r ≤ n) :
    rowRun b L j y r ≤ rowRun b L j y n := by
  obtain ⟨k, rfl⟩ := Nat.le.dest hr
  clear hr
  induction k with
  | zero => exact Nat.le_refl _
  | succ k ih =>
    rw [Nat.add_succ, rowRun, step]
    omega

private theorem cancel_shift_mod {x y D : Nat} (hd : 0 < D)
    (h : (x+1) % D = (y+1) % D) : x % D = y % D := by
  have undo (t : Nat) : ((t+1) % D + (D-1)) % D = t % D := by
    rw [Nat.mod_add_mod, Nat.add_assoc, show 1+(D-1) = D by omega, Nat.add_mod_right]
  rw [← undo x, h, undo y]

private theorem cancel_twos_mod {x y m : Nat} (hm : m % 2 = 1) (α : Nat)
    (h : 2^α*x % m = 2^α*y % m) : x % m = y % m := by
  induction α with
  | zero => simpa using h
  | succ α ih =>
    let u := (m+1)/2
    have undo (t : Nat) : u*(2*t % m) % m = t % m := by
      rw [Nat.mul_mod_mod, ← Nat.mul_assoc, show u*2 = m+1 by unfold u; omega,
          Nat.succ_mul, Nat.mul_add_mod]
    rw [Nat.pow_succ, Nat.mul_comm (2^α) 2, Nat.mul_assoc, Nat.mul_assoc] at h
    apply ih
    rw [← undo (2^α*x), h, undo]

/-- Once each trajectory has made at least `α` updates, equal shifted
phases modulo the odd part imply equal offsets modulo the full `b-1`. -/
theorem increasing_phase (hb : 2 ≤ b) {α m x y n k : Nat}
    (hD : b-1 = 2^α*m) (hm : m % 2 = 1) (hn : α ≤ n) (hk : α ≤ k)
    (h : 2^n*(x+1) % m = 2^k*(y+1) % m) :
    term b 1 x n % (b-1) = term b 1 y k % (b-1) := by
  have split (r t : Nat) (hr : α ≤ r) : 2^r*t = 2^α*(2^(r-α)*t) := by
    rw [← Nat.mul_assoc, ← Nat.pow_add, Nat.add_sub_of_le hr]
  rw [split n _ hn, split k _ hk] at h
  have hred := cancel_twos_mod hm α h
  apply cancel_shift_mod (by omega)
  rw [shifted hb, shifted hb, hD, split n _ hn, split k _ hk,
      Nat.mul_mod_mul_left, Nat.mul_mod_mul_left, hred]

/-- The high field `Z` and its constant digit sums below `J` are available
to the decreasing construction. The padding length `l` may be chosen later.
The common offset `z` bounds all starting offsets. -/
structure IncreasingBlock (b J : Nat) {M : Nat} (a y : Fin M → Nat) (z v Z : Nat) : Prop where
  pos : 0 < Z
  multiple : b-1 ∣ Z
  initial : ∀ j, 0 < j → j < J → digits b (j*Z) = v
  bound : ∀ i, y i ≤ z
  meet : ∀ l : Nat, z < b^l → v ≤ l →
    ∃ d : Nat, l < d ∧ d + v = Z*b^l+1 ∧ d % (b-1) = 1 ∧
      ∀ i, term b d (a i*(Z*b^l)+y i) (2*J-a i) = 2*J*(Z*b^l)+z

/-- For `l ≥ v` the chosen drift exceeds `l`, so it can also exceed any
fixed auxiliary drift used before entering the increasing rows. -/
theorem increasing_drift (hb : 3 ≤ b) {Z l v : Nat}
    (hp : 0 < Z) (hZ : b-1 ∣ Z) (hv : b-1 ∣ v) (hl : v ≤ l) :
    ∃ d : Nat, l < d ∧ d + v = Z*b^l+1 ∧ d % (b-1) = 1 := by
  have hpow : l+l ≤ b^l := by
    cases l with
    | zero => simp
    | succ n =>
      have := pow_grows (by omega : 2 ≤ b) n
      have := Nat.mul_le_mul_left (b^n) hb
      rw [Nat.pow_succ]
      omega
  have hlarge := Nat.le_mul_of_pos_left (b^l) hp
  let d := Z*b^l+1-v
  have hd : d+v = Z*b^l+1 := by unfold d; omega
  refine ⟨d, by omega, hd, ?_⟩
  have h := congrArg (fun u => u % (b-1)) hd
  change (d+v) % (b-1) = (Z*b^l+1) % (b-1) at h
  rw [← Nat.add_mod_mod, Nat.mod_eq_zero_of_dvd hv, Nat.add_zero,
      ← Nat.mod_add_mod (Z*b^l), Nat.mod_eq_zero_of_dvd (Nat.dvd_mul_right_of_dvd hZ _),
      Nat.zero_add, Nat.mod_eq_of_lt (by omega : 1 < b-1)] at h
  exact h

/-- A common row residue suffices. Choose `z` before choosing any baseline
or padding. Every sufficiently large multiple of `b-1` can serve as `v`. -/
theorem increasing_exists (hb : 3 ≤ b) {M J : Nat}
    (hJ : 4*M ≤ J) (a y : Fin M → Nat) (ha : ∀ i, 0 < a i ∧ a i ≤ J)
    (hy : ∀ i k, term b 1 (y i) (J-a i) % (b-1) = term b 1 (y k) (J-a k) % (b-1)) :
    ∃ z v0 : Nat, ∀ v : Nat, v0 ≤ v → b-1 ∣ v →
      ∃ Z : Nat, IncreasingBlock b J a y z v Z := by
  obtain ⟨L, hdiv, hsupp, hmeet⟩ := exists_increasing_merge hb hJ a y (fun i => (ha i).2) hy
  have common : ∃ z, ∀ i, rowRun b L (a i) (y i) (2*J-a i) = z := by
    by_cases hp : 0 < M
    · let k : Fin M := ⟨0, hp⟩
      exact ⟨_, fun i => hmeet i k⟩
    refine ⟨0, fun i => ?_⟩
    have := i.isLt
    omega
  obtain ⟨z, hz⟩ := common
  have bound (i : Fin M) (r : Nat) (hr : r ≤ 2*J-a i) : rowRun b L (a i) (y i) r ≤ z := by
    rw [← hz i]
    exact rowRun_mono b L _ _ hr
  obtain ⟨v0, interp⟩ := interpolate (by omega : 2 ≤ b) (2*J) (fun i => (L i : Int))
    (fun i _ _ => Int.ofNat_dvd.mpr (hdiv i))
    (fun i _ hi => congrArg Int.ofNat (row_merge_repeat hb hsupp i hi))
  refine ⟨z, v0, ?_⟩
  intro v hv hdv
  obtain ⟨Z, hp, hZ, sums⟩ := interp v hv hdv
  have hs (i : Nat) (hi : 0 < i) (hi' : i ≤ 2*J) : digits b (i*Z) = v+L i := by
    have := sums i hi hi'
    omega
  refine ⟨Z, hp, hZ, ?_, fun i => bound i 0 (Nat.zero_le _), ?_⟩
  · intro j hj hj'
    rw [hs j hj (by omega), hsupp j (.inl hj'), Nat.add_zero]
  · intro l hl hv'
    obtain ⟨d, hlarge, hd, hm⟩ := increasing_drift hb hp hZ hdv hv'
    refine ⟨d, hlarge, hd, hm, ?_⟩
    exact increasing_common (by omega : 2 ≤ b) rfl hd hs
      (fun i => ⟨(ha i).1, Nat.le_trans (ha i).2 (by omega)⟩)
      (fun i r hr => Nat.lt_of_le_of_lt (bound i r (Nat.le_of_lt hr)) hl) hz

/-- Align the shifted phases at row `J` and then realize the merge. -/
theorem increasing_of_phase (hb : 3 ≤ b) {M J α m : Nat}
    (hD : b-1 = 2^α*m) (hm : m % 2 = 1) (hJ : 4*M ≤ J)
    (a y : Fin M → Nat) (ha : ∀ i, 0 < a i ∧ a i+α ≤ J)
    (hphase : ∀ i k, 2^(J-a i)*(y i+1) % m = 2^(J-a k)*(y k+1) % m) :
    ∃ z v0 : Nat, ∀ v : Nat, v0 ≤ v → b-1 ∣ v →
      ∃ Z : Nat, IncreasingBlock b J a y z v Z := by
  refine increasing_exists hb hJ a y (fun i => ⟨(ha i).1, ?_⟩) ?_
  · have := (ha i).2
    omega
  intro i k
  have hi := (ha i).2
  have hk := (ha k).2
  exact increasing_phase (by omega) hD hm (by omega) (by omega) (hphase i k)

/-- Cycle data in the form used by the decreasing rows. If `a i + k i = K`,
the remaining time at row `J` contributes exactly the additional `k i`
doublings needed to reach the selected phase `η`. In FiniteBridge, `t = n+1`. -/
theorem increasing_of_cycle (hb : 3 ≤ b) {M J α m K t η : Nat}
    (hD : b-1 = 2^α*m) (hm : m % 2 = 1) (hJ : 4*M ≤ J) (hK : K+α ≤ J)
    (a y k ζ : Fin M → Nat) (ha : ∀ i, 0 < a i ∧ a i+k i = K)
    (hy : ∀ i, (y i+1) % m = 2^t*ζ i % m)
    (hk : ∀ i, 2^(k i)*ζ i % m = η % m) :
    ∃ z v0 : Nat, ∀ v : Nat, v0 ≤ v → b-1 ∣ v →
      ∃ Z : Nat, IncreasingBlock b J a y z v Z := by
  have eq (i : Fin M) : 2^(J-a i)*(y i+1) % m = 2^(J-K+t)*η % m := by
    have hi := (ha i).2
    rw [← Nat.mul_mod_mod, hy i, Nat.mul_mod_mod, ← Nat.mul_assoc, ← Nat.pow_add,
        show J-a i+t = J-K+t+k i by omega, Nat.pow_add, Nat.mul_assoc,
        ← Nat.mul_mod_mod, hk i, Nat.mul_mod_mod]
  refine increasing_of_phase hb hD hm hJ a y ?_ (fun i j => (eq i).trans (eq j).symm)
  intro i
  have := ha i
  omega

/-- Choose the aligned baseline after the preceding construction has
given a lower bound for the exponent `p`. -/
theorem increasing_power (hb : 2 ≤ b) {M J z v0 p : Nat} {a y : Fin M → Nat}
    (choose : ∀ v : Nat, v0 ≤ v → b-1 ∣ v → ∃ Z : Nat, IncreasingBlock b J a y z v Z)
    (hp : v0 ≤ p) :
    ∃ Z : Nat, IncreasingBlock b J a y z ((b-1)*b^p) Z := by
  apply choose _ _ (Nat.dvd_mul_right _ _)
  have := pow_grows hb p
  have := Nat.le_mul_of_pos_left (b^p) (by omega : 0 < b-1)
  omega

/-- Padding the high field leaves the initial digit sums unchanged. -/
theorem IncreasingBlock.sums {M J z v Z : Nat} {a y : Fin M → Nat}
    (block : IncreasingBlock b J a y z v Z) (hb : 2 ≤ b)
    (l j : Nat) (hj : 0 < j) (hj' : j < J) : digits b (j*(Z*b^l)) = v := by
  rw [← Nat.mul_assoc, digits_shift hb, block.initial j hj hj']

end Classification.General
