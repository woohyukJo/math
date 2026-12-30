import Classification.General.PeakSeed
import Classification.General.TerminatingLimit

/-!
Exact portions above a large pivot, following ShortCarry §1 and
RowBarriers §2. A high clock prefix pays for the digit of the pivot.
When the excess becomes negative the next crossing gives a new entry.
-/

namespace Classification.General.Matched.PeakLift

def Bound (b : Nat) (a : Int) (allow : Int → Prop) (H Y : Nat) : Prop :=
  ∀ {c p : Int} {lo hi : Nat} {x : Nat → Nat}, c ≤ a → lo ≤ hi →
    ExactPortion b c lo hi x → allow p → PortionPhase b c lo hi x p →
    x lo ≤ H → x hi < Y

variable {b lo hi t T j v e H F : Nat} {a c p : Int} {allow : Int → Prop}
  {x : Nat → Nat}

/- Restrict to the final stretch on or above the pivot. The first input
is either inherited or comes from a single step crossing b^v. -/
private theorem last_above (hb : 2 ≤ b) (hc : c ≤ 1)
    (jump : (b-1)*v+1 ≤ F) (seg : ExactPortion b c lo hi x)
    (initial : x lo ≤ b^v+F) (hl : lo ≤ t) (ht : t ≤ hi) (endpt : b^v ≤ x t) :
    ∃ u, lo ≤ u ∧ u ≤ t ∧ x u ≤ b^v+F ∧ ∀ s, u ≤ s → s ≤ t → b^v ≤ x s := by
  induction t with
  | zero =>
    exact ⟨lo, Nat.le_refl _, hl, initial, fun s _ hs => by rw [Nat.eq_zero_of_le_zero hs]; exact endpt⟩
  | succ t ih =>
    by_cases same : lo = t+1
    · refine ⟨lo, Nat.le_refl _, hl, initial, ?_⟩
      intro s h1 h2
      rw [show s = t+1 by omega]
      exact endpt
    by_cases low : x t < b^v
    · have := seg.growth hb (by omega : lo ≤ t) ht low
      refine ⟨t+1, hl, Nat.le_refl _, by omega, ?_⟩
      intro s h1 h2
      rw [Nat.le_antisymm h2 h1]
      exact endpt
    obtain ⟨u, hu, hu', first, above⟩ := ih (by omega) (by omega) (by omega)
    refine ⟨u, hu, by omega, first, ?_⟩
    intro s h1 h2
    by_cases atEnd : s = t+1
    · rwa [atEnd]
    exact above s h1 (by omega)

private theorem pivot_digit (hb : 2 ≤ b) (v : Nat) : digits b (b^v) = 1 := by
  simpa [digits_small hb 1 hb] using digits_shift hb 1 v

private theorem clock_digit (hb : 2 ≤ b) (hT : 0 < T) : 1 ≤ digits b T :=
  Nat.pos_of_ne_zero (fun h => Nat.ne_of_gt hT ((TerminatingLimit.digits_zero_iff hb T).mp h))

/-- Every positive block, including a partial block entered late, has
excess strictly below b^e. The bound on translated inputs is obtained
before the output estimate, so there is no assumption of a future bound. -/
theorem block_peak (hb : 2 ≤ b) (ha : a ≤ 1) (hc : c ≤ a)
    (room : e ≤ v) (jump : (b-1)*v+1 ≤ F)
    (bound : Bound b a allow F (b^e)) (rotate : Rotates (b^j) allow)
    (hT : 0 < T) (align : b^j ∣ T) (start : T ≤ lo) (stop : hi ≤ T+b^j)
    (seg : ExactPortion b c lo hi x) (ok : allow p) (phase : PortionPhase b c lo hi x p)
    (initial : x lo ≤ b^v+F) :
    ∀ t, lo ≤ t → t ≤ hi → x t < b^v + b^e := by
  have hpow := Nat.pow_le_pow_right (by omega : 0 < b) room
  have pay : coefficient b c T (b^v) ≤ a := by
    have hu := clock_digit hb hT
    rw [coefficient, pivot_digit hb]
    omega
  intro t
  induction t using Nat.strongRecOn with
  | ind t ih =>
    intro hl ht
    by_cases low : x t < b^v
    · omega
    obtain ⟨u, hu, hut, entry, above⟩ := last_above hb (by omega) jump seg initial hl ht
      (Nat.le_of_not_gt low)
    have small (s : Nat) (hs : u ≤ s) (hst : s < t) : x s < b^v + b^v := by
      have := ih s hst (by omega) (by omega)
      omega
    have moves := (seg.restrict hu ht).shift_prefixes hb align (Nat.dvd_refl _)
      (by omega) (by omega) above small
    have norm := normal_drop (T := T) hb (Nat.le_trans start hu)
      (above u (Nat.le_refl _) hut) (phase u hu (Nat.le_trans hut ht))
    have init : drop T (b^v) x (u-T) ≤ F := by
      rw [drop_eval _ _ (by omega)]
      omega
    have res := bound pay (by omega : u-T ≤ t-T) moves (rotate T align _ ok)
      (moves.phase hb norm) init
    rw [drop_eval _ _ (by omega)] at res
    omega

/- In the final b^e inputs, the local clock is the complement of an
e-digit word. Its cost dominates the digit sum of every allowed excess. -/
private theorem final_descent (hb : 3 ≤ b) (hc : c ≤ 1) (room : e ≤ v)
    (jump : (b-1)*v+1 ≤ F) (wide : e+e+1 ≤ j)
    (hT : 0 < T) (align : b^j ∣ T) (start : T ≤ lo)
    (seg : ExactPortion b c lo hi x) (hl : lo ≤ t) (ht : t < hi)
    (inside : t < T+b^j) (late : T+b^j-1-t < b^e)
    (peak : x t < b^v+b^e) (high : b^v+F < x (t+1)) : x (t+1) < x t := by
  have hb2 : 2 ≤ b := by omega
  by_cases low : x t < b^v
  · have := seg.growth hb2 hl ht low
    omega
  have hp := Nat.pow_le_pow_right (by omega : 0 < b) room
  have ds := digits_remove hb2 (Nat.dvd_refl (b^v)) (by omega : b^v ≤ x t)
    (by omega : x t < b^v+b^v)
  rw [pivot_digit hb2] at ds
  have dx := digits_power_bound hb2 (by omega : x t - b^v < b^e)
  have dc := digits_remove hb2 align (by omega : T ≤ t) inside
  have ht0 := clock_digit hb2 hT
  have comp := digits_complement hb2 j (t-T) (by omega)
  rw [show b^j - 1 - (t-T) = T+b^j-1-t by omega] at comp
  have dt := digits_power_bound hb2 late
  have cost := Nat.mul_le_mul_left (b-1) wide
  rw [Nat.mul_succ, Nat.mul_add] at cost
  have eq := seg t hl ht
  unfold Chart.positive at eq
  omega

/-- A complete block restores the incoming allowance. This includes paths
that start in the final descending part or cross the pivot there. -/
theorem block_return (hb : 3 ≤ b) (hc : c ≤ 1) (room : e ≤ v)
    (jump : (b-1)*v+1 ≤ F) (wide : e+e+1 ≤ j)
    (hT : 0 < T) (align : b^j ∣ T) (start : T ≤ lo) (stop : hi = T+b^j)
    (le : lo ≤ hi) (seg : ExactPortion b c lo hi x) (initial : x lo ≤ b^v+F)
    (peak : ∀ t, lo ≤ t → t ≤ hi → x t < b^v+b^e) : x hi ≤ b^v+F := by
  by_cases done : x hi ≤ b^v+F
  · exact done
  have back (n : Nat) (hn : n ≤ b^e) (hn' : lo+n ≤ hi) : x hi+n ≤ x (hi-n) := by
    induction n with
    | zero => simp
    | succ n ih =>
      have prev := ih (by omega) (by omega)
      have hl : lo ≤ hi-(n+1) := by omega
      have ht : hi-(n+1) < hi := by omega
      have high : b^v+F < x (hi-(n+1)+1) := by
        rw [show hi-(n+1)+1 = hi-n by omega]
        omega
      have h := final_descent hb hc room jump wide hT align start seg hl ht (by omega)
        (by omega) (peak _ hl (Nat.le_of_lt ht)) high
      rw [show hi-(n+1)+1 = hi-n by omega] at h
      omega
  by_cases short : hi-lo ≤ b^e
  · have h := back (hi-lo) short (by omega)
    rw [Nat.sub_sub_self le] at h
    omega
  have h := back (b^e) (Nat.le_refl _) (by omega)
  have h' := peak (hi-b^e) (by omega) (by omega)
  omega

private theorem early (hb : 2 ≤ b) (hc : c ≤ 1) (jump : (b-1)*v+1 ≤ F)
    (space : H + b^j*F < b^v) (seg : ExactPortion b c lo hi x) (start : x lo ≤ H)
    (t : Nat) (hl : lo ≤ t) (ht : t ≤ hi) (hj : t ≤ b^j) : x t < b^v := by
  have fits (s : Nat) (hs : s ≤ b^j) : H + s*F < b^v :=
    Nat.lt_of_le_of_lt (Nat.add_le_add_left (Nat.mul_le_mul_right F hs) _) space
  apply Nat.lt_of_le_of_lt _ (fits t hj)
  induction t with
  | zero =>
    rw [show lo = 0 by omega] at start
    omega
  | succ t ih =>
    by_cases entry : lo = t+1
    · rw [entry] at start
      omega
    have hlt : lo ≤ t := by omega
    have hprev := ih hlt (by omega) (by omega)
    have hg := seg.growth hb hlt ht (Nat.lt_of_le_of_lt hprev (fits t (by omega)))
    rw [Nat.succ_mul]
    omega

/-- A bound for small inputs implies a new bound at a higher pivot.
All blocks use the same estimate at the smaller floor, even when the
original portion starts or stops strictly inside one of the blocks. -/
theorem promote (hb : 3 ≤ b) (ha : a ≤ 1) (room : e ≤ v)
    (jump : (b-1)*v+1 ≤ F) (wide : e+e+1 ≤ j) (space : H + b^j*F < b^v)
    (bound : Bound b a allow F (b^e)) (rotate : Rotates (b^j) allow) :
    Bound b a allow H (2*b^v) := by
  intro c p lo hi x hc span seg ok phase start
  have hb2 : 2 ≤ b := by omega
  have hp : 0 < b^j := Nat.pow_pos (by omega)
  have hpow := Nat.pow_le_pow_right (by omega : 0 < b) room
  have blocks (q : Nat) : ∀ t, lo ≤ t → t ≤ hi → t ≤ (q+1)*b^j →
      x t < b^v + b^e ∧ (t = (q+1)*b^j → x t ≤ b^v + F) := by
    induction q with
    | zero =>
      intro t hl ht endpt
      rw [Nat.zero_add, Nat.one_mul] at endpt
      have := early hb2 (by omega) jump space seg start t hl ht endpt
      omega
    | succ q ih =>
      intro t hl ht endpt
      let T := (q+1)*b^j
      have last : (q+1+1)*b^j = T + b^j := Nat.succ_mul _ _
      rw [last] at endpt ⊢
      by_cases prev : t ≤ T
      · have h := ih t hl ht prev
        exact ⟨h.1, by omega⟩
      let s := max lo T
      have left : lo ≤ s := Nat.le_max_left _ _
      have hT : T ≤ s := Nat.le_max_right _ _
      have le : s ≤ t := Nat.max_le.mpr ⟨hl, by omega⟩
      have initial : x s ≤ b^v + F := by
        by_cases h : lo ≤ T
        · rw [show s = T from Nat.max_eq_right h]
          exact (ih T h (by omega) (Nat.le_refl _)).2 rfl
        · rw [show s = lo from Nat.max_eq_left (by omega)]
          omega
      have pos : 0 < T := Nat.mul_pos (Nat.succ_pos _) hp
      have align : b^j ∣ T := Nat.dvd_mul_left _ _
      have sub := seg.restrict left ht
      have tags : PortionPhase b c s t x p := fun u hu hu' =>
        phase u (Nat.le_trans left hu) (Nat.le_trans hu' ht)
      have peak := block_peak hb2 ha hc room jump bound rotate pos align hT endpt
        sub ok tags initial
      exact ⟨peak t le (Nat.le_refl _), fun eq =>
        block_return hb (by omega) room jump wide pos align hT eq le sub initial peak⟩
  have htime := Nat.le_mul_of_pos_right (hi+1) hp
  have h := (blocks hi hi span (Nat.le_refl _) (by omega)).1
  omega

theorem Bound.weaken {H' Y Y' : Nat} (h : Bound b a allow H Y)
    (small : H' ≤ H) (large : Y ≤ Y') : Bound b a allow H' Y' := by
  intro c p lo hi x hc span seg ok phase start
  exact Nat.lt_of_lt_of_le (h hc span seg ok phase (Nat.le_trans start small)) large

end Classification.General.Matched.PeakLift
