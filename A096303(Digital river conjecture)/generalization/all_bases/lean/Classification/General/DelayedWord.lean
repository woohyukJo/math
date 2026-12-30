import Classification.General.MatchedCells
import Classification.General.TerminatingLimit
import Classification.General.PrefixWindow

/-!
A delay quadratic in the entry height suffices for exact comparisons.
Remove one nonzero clock prefix in each of two consecutive words.
A complete second word cannot survive its final decreasing stretch.
-/
namespace Classification.General.Matched

variable {b p K q T lo hi F : Nat} {d a z : Int} {x : Nat → Nat} {allow : Int → Prop}

theorem late_word (hb : 2 ≤ b) (price : LinearPeak b d K allow)
    (rot : Rotates (b^p) allow) (ha : a ≤ d) (pos : 0 < T) (ht : b^p ∣ T)
    (start : T ≤ lo) (end' : hi ≤ T+b^p) (ordered : lo ≤ hi)
    (seg : ExactPortion b a lo hi x) (ok : allow z) (phase : PortionPhase b a lo hi x z) :
    x hi ≤ K*(x lo+1) := by
  let y := drop T 0 x
  let c := coefficient b a T 0
  have low : c ≤ d-1 := by
    have hpos := mt (TerminatingLimit.digits_zero_iff hb T).mp (Nat.ne_of_gt pos)
    rw [show c = a + ↑(digits b 0) - ↑(digits b T) from rfl, digits_zero]
    omega
  have path : ExactPortion b c (lo-T) (hi-T) y := by
    intro t hl hr
    have eq := seg (T+t) (by omega) (by omega)
    have decomp := digits_remove hb ht (by omega : T ≤ T+t) (by omega)
    rw [Nat.add_sub_cancel_left] at decomp
    simp only [y,drop,c,coefficient,Chart.positive,Nat.sub_zero,digits_zero,← Nat.add_assoc]
    rw [Chart.positive,decomp] at eq
    omega
  have normalized : PortionPhase b c (lo-T) (hi-T) y ((2:Int)^T*z) := by
    intro t l r
    have h := normal_drop hb (Nat.le_add_right T t) (Nat.zero_le (x (T+t)))
      (phase (T+t) (by omega) (by omega))
    rwa [Nat.add_sub_cancel_left] at h
  have max' := price low (by omega) path (rot _ ht _ ok) normalized
  simpa only [y,drop_eval _ _ start,drop_eval _ _ (by omega : T ≤ hi),Nat.sub_zero] using max'

/-- On the last b^q steps of a noninitial word, the clock has a
nonzero prefix and at least q+1 full high digits in its local part. -/
theorem closing_cost (hb : 2 ≤ b) (pos : 0 < T) (ht : b^(q+q+1) ∣ T)
    {t : Nat} (start : T ≤ t)
    (near : T+b^(q+q+1) ≤ t+b^q) (stop : t < T+b^(q+q+1)) :
    (b-1)*q+(b-1)+1 ≤ digits b t := by
  have hp := mt (TerminatingLimit.digits_zero_iff hb T).mp (Nat.ne_of_gt pos)
  let v := b^(q+q+1)-1-(t-T)
  have tiny : v < b^q := by unfold v; omega
  have cost := digits_power_bound hb tiny
  have sum := digits_complement hb (q+q+1) (t-T) (by omega)
  rw [Nat.mul_add,Nat.mul_add,Nat.mul_one] at sum
  rw [digits_remove hb ht start stop]
  unfold v at cost
  omega

theorem no_decreasing_run {y : Nat → Nat} {N l : Nat} (small : y l < N)
    (fall : ∀ t, l ≤ t → t < l+N → y (t+1) < y t) : False := by
  have remain (i : Nat) (hi : i ≤ N) : i+y (l+i) ≤ y l := by
    induction i with
    | zero => simp
    | succ i ih =>
      have e := fall (l+i) (by omega) (by omega)
      rw [← Nat.add_assoc]
      have := ih (by omega)
      omega
  have := remain N (Nat.le_refl _)
  omega

/-- A complete block following a bounded entry cannot end with
nonnegative values throughout. -/
theorem no_full_late_word (hb : 2 ≤ b) (price : LinearPeak b d K allow)
    (rot : Rotates (b^(q+q+1)) allow) (ha : a ≤ d) (hd : d ≤ ↑(b-1 : Nat))
    (pos : 0 < T) (ht : b^(q+q+1) ∣ T)
    (seg : ExactPortion b a T (T+b^(q+q+1)) x) (ok : allow z)
    (phase : PortionPhase b a T (T+b^(q+q+1)) x z)
    (small : K*(x T+1) < b^q) : False := by
  let j := T+b^(q+q+1)-b^q
  have space : b^q ≤ b^(q+q+1) := Nat.pow_le_pow_right (by omega) (by omega)
  have first : T ≤ j := by unfold j; omega
  have last : j+b^q = T+b^(q+q+1) := by unfold j; omega
  have bound (t) (lo : T ≤ t) (hi : t ≤ T+b^(q+q+1)) : x t < b^q := by
    exact Nat.lt_of_le_of_lt (late_word hb price rot ha pos ht (Nat.le_refl T) hi lo
      (seg.restrict (Nat.le_refl T) hi) ok (phase.restrict (Nat.le_refl T) hi)) small
  apply no_decreasing_run (bound j first (by omega))
  intro t left right
  have cheap := digits_power_bound hb (bound t (by omega) (by omega))
  have expensive := closing_cost (t:=t) hb pos ht (by omega) (by omega) (by omega)
  have step := seg t (by omega) (by omega)
  unfold Chart.positive at step
  omega

/-- Any portion beginning beyond one full word has at most a partial
word and a proper part of the next one. -/
theorem two_words (hb : 2 ≤ b) (price : LinearPeak b d K allow)
    (rot : Rotates (b^(q+q+1)) allow) (ha : a ≤ d) (hd : d ≤ ↑(b-1 : Nat))
    (small : (K*K+K+1)*(F+1) < b^q) (late : b^(q+q+1) ≤ lo)
    (ord : lo ≤ hi) (initial : x lo ≤ F)
    (seg : ExactPortion b a lo hi x) (ok : allow z) (phase : PortionPhase b a lo hi x z) :
    x hi ≤ (K*K+K+1)*(F+1) ∧ hi < lo+2*b^(q+q+1) := by
  let W := b^(q+q+1)
  let S := W*(lo/W)
  let T := S+W
  have pw : 0 < W := Nat.pow_pos (by omega)
  have hs : 0 < S := Nat.mul_pos pw ((Nat.le_div_iff_mul_le pw).mpr (by rw [Nat.one_mul]; exact late))
  have left : S ≤ lo := Nat.mul_div_le _ _
  have right : lo < T := by
    have r := Nat.mod_lt lo pw
    have e := Nat.div_add_mod lo W
    unfold T S
    omega
  have hS : W ∣ S := Nat.dvd_mul_right _ _
  have hT : W ∣ T := Nat.dvd_add hS (Nat.dvd_refl _)
  have first (u : Nat) (lu : lo ≤ u) (hu : u ≤ hi) (range : u ≤ T) :
      x u ≤ K*(F+1) :=
    Nat.le_trans (late_word hb price rot ha hs hS left range lu
      (seg.restrict (Nat.le_refl _) hu) ok (phase.restrict (Nat.le_refl _) hu))
      (Nat.mul_le_mul_left _ (Nat.succ_le_succ initial))
  have time : T+W ≤ lo+2*W := by unfold T; omega
  by_cases done : hi ≤ T
  · refine ⟨Nat.le_trans (first hi ord (Nat.le_refl _) done) (Nat.mul_le_mul_right _ (by omega)),
      by change hi < lo+2*W; omega⟩
  have start : K*(x T+1) ≤ (K*K+K+1)*(F+1) := by
    have e := Nat.mul_le_mul_left K (first T (by omega) (by omega) (Nat.le_refl _))
    have k := Nat.le_mul_of_pos_right K (by omega : 0 < F+1)
    rw [Nat.mul_succ, Nat.add_mul, Nat.add_mul, Nat.mul_assoc K K]
    omega
  have end' : hi < T+W := by
    apply Nat.lt_of_not_ge
    intro later
    exact no_full_late_word hb price rot ha hd (by omega) hT
      (seg.restrict (by omega : lo ≤ T) later) ok (phase.restrict (by omega) later)
      (Nat.lt_of_le_of_lt start small)
  have tail := late_word hb price rot ha (by omega) hT (Nat.le_refl T)
    (Nat.le_of_lt end') (by omega) (seg.restrict (by omega) (Nat.le_refl _)) ok
    (phase.restrict (by omega) (Nat.le_refl _))
  exact ⟨Nat.le_trans tail start, Nat.lt_of_lt_of_le end' time⟩

/-- A quadratic delay suffices. The slope and time bound do not
depend on the starting clock, the phase or the length of the path. -/
theorem quadratic_delay (hb : 2 ≤ b) (price : LinearPeak b d K allow)
    (rot : ∀ p, q ≤ p → Rotates (b^p) allow) (hd : d ≤ ↑(b-1 : Nat)) :
    ∃ U L : Nat, ∀ {a z : Int} {F lo hi : Nat} {x : Nat → Nat},
      a ≤ d → U*(F+1)^2 ≤ lo → lo ≤ hi → x lo ≤ F →
      ExactPortion b a lo hi x → allow z → PortionPhase b a lo hi x z →
      x hi ≤ L*(F+1) ∧ hi < lo+2*(U*(F+1)^2) := by
  let L := K*K+K+1
  let M := L+b^q
  let U := b^3*M^2
  refine ⟨U,L,?_⟩
  intro a z F lo hi x ha late ord small seg ok phase
  obtain ⟨p,large,le,lt⟩ := scaled_power_window hb Nat.zero_lt_one
    (by rw [Nat.one_mul]; omega : 1*b^q ≤ L*(F+1)+b^q)
  rw [Nat.one_mul] at le lt
  have enough : L*(F+1) < b^(p+1) := by omega
  have base : b^p ≤ M*(F+1) := by
    have := Nat.le_mul_of_pos_right (b^q) (by omega : 0 < F+1)
    unfold M
    rw [Nat.add_mul]
    omega
  have bound : b^(p+1+(p+1)+1) ≤ U*(F+1)^2 := by
    calc
      _ = b^3*(b^p)^2 := by
        rw [← Nat.pow_mul,← Nat.pow_add,show p+1+(p+1)+1=3+p*2 by omega]
      _ ≤ b^3*(M*(F+1))^2 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left base _)
      _ = U*(F+1)^2 := by unfold U; rw [Nat.mul_pow,Nat.mul_assoc]
  obtain ⟨top,time⟩ := two_words hb price (rot _ (by omega)) ha hd enough
    (Nat.le_trans bound late) ord small seg ok phase
  exact ⟨top,Nat.lt_of_lt_of_le time (Nat.add_le_add_left (Nat.mul_le_mul_left _ bound) _)⟩

end Classification.General.Matched
