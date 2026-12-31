import Classification.General.OutputTests

/-!
At the first growth coefficient a large deficit at a simple cut
q*b^(h-1) forces every subsequent crossing to be late. Since the
whole path stays below b^h we can remove this pivot from both
coordinates even if the excess spans many cells.
-/

namespace Classification.General.CutGap

open Matched Projection

variable {b h q U L K lo hi t j : Nat} {a p : Int} {x : Nat → Nat}
  {allow : Int → Prop}

/-- Bound the distance covered during the onset time of the
quadratic delay theorem, using the largest possible jump. -/
def gap (b U h : Nat) := U*(b*h+1)^3

def Space (b U L h : Nat) : Prop :=
  square h + L*(b*h+1) + gap b U (h+2) < b^(h-1)

theorem gap_mono (b U : Nat) {i j : Nat} (le : i ≤ j) :
    gap b U i ≤ gap b U j :=
  Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.succ_le_succ (Nat.mul_le_mul_left _ le)) _)

theorem eventually_space (hb : 2 ≤ b) (U L : Nat) :
    ∃ H, ∀ h ≥ H, Space b U L h := by
  let c := 4*b+1
  obtain ⟨H,large⟩ := SiteTiming.cubic_small hb ((1+L+U)*c^3)
  refine ⟨H+2,?_⟩
  intro h hh
  let y := b*(h+2)+1
  have pos : 0 < y := Nat.succ_pos _
  have above : h ≤ y := by
    have := Nat.le_mul_of_pos_left (h+2) (by omega : 0 < b)
    unfold y
    omega
  have fit : y ≤ c*(h-1) := by
    have := Nat.mul_le_mul_left b (by omega : h+2 ≤ 4*(h-1))
    rw [← Nat.mul_assoc,Nat.mul_comm b 4] at this
    unfold y c
    rw [Nat.add_mul,Nat.one_mul]
    omega
  have quad : square h ≤ y^3 :=
    Nat.le_trans (Nat.mul_le_mul above above)
      (by rw [← Nat.pow_two]; exact Nat.pow_le_pow_right pos (by decide))
  have linear : b*h+1 ≤ y^3 := by
    have hy : b*h+1 ≤ y := Nat.succ_le_succ (Nat.mul_le_mul_left b (by omega))
    exact Nat.le_trans hy (by
      have := Nat.pow_le_pow_right pos (by decide : 1 ≤ 3)
      rwa [Nat.pow_one] at this)
  have small : (1+L+U)*y^3 < b^(h-1) := by
    have hp : 0 < (1+L+U)*c^3 := Nat.mul_pos (by omega) (Nat.pow_pos (by unfold c; omega))
    calc
      _ ≤ (1+L+U)*(c*(h-1))^3 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left fit _)
      _ = (1+L+U)*c^3*(h-1)^3 := by rw [Nat.mul_pow, Nat.mul_assoc]
      _ < (1+L+U)*c^3*((h-1)^3+1) := Nat.mul_lt_mul_of_pos_left (Nat.lt_succ_self _) hp
      _ ≤ b^(h-1) := large (h-1) (by omega)
  rw [Nat.add_mul,Nat.add_mul,Nat.one_mul] at small
  have := Nat.mul_le_mul_left L linear
  change square h + L*(b*h+1) + U*y^3 < _
  omega

/-- An exact path under the first-growth coefficient from a delayed
start has linear peak. The height F may vary with the order. -/
def Delay (b : Nat) (a : Int) (allow : Int → Prop) (U L : Nat) : Prop :=
  ∀ {p : Int} {F lo hi : Nat} {x : Nat → Nat}, U*(F+1)^2 ≤ lo → lo ≤ hi → x lo ≤ F →
    ExactPortion b a lo hi x → allow p → PortionPhase b a lo hi x p →
      x hi ≤ L*(F+1)

theorem delay (hb : 2 ≤ b) (peak : LinearPeak b a K allow)
    (rot : ∀ n, 8 ≤ n → Rotates (b^n) allow) (top : a ≤ ↑(b-1 : Nat)) :
    ∃ U L, Delay b a allow U L := by
  obtain ⟨U,L,law⟩ := quadratic_delay hb peak rot top
  exact ⟨U,L,fun {_ _ _ _ _} late le small path ok phase =>
    (law (Int.le_refl _) late le small path ok phase).1⟩

/-- Subtract q whole cells in both coordinates. No carry at the
leading digit occurs anywhere below b^h. -/
theorem translate (hb : 2 ≤ b) (hh : 1 ≤ h) (seg : ExactPortion b a lo hi x)
    (start : q*b^(h-1) ≤ lo) (stop : hi ≤ b^h)
    (above : ∀ i, lo ≤ i → i ≤ hi → q*b^(h-1) ≤ x i)
    (under : ∀ i, lo ≤ i → i < hi → x i < b^h) :
    ExactPortion b a (lo-q*b^(h-1)) (hi-q*b^(h-1)) (cut (q*b^(h-1)) x) := by
  let T := q*b^(h-1)
  have add (y : Nat) (l : T ≤ y) (u : y < b^h) :
      digits b y = q + digits b (y-T) := by
    have := digits_top (q:=q) (t:=y-T) hb hh (by change T+(y-T)<_; omega)
    change digits b (T+(y-T)) = _ at this
    rwa [Nat.add_sub_of_le l] at this
  intro i l u
  change lo-T ≤ i at l
  change i < hi-T at u
  have low : lo ≤ T+i := by change T ≤ lo at start; omega
  have high : T+i < hi := by omega
  have pos := above _ low (Nat.le_of_lt high)
  have pos' := above (T+i+1) (by omega) high
  have eq := seg _ low high
  rw [Chart.positive,add _ pos (under _ low high),
    add (T+i) (Nat.le_add_right _ _) (by omega),Nat.add_sub_cancel_left] at eq
  change (↑(x (T+(i+1))-T : Nat) : Int) = Chart.positive b a i (x (T+i)-T)
  rw [← Nat.add_assoc,Chart.positive]
  change T ≤ _ at pos pos'
  omega

theorem jump (seg : BeforeTop b a (b^h) lo hi x) (hb : 2 ≤ b) (large : a.toNat ≤ h)
    (low : lo ≤ t) (high : t ≤ j) (top : j ≤ hi) :
    x j ≤ x t + (j-t)*(b*h) := by
  have size : (b-1)*h+h = b*h := by
    rw [← Nat.succ_mul,show (b-1).succ=b by omega]
  induction j with
  | zero => rw [show t = 0 by omega]; omega
  | succ j ih =>
    by_cases eq : t = j+1
    · rw [eq]; omega
    have le : t ≤ j := by omega
    have prev := ih le (by omega)
    have step := seg.portion.growth hb (by omega) top (seg.below j (by omega) top)
    rw [show j+1-t = (j-t)+1 by omega,Nat.succ_mul]
    omega

/-- A delayed excess gets W whole cells at the scale of its time
horizon, in addition to the linear allowance. W=0 gives Delay. -/
def Pace (b : Nat) (a : Int) (allow : Int → Prop) (U L W : Nat) : Prop :=
  ∀ {p : Int} {k F lo hi : Nat} {x : Nat → Nat},
    U*(F+1)^2 ≤ lo → lo ≤ hi → hi ≤ b^(k+1) → x lo ≤ F →
    ExactPortion b a lo hi x → allow p → PortionPhase b a lo hi x p →
      x hi ≤ W*b^k+L*(F+1)

theorem Delay.pace (late : Delay b a allow U L) : Pace b a allow U L 0 := by
  intro p k F lo hi x wait le _ init seg ok phase
  simpa only [Nat.zero_mul,Nat.zero_add] using late wait le init seg ok phase

/-- The large-gap implication applies to every permitted portion,
including one whose first input is strictly after the cut. -/
theorem below_pace {W k : Nat} (hb : 2 ≤ b) (hh : 1 ≤ h) (large : a.toNat ≤ h)
    (late : Pace b a allow U L W) (rot : Rotates (b^(h-1)) allow)
    (seg : BeforeTop b a (b^h) lo hi x) (ok : allow p) (phase : PortionPhase b a lo hi x p)
    (order : lo ≤ hi) (endtime : hi ≤ b^h)
    (span : hi-q*b^(h-1) ≤ b^(k+1))
    (first : q*b^(h-1) ≤ hi)
    (behind : x (max lo (q*b^(h-1))) + gap b U h < q*b^(h-1)) :
    x hi ≤ q*b^(h-1)+(W*b^k+L*(b*h+1)) := by
  let T := q*b^(h-1)
  let s := max lo T
  change x s + gap b U h < T at behind
  have ls : lo ≤ s := Nat.le_max_left _ _
  have start : T ≤ s := Nat.le_max_right _ _
  have small : (b-1)*h + a.toNat ≤ b*h := by
    have := Nat.succ_mul (b-1) h
    rw [show (b-1).succ=b by omega] at this
    omega
  by_cases hit : T ≤ x hi
  · obtain ⟨i,l,u,bound,above⟩ := seg.excess_start hb ls (by unfold s T; omega)
      (Nat.le_refl hi) (by omega : x s ≤ T+b*h) small hit
    have wait : U*(b*h+1)^2 ≤ i-T := by
      apply Nat.le_of_not_gt
      intro early
      have move := jump seg hb large ls l u
      have room : (i-s)*(b*h) ≤ gap b U h := by
        rw [gap,Nat.pow_succ,← Nat.mul_assoc U]
        exact Nat.mul_le_mul (by omega) (by omega)
      have := above _ (Nat.le_refl _) u
      omega
    have path := translate hb hh (seg.portion.restrict (Nat.le_trans ls l) (Nat.le_refl _))
      (Nat.le_trans start l) endtime above (fun t lt ht => seg.below t (by omega) ht)
    have tag := (phase.restrict (Nat.le_trans ls l) (Nat.le_refl _)).matched
      (Nat.le_trans start l) first above
    have init : cut T x (i-T) ≤ b*h := by rw [cut,Nat.add_sub_of_le (by omega : T ≤ i)]; omega
    have est := late wait (by omega : i-T ≤ hi-T) span init path
      (rot T (Nat.dvd_mul_left _ _) p ok) tag
    rw [cut,Nat.add_sub_of_le (by exact first : T ≤ hi)] at est
    change _ ≤ T+_
    omega
  exact Nat.le_trans (Nat.le_of_not_ge hit) (Nat.le_add_right _ _)

/-- The large-gap implication applies to every permitted portion,
including one whose first input is strictly after the cut. -/
theorem below (hb : 2 ≤ b) (hh : 1 ≤ h) (large : a.toNat ≤ h)
    (late : Delay b a allow U L) (rot : Rotates (b^(h-1)) allow)
    (seg : BeforeTop b a (b^h) lo hi x) (ok : allow p) (phase : PortionPhase b a lo hi x p)
    (order : lo ≤ hi) (endtime : hi ≤ b^h)
    (first : q*b^(h-1) ≤ hi)
    (behind : x (max lo (q*b^(h-1))) + gap b U h < q*b^(h-1)) :
    x hi ≤ q*b^(h-1)+L*(b*h+1) := by
  have span : hi-q*b^(h-1) ≤ b^(h-1+1) := by
    rw [Nat.sub_add_cancel hh]
    omega
  simpa only [Nat.zero_mul,Nat.zero_add] using
    below_pace hb hh large late.pace rot seg ok phase order endtime span first behind

end Classification.General.CutGap
