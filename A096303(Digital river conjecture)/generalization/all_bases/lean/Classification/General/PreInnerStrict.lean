import Classification.General.PreInnerCount

/-!
Strict passage without estimating a second recovery time. The existing
four-row barrier suffices from a start at any of the clocks 0 through 3.
One unit of coefficient slack allows five phase gains on the last block.
-/
namespace Classification.General.PreInner

open Barrier Reverse

/-- A putative miss. A first negative output has not been excluded by
the hypotheses. The proof rules it out before counting phases. -/
structure Miss (b n i : Nat) (A p : Int) (x : Nat → Int) : Prop where
  start : i ≤ 3
  nonneg : 0 ≤ x i
  stable : Projection.StableNonzero b p
  small : ∀ t, i ≤ t → t < b^(n-1) → x t < ↑(b^n : Nat)
  step : ∀ t, i ≤ t → t+1 < b^(n-1) → 0 ≤ x t →
    x (t+1) = Chart.positive b A t (x t).toNat
  phase : ∀ t, i ≤ t → t < b^(n-1) → 0 ≤ x t →
    Chart.Normal b A ⟨t,x t⟩ p

/-- The range is nonempty in every base from 128. -/
structure Band (b : Nat) (A : Int) : Prop where
  base : 128 ≤ b
  price : 3*↑(b-1 : Nat)+16 < 4*A
  upper : A ≤ ↑(b-1 : Nat)

variable {b n i t s u : Nat} {A p L : Int} {x : Nat → Int}

theorem Band.margin (h : Band b A) : ↑(Reverse.margin b)+1 ≤ A := by
  have := h.base
  have := h.price
  unfold Reverse.margin
  omega

theorem Miss.guard (path : Miss b n i A p x) (h : Band b A)
    (hl : i ≤ t) (early : t < b^(n-1)) (late : b^(n-1)+3 < t+b) :
    0 ≤ x t ∧ -4*↑(b-1 : Nat) ≤ excess b A t (x t) := by
  have hb := h.base
  have ha := h.price
  have start := Nat.mul_le_mul_left b path.start
  rw [Nat.mul_comm b 3] at start
  have safe : Safe b A.toNat x i := by
    have := path.nonneg
    unfold Safe
    omega
  have pay := h.margin
  have high : Reverse.margin b ≤ A.toNat := by omega
  have steps (j : Nat) (hj : i ≤ j) (hj' : j < t) (pos : 0 ≤ x j) :
      x j+digits b (x j).toNat + A.toNat - digits b j ≤ x (j+1) := by
    rw [path.step j hj (by omega) pos, Chart.positive]
    omega
  obtain ⟨⟨_,_,_,pos,_⟩,last⟩ := lag (by omega : 11 ≤ b) high hl (by omega) path.nonneg
    safe (fun j hj hj' => path.small j hj (by omega)) steps
  have low := last late
  unfold Safe at low
  unfold excess
  exact ⟨pos,by omega⟩

theorem Miss.gain (path : Miss b n i A p x) (h : Band b A) (hn : 2 ≤ n)
    (hl : i ≤ t) (early : t+1 < b^(n-1)) (late : b^(n-1)+3 < t+b)
    (mult : (↑(b-1 : Nat) : Int) ∣ L) (le : L ≤ excess b A t (x t)) :
    L ≤ excess b A (t+1) (x (t+1)) ∧
    (Good b (tag b p t) → L+↑(b-1 : Nat) ≤ excess b A (t+1) (x (t+1))) := by
  have hb := h.base
  have div : b ∣ b^(n-1) := by
    have := Nat.pow_dvd_pow b (by omega : 1 ≤ n-1)
    rwa [Nat.pow_one] at this
  obtain ⟨pos,bar⟩ := path.guard h hl (by omega) late
  have hit : x t < ↑(b*b^(n-1) : Nat) := by
    rw [← Nat.pow_succ', show (n-1).succ = n by omega]
    exact path.small t hl (by omega)
  exact last_step hb h.price div late (by omega) pos hit bar h.upper path.stable
    (path.phase t hl (by omega) pos) (path.step t hl early pos) mult le

theorem Miss.keep (path : Miss b n i A p x) (h : Band b A) (hn : 2 ≤ n)
    (hs : i ≤ s) (hl : s ≤ t) (early : t < b^(n-1)) (late : b^(n-1)+3 < s+b)
    (mult : (↑(b-1 : Nat) : Int) ∣ L) (le : L ≤ excess b A s (x s)) :
    L ≤ excess b A t (x t) := by
  obtain ⟨j,rfl⟩ := Nat.le.dest hl
  clear hl
  induction j with
  | zero => exact le
  | succ j ih =>
    rw [show s+j.succ=s+j+1 by omega] at early ⊢
    exact (path.gain h hn (by omega) early (by omega) mult (ih (by omega))).1

theorem Miss.block (path : Miss b n i A p x) (h : Band b A) (hn : 2 ≤ n)
    (hs : i ≤ s) (fit : s+2*(b/11) ≤ t) (early : t < b^(n-1)) (late : b^(n-1)+3 < s+b)
    (mult : (↑(b-1 : Nat) : Int) ∣ L) (le : L ≤ excess b A s (x s)) :
    L+↑(b-1 : Nat) ≤ excess b A t (x t) := by
  obtain ⟨j,hj,hj',good⟩ := good_block h.base path.stable s
  have prior := path.keep h hn hs hj (by omega) late mult le
  have next := (path.gain h hn (by omega) (by omega) (by omega) mult prior).2 good
  exact path.keep h hn (by omega) (by omega) early (by omega)
    (Int.dvd_add mult (Int.dvd_refl _)) next

/-- Five disjoint short intervals force the target by the clock just
before the deadline. -/
theorem strict (h : Band b A) (hn : 3 ≤ n) (path : Miss b n i A p x) : False := by
  have hb := h.base
  let Q := b^(n-1)
  let d := 2*(b/11)
  let s := Q-1-5*d
  have big : b ≤ Q := by
    have := Nat.pow_le_pow_right (by omega : 0 < b) (by omega : 1 ≤ n-1)
    rwa [Nat.pow_one] at this
  have init := path.start
  have size : 5*d+5 ≤ b := by unfold d; omega
  have first : i ≤ s := by unfold s; omega
  have start : Q+3 < s+b := by unfold s; omega
  have final : s+5*d+1 = Q := by unfold s; omega
  have base := (path.guard h first (by change s < Q; omega) start).2
  let D : Int := ↑(b-1 : Nat)
  have h2 : 2 ≤ n := by omega
  have run {j : Nat} {M : Int} (j1 : j < 5)
      (md : D ∣ M) (old : M ≤ excess b A (s+j*d) (x (s+j*d))) :
      M+D ≤ excess b A (s+(j+1)*d) (x (s+(j+1)*d)) := by
    have le := Nat.mul_le_mul_right d j1
    rw [Nat.succ_mul] at le ⊢
    exact path.block h h2 (by omega) (by unfold d at *; omega)
      (by change s+(j*d+d)<Q; omega) (by change Q+3<s+j*d+b; omega) md old
  have all (j : Nat) (hj : j ≤ 5) :
      ((j : Int)-4)*D ≤ excess b A (s+j*d) (x (s+j*d)) := by
    induction j with
    | zero => simpa only [Nat.zero_mul,Nat.add_zero,Int.ofNat_zero,Int.zero_sub] using base
    | succ j ih =>
      have e := run (j := j) hj (Int.dvd_mul_left _ _) (ih (by omega))
      rw [Int.natCast_succ,show (j : Int)+1-4 = ((j : Int)-4)+1 by omega,Int.add_mul,
          Int.one_mul]
      exact e
  have out := all 5 (Nat.le_refl _)
  have miss := path.small (s+5*d) (by omega) (by change s+5*d<Q; omega)
  have eq : b*(s+5*d)+b = b^n := by
    rw [← Nat.mul_succ, show (s+5*d).succ=Q from final,show Q = b^(n-1) from rfl,← Nat.pow_succ',
      show (n-1).succ=n by omega]
  have ha := h.upper
  unfold excess D at out
  omega

end Classification.General.PreInner
