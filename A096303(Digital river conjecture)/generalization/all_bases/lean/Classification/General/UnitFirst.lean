import Classification.General.UnitAdvance

/-!
At the lower coefficient, an early bound at height P and a linear
peak one coefficient down control the entire first clock interval.
This part has no unit-line exclusion among its assumptions.
-/
namespace Classification.General.UnitTurn

open Matched Projection

variable {b k r K G t lo hi : Nat} {d p : Int} {x : Nat → Nat} {allow : Int → Prop}

theorem first_bound (hb : 4 ≤ b) (cost : d ≤ 1) (cfg : Control b k K d d allow)
    (seg : BeforeTop b d (b^(k+2)) lo hi x)
    (ok : allow p) (phase : PortionPhase b d lo hi x p)
    (init : x lo ≤ square (k+2)) (l : lo ≤ t) (u : t ≤ hi) (stop : t ≤ b^(k+1)) :
    x t ≤ b^(k+1)+K*((b-1)*(k+2)+1+1) := by
  let P := b^(k+1)
  let T := 2*b^k
  have base : 2 ≤ b := by omega
  have small := cfg.fit
  by_cases atTop : P ≤ x t
  · have low : x lo < P := Nat.lt_of_le_of_lt init small
    obtain ⟨i,li,ui,entry,above⟩ := last_entry l (by omega : x lo ≤ P+((b-1)*(k+2)+1))
      (fun j lj uj under => by
        have h := seg.portion.growth base lj (by omega : j < hi)
          (seg.below _ lj (by omega))
        omega) atTop
    have late : T < i := by
      apply Nat.lt_of_not_ge
      intro early
      have bound := cfg.early_cell seg ok phase (by simp : (0:Nat)=0*b^(k+1))
        (by simpa using init) (by omega : max lo 0 ≤ i) (by omega) (by omega)
        (by rw [show (d+2-d).toNat = 2 by omega]; exact Nat.le_trans early (Nat.le_add_left _ _))
      have := above _ (Nat.le_refl _) ui
      unfold P at *
      omega
    have add (j) (lj : i ≤ j) (uj : j < t) :
        digits b j = digits b T+digits b (j-T) := by
      have h := digits_top (h:=k+1) (q:=2) (t:=j-T) base (by omega)
        (by rw [Nat.add_sub_cancel,show 2*b^k=T from rfl,Nat.add_sub_of_le (by omega : T ≤ j)]
            omega)
      rw [Nat.add_sub_cancel,show 2*b^k=T from rfl,Nat.add_sub_of_le (by omega : T ≤ j)] at h
      rwa [show digits b T = 2 by unfold T; rw [digits_shift base,digits_small base _ (by omega)]]
    have space (j) (lj : i ≤ j) (uj : j < t) :
        digits b (x j) = digits b P+digits b (x j-P) :=
      WidePrice.digits_low base (above _ lj (by omega)) (seg.below j (by omega) (by omega))
    obtain ⟨path,tag⟩ := WidePrice.strip base (seg.portion.restrict li u) (phase.restrict li u)
      (Nat.le_of_lt late) (by omega) above add space
    have lowered : coefficient b d T P ≤ d-1 := by
      unfold T P
      rw [coefficient,WidePrice.digit_one base,digits_shift base,digits_small base 2 (by omega)]
      omega
    have bound := cfg.peak lowered (by omega : i-T ≤ t-T) path
      (cfg.rotates T (Nat.dvd_mul_left _ _) p ok) tag
    rw [drop_eval _ _ (by omega : T ≤ i),drop_eval _ _ (by omega : T ≤ t)] at bound
    have := Nat.mul_le_mul_left K (by omega : x i-P+1 ≤ (b-1)*(k+2)+1+1)
    change _ ≤ P+_
    omega
  change _ ≤ P+_
  omega

theorem first (hb : 4 ≤ b) (cost : d ≤ 1) (cfg : Control b k K d d allow)
    (bound : G ≤ square (k+2)) (size : 2*r+1 ≤ k+1)
    (fit : K*((b-1)*(k+2)+1+1) < b^r) :
    First b d allow (k+1) ((b-1)*(k+1)) G := by
  intro p lo hi x order stop init seg ok phase
  have big := Nat.pow_le_pow_right (by omega : 0 < b) (by omega : r ≤ k+1)
  have small := Nat.le_trans init bound
  have upper (t) (l : lo ≤ t) (u : t ≤ hi) : x t < b^(k+1)+b^r := by
    have := first_bound hb cost cfg seg ok phase small l u (by omega)
    omega
  refine ⟨by have := upper hi order (Nat.le_refl _); omega,?_⟩
  intro eq
  subst hi
  by_cases old : lo ≤ b^(k+1)-b^r
  · exact settle hb (by decide : 1 ≤ 1) (by omega) cost (Nat.one_mul _).symm size
      (seg.portion.restrict old (Nat.le_refl _)) (fun t l u => upper _ (by omega) u)
  have linear := cfg.fit
  have estimate (t : Nat) (l : lo ≤ t) (u : t ≤ b^(k+1)) :
      x t ≤ b^(k+1)+(b-1)*(k+1) := by
    induction t with
    | zero => rw [show 0 = lo by omega]; omega
    | succ t ih =>
      by_cases entry : t+1 = lo
      · rw [entry]; omega
      have := ih (by omega) (by omega)
      have := end_step hb (by decide : 1 ≤ 1) (by omega) cost
        (Nat.one_mul (b^(k+1))).symm size (by omega : b^(k+1)-b^r ≤ t)
        u (upper t (by omega) (by omega)) (seg.portion t (by omega) u)
      omega
  exact estimate _ order (Nat.le_refl _)

end Classification.General.UnitTurn
