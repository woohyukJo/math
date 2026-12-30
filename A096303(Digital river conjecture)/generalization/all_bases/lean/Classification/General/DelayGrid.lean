import Classification.General.MultipleShift
import Classification.General.AlignedLaunch

/-!
Reduction of a delay d*b^p to d*b^(p-1), d = 1 or 2.
WeightedBridge §4 and CenteredCells §6.1 use the same physical clocks.
A hit one step after the fast deadline starts the new grid at local
clock one. An earlier hit leaves a reverse wait at the new level.
-/
namespace Classification.General.Launch

open ChangingShift

variable {b h d p I M N start stop E : Nat} {C : Int}
  {allow : Int → Prop} {X : Nat → Int}

/-- A cell from which the comparison with shift d*b^p can propagate.
The starting level may be higher-order than the cell width. -/
def GridStart (b h d p start : Nat) (X : Nat → Int) : Prop :=
  ∃ B k : Nat, ((B = 0 ∧ k = h) ∨ WaitLevel.Exact b B k) ∧ p ≤ k ∧
    start ≤ d*b^p+B ∧ B+b^p ≤ MultipleShift.offset b h p d ∧
    (WaitLevel.Close b B k (X (d*b^p+B)) ∨ (B : Int) ≤ X (d*b^p+B+1))

/-- Information at a requested shifted endpoint E. -/
def Watched (b h p E : Nat) (x : Int) : Prop :=
  0 ≤ x ∧ ∃ Y k, E ≤ Y ∧ Y < b^h ∧ p ≤ k ∧ WaitLevel.Exact b Y k ∧ WaitLevel.Close b Y k x

private theorem shift_cost (hb : 2 ≤ b) (small : d < b) (C : Int) (p : Nat) :
    C+d = C+digits b (d*b^p) := by
  rw [digits_shift hb,digits_small hb _ small]

theorem GridStart.initial (hb : 11 ≤ b) (hp : p+2 ≤ h) (hd : 1 ≤ d) (small : d ≤ 2)
    (init : WaitLevel.Close b 0 h (X (d*b^p))) :
    GridStart b h d p (d*b^p) X := by
  have level := MultipleShift.offset_order (by omega : 2 ≤ b) hp hd (by omega)
  exact ⟨0,h,.inl ⟨rfl,rfl⟩,by omega,by omega,by simpa using level.lower,.inl init⟩

/-- Propagate to any aligned physical time E at or beyond the
scheduled change. The requested level is expressed in shifted time. -/
theorem GridStart.travel (grid : GridStart b h d p start X)
    (kit : Kit b p I M C allow) (run : Free b h (C+d) allow X start stop)
    (high : (Reverse.margin b : Int) ≤ C+↑(b-1 : Nat))
    (hp : p+2 ≤ h) (hd : 1 ≤ d) (small : d ≤ 2)
    (past : clock b h p ≤ E) (last : E ≤ stop) (top : E ≤ b^h) (aligned : b^p ∣ E) :
    Watched b h p (E-d*b^p) (X E) := by
  have hb := kit.base
  have hb2 : 2 ≤ b := by omega
  have gap := MultipleShift.offset_add hb2 hp (by omega : d < b)
  have pos := Nat.mul_pos hd (Nat.pow_pos (n := p) (by omega : 0 < b))
  have div := Nat.dvd_mul_left (b^p) d
  obtain ⟨B,k,level,wide,lo,reach,init⟩ := grid
  have w := kit.propagate (E := E-d*b^p) run (shift_cost hb2 (by omega) C p) high
    div level wide lo (by omega) (by omega) (Nat.dvd_sub aligned div) (by omega) init
  rw [Nat.add_sub_of_le (by omega : d*b^p ≤ E)] at w
  exact w

/-- Reach the pivot I on the fast comparison. The elapsed time stays
within one time cell while the spatial target spans d cells. -/
theorem GridStart.fast_hit (grid : GridStart b h d p start X)
    (kit : Kit b p I M C allow) (run : Free b h (C+d) allow X start stop)
    (high : (Reverse.margin b : Int) ≤ C+↑(b-1 : Nat))
    (hp : p+2 ≤ h) (hd : 1 ≤ d) (small : d ≤ 2) (long : b^h-b^(h-1) ≤ stop) :
    ∃ j ≤ d*b^(p-1)+1, (clock b h p : Int) ≤ X (clock b h p+j) := by
  have hb := kit.base
  have hb2 : 2 ≤ b := by omega
  have large := kit.width
  have small' : d < b := by omega
  have gap := MultipleShift.offset_add hb2 hp small'
  have space := clock_room hb hp
  have div := Nat.dvd_trans (Nat.pow_dvd_pow b (Nat.le_succ p)) (clock_order hb2 hp).dvd
  obtain ⟨_,Y,m,above,_,hm,order,close⟩ := grid.travel kit run high hp hd small
    (Nat.le_refl _) (by omega) (by omega) div
  have ready := MultipleShift.close_for_boost hb hp (by omega) hd small' above hm order close
  have cell : Cell b h p p (clock b h p) (MultipleShift.offset b h p d) :=
    ⟨div,.inr (MultipleShift.offset_order hb2 hp hd small'),Nat.le_refl _⟩
  have cost := MultipleShift.coefficient hb2 hp hd small' C
  obtain ⟨B,k,_,_,lo,bound,_⟩ := grid
  have result := kit.fast cell run hd small'
    (fun _ hy => MultipleShift.digits_offset_add hb2 hp hd small' hy)
    (by omega) (by omega) (by omega) (by omega) ready
  rw [gap] at result
  exact result

/-- Move the origin forward to I while dividing the shift by the
base. The final step of the fast estimate may fall one tick beyond
the new grid origin. -/
theorem GridStart.change (grid : GridStart b h d p start X)
    (kit : Kit b p I M C allow) (run : Free b h (C+d) allow X start stop)
    (high : (Reverse.margin b : Int) ≤ C+↑(b-1 : Nat))
    (hp : p+2 ≤ h) (hd : 1 ≤ d) (small : d ≤ 2) (long : b^h-b^(h-1) ≤ stop) :
    GridStart b h d (p-1) start X := by
  have hb := kit.base
  have hb2 : 2 ≤ b := by omega
  have large := kit.width
  have small' : d < b := by omega
  have order := clock_order hb2 hp
  have space := clock_room hb hp
  have gap := MultipleShift.offset_add hb2 hp small'
  have fit := (MultipleShift.next_room hb (by omega) hp small).2
  have short := MultipleShift.width_lt hb2 small' (p-1)
  rw [Nat.sub_add_cancel (by omega : 1 ≤ p)] at short
  have lower := clock_lower hb2 hp
  obtain ⟨j,deadline,hit⟩ := grid.fast_hit kit run high hp hd small long
  obtain ⟨B,k,_,_,lo,bound,_⟩ := grid
  have start_le : start ≤ clock b h p := by omega
  refine ⟨clock b h p,p+1,.inr order,by omega,by omega,fit,?_⟩
  let U := d*b^(p-1)
  change j ≤ U+1 at deadline
  rcases Nat.eq_or_lt_of_le deadline with late|onTime
  · right
    rw [show d*b^(p-1)+clock b h p+1 = clock b h p+j by unfold U at late; omega]
    exact hit
  left
  let t := clock b h p+j-U
  have init : (clock b h p : Int) ≤ X (U+t) := by
    rw [show U+t = clock b h p+j by unfold t U; omega]
    exact hit
  have steps := run.lower (B := t) (E := clock b h p)
    (shift_cost hb2 small' C (p-1)) (by unfold t U; omega) (by omega)
  have near : clock b h p ≤ t+b^(p+1) := by
    have le : b^p ≤ b^(p+1) := Nat.pow_le_pow_right (by omega) (Nat.le_succ p)
    unfold t U
    omega
  obtain ⟨_,Y,m,ge,_,hm,ord,_,close⟩ :=
    kit.wait.wait (X := fun i => X (U+i)) order (Nat.le_succ p) (by omega : clock b h p < b^h)
      near init (by unfold t; omega) (Nat.le_refl _) steps
  exact at_clock hb hp (by omega) ge ord close

/-- The cutoff N remains fixed as h grows. The same early comparison
and margin are used at all intermediate powers. -/
structure DelayPlan (b N I M : Nat) (C : Int) (allow : Int → Prop) : Prop where
  kits : ∀ p ≥ N, Kit b p I M C allow
  high : (Reverse.margin b : Int) ≤ C+↑(b-1 : Nat)

theorem Early.delay_plan (early : Early b C allow) (hb : 11 ≤ b)
    (high : (Reverse.margin b : Int) ≤ C+↑(b-1 : Nat)) {p₀ : Nat}
    (rot : ∀ p, p₀ ≤ p → Matched.Rotates (b^p) allow) :
    ∃ N I M, DelayPlan b N I M C allow := by
  obtain ⟨I,M,N,kits⟩ := early.kits hb rot
  exact ⟨N,I,M,kits,high⟩

namespace DelayPlan

variable (plan : DelayPlan b N I M C allow)
include plan

theorem base : 11 ≤ b := (plan.kits N (Nat.le_refl _)).base

theorem width : 6 ≤ N := (plan.kits N (Nat.le_refl _)).width

/-- All scheduled shifts are available, down to the fixed order N. -/
theorem grid (hd : 1 ≤ d) (small : d ≤ 2)
    (run : Free b h (C+d) allow X (d*b^(h-2)) stop)
    (init : WaitLevel.Close b 0 h (X (d*b^(h-2))))
    (long : b^h-b^(h-1) ≤ stop) (le : N ≤ p) (hp : p+2 ≤ h) :
    GridStart b h d p (d*b^(h-2)) X := by
  generalize rem : h-2-p = n
  induction n generalizing p with
  | zero =>
    have eq : p = h-2 := by omega
    subst p
    exact GridStart.initial plan.base hp hd small init
  | succ n ih =>
    have prev := ih (p := p+1) (by omega) (by omega) (by omega)
    have now := prev.change (plan.kits _ (by omega)) run plan.high (by omega) hd small long
    rwa [Nat.add_sub_cancel] at now

/-- At every aligned endpoint after the last change, the state
dominates a watched level up to that level's own deficit allowance. -/
theorem watched (hd : 1 ≤ d) (small : d ≤ 2)
    (run : Free b h (C+d) allow X (d*b^(h-2)) stop)
    (init : WaitLevel.Close b 0 h (X (d*b^(h-2)))) (hh : N+2 ≤ h)
    (past : b^h-b^(h-1) ≤ E) (last : E ≤ stop) (top : E ≤ b^h) (aligned : b^N ∣ E) :
    Watched b h N (E-d*b^N) (X E) := by
  have state := plan.grid hd small run init (Nat.le_trans past last) (Nat.le_refl N) hh
  have := clock_room plan.base hh
  exact state.travel (plan.kits N (Nat.le_refl _)) run plan.high hh hd small
    (by omega) last top aligned

end DelayPlan
end Classification.General.Launch
