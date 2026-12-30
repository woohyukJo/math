import Classification.General.DelayGrid
import Classification.General.Reach

/-!
The full and short endpoints of a delayed signed comparison. The
fixed shift gives a constant loss at P. At P-Q we retain the exact
order h-1 in the deficit bound, so that a final matched launch can
also be used at a different coefficient.
-/
namespace Classification.General.Launch

variable {b h d p I M N start stop : Nat} {A C : Int}
  {allow broad : Int → Prop} {X : Nat → Int}

theorem Free.enlarge (run : Free b h A allow X start stop)
    (inc : ∀ z, allow z → broad z) : Free b h A broad X start stop := by
  refine ⟨run.top,?_,run.steps⟩
  intro t lo hi
  obtain ⟨z,allowed,norm⟩ := run.tag t lo hi
  exact ⟨z,inc z allowed,norm⟩

/-- One height restriction suffices for both choices of d and both
endpoints. It depends only on the final shift and the base. -/
def delayCutoff (b N : Nat) := N+2+MultipleShift.loss b N 2

theorem cutoff_order (hh : delayCutoff b N ≤ h) : N+2 ≤ h := by
  unfold delayCutoff at hh
  omega

theorem cutoff_fits (hb : 2 ≤ b) (hh : delayCutoff b N ≤ h) (small : d ≤ 2) :
    MultipleShift.loss b N d ≤ (b-1)*h := by
  have := Nat.mul_le_mul_right (b^N) small
  have := Nat.le_mul_of_pos_left h (by omega : 0 < b-1)
  unfold delayCutoff at hh
  unfold MultipleShift.loss at *
  omega

namespace DelayPlan

variable (plan : DelayPlan b N I M C allow)
include plan

theorem top (hh : delayCutoff b N ≤ h) (hd : 1 ≤ d) (small : d ≤ 2)
    (run : Free b h (C+d) allow X (d*b^(h-2)) (b^h))
    (init : WaitLevel.Close b 0 h (X (d*b^(h-2)))) :
    ↑(b^h : Nat) ≤ X (b^h) + MultipleShift.loss b N d := by
  have hp := cutoff_order hh
  have hb := plan.base
  obtain ⟨_,Y,m,above,below,hm,order,close⟩ := plan.watched hd small run init hp
    (Nat.sub_le _ _) (Nat.le_refl _) (Nat.le_refl _) (Nat.pow_dvd_pow _ (by omega))
  exact MultipleShift.top_bound (by omega) (by omega) (by omega) above below hm order close

theorem short (hh : delayCutoff b N ≤ h) (hd : 1 ≤ d) (small : d ≤ 2)
    (run : Free b h (C+d) allow X (d*b^(h-2)) stop)
    (init : WaitLevel.Close b 0 h (X (d*b^(h-2)))) (long : b^h-b^(h-1) ≤ stop) :
    WaitLevel.Close b (b^h-b^(h-1)) (h-1) (X (b^h-b^(h-1))) ∧
    2*↑(b^h-b^(h-1) : Nat) ≤ 2*X (b^h-b^(h-1)) + 3*↑((b-1)*h : Nat) := by
  have hp := cutoff_order hh
  have hb := plan.base
  have large := plan.width
  have fit := cutoff_fits (by omega : 2 ≤ b) hh small
  have div := Nat.dvd_trans (Nat.pow_dvd_pow b (by omega : N ≤ h-1))
    (ChangingShift.short_order (by omega : 2 ≤ b) (by omega : 1 ≤ h)).dvd
  obtain ⟨_,Y,m,ge,lt,hm,order,close⟩ := plan.watched hd small run init hp
    (Nat.le_refl _) long (Nat.sub_le _ _) div
  exact ⟨MultipleShift.short_close hb hp (by omega) (by omega) fit ge lt hm order close,
    MultipleShift.short_bound hb hp (by omega) (by omega) fit ge lt hm order close⟩

/-- At block zero a delayed run in the lower group cannot remain
unheld through P when the full group has the common early condition.
Use a matched time and position pivot at P-Q. -/
theorem forces_at_cut {I' M' : Nat} (hh : delayCutoff b N ≤ h)
    (hd : 1 ≤ d) (small : d ≤ 2) (inc : ∀ z, allow z → broad z)
    (last : Kit b (h-1) I' M' (C+d) broad)
    (run : Free b h (C+d) allow X (d*b^(h-2)) (b^h))
    (init : WaitLevel.Close b 0 h (X (d*b^(h-2)))) : False := by
  let T := b^h-b^(h-1)
  have hb := plan.base
  have hp := cutoff_order hh
  have order := ChangingShift.short_order (by omega : 2 ≤ b) (by omega : 1 ≤ h)
  have cell : Cell b h (h-1) (h-1) T T := ⟨order.dvd,.inr order,Nat.le_refl _⟩
  have charge : Boost b (C+d) (Matched.coefficient b (C+d) T T) := by
    unfold Boost Matched.coefficient
    omega
  have low : d*b^(h-2) ≤ T := by
    have lt := MultipleShift.width_lt (by omega : 2 ≤ b) (by omega : d < b) (h-2)
    rw [show h-2+1=h-1 by omega] at lt
    exact Nat.le_trans (Nat.le_of_lt lt) order.lower
  have finish : T+b^(h-1) = b^h :=
    Nat.sub_add_cancel (Nat.pow_le_pow_right (by omega) (Nat.sub_le h 1))
  have close := (plan.short hh hd small run init (Nat.sub_le _ _)).1
  obtain ⟨i,hi,hit⟩ := last.land cell (run.enlarge inc) charge low (Nat.le_of_eq finish) (.inl close)
  rw [finish] at hit
  exact Int.not_le.mpr (run.top (T+i) (by omega) (by omega)) hit

theorem full_end (hh : delayCutoff b N ≤ h) (hd : 1 ≤ d) (small : d ≤ 2) :
    Physical.EndBound b h (d*b^(h-2)) 0 (C+d) allow := by
  intro X run init _ y exit
  have := plan.top hh hd small run init
  have hb := plan.base
  have := cutoff_fits (by omega : 2 ≤ b) hh small
  rw [Nat.mul_zero, Nat.zero_mul]
  omega

/-- Remove the leading time digit at Q. The remaining interval
starts at R, and after this translation has coefficient C+1. -/
theorem two_end (hh : delayCutoff b N ≤ h) :
    Physical.EndBound b h (b^(h-1)+b^(h-2)) 1 (C+↑(2 : Nat)) allow := by
  intro X run init last y exit
  have hp := cutoff_order hh
  have hb := plan.base
  have hb2 : 2 ≤ b := by omega
  have rot := (plan.kits (h-1) (by omega)).rotates
  have run' : Free b h ((C+↑(1 : Nat))+↑(1 : Nat)) allow X
      (1*b^(h-1)+1*b^(h-2)) (b^h) := by
    rw [Nat.one_mul,Nat.one_mul,show C+↑(1 : Nat)+↑(1 : Nat)=C+↑(2 : Nat) by omega]
    exact run
  have tail := Free.remove_top hb2 (by omega : 1 ≤ h) (by omega : 1 < b) run' rot last
  simp only [Nat.one_mul] at tail
  have start : WaitLevel.Close b 0 h (X (b^(h-1)+1*b^(h-2))) := by
    rw [Nat.one_mul]
    exact init
  have progress := (plan.short (X := fun t => X (b^(h-1)+t)) hh
    (Nat.le_refl 1) (by decide) (by simpa only [Nat.one_mul] using tail) start (Nat.le_refl _)).2
  have wide := Nat.pow_le_pow_right (by omega : 0 < b) (Nat.sub_le h 1)
  rw [Nat.add_sub_of_le wide,exit] at progress
  rw [Nat.mul_one]
  omega

end DelayPlan
end Classification.General.Launch
