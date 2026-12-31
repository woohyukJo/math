import Classification.General.ExitEval

/-! The last-cell bound survives passage from a to a+η. Negative
translated deficits still correspond to a one-digit actual deficit,
so the last input is handled without extending the digit function. -/
namespace Classification.General.ExitEval

open PeakWord

variable {b u v w y η : Nat} {a : Int}

def Aligned (b η w v : Nat) := (↑(b-1 : Nat) : Int) ∣ (w:Int)-η-v

theorem digit_dvd (hb : 2 ≤ b) (w : Nat) :
    (↑(b-1 : Nat) : Int) ∣ (digits b w : Int)-w := by
  apply Int.dvd_of_emod_eq_zero
  rw [← Int.emod_eq_emod_iff_emod_sub_eq_zero,← Int.ofNat_emod,← Int.ofNat_emod,digits_mod hb]

theorem progression (aligned : Aligned b η w v) (large : η ≤ w) :
    (w-η)%(b-1)=v%(b-1) := by
  apply Int.ofNat_inj.mp
  rw [Int.ofNat_emod,Int.ofNat_emod,Int.emod_eq_emod_iff_emod_sub_eq_zero,Int.ofNat_sub large]
  exact Int.emod_eq_zero_of_dvd aligned

theorem max_dvd (hb : 11 ≤ b) (fit : v < b^5) :
    (↑(b-1 : Nat) : Int) ∣ (fast5 b v : Int)-2*v := by
  obtain ⟨y,_,mod,eq⟩ := (fast5_envelope hb (Nat.le_refl _)).attained fit
  have dv : (↑(b-1 : Nat) : Int) ∣ (y:Int)-v := by
    apply Int.dvd_of_emod_eq_zero
    rw [← Int.emod_eq_emod_iff_emod_sub_eq_zero,← Int.ofNat_emod,← Int.ofNat_emod,mod]
  rw [← eq,show ((↑(y+digits b y : Nat)):Int)-2*v =
    ((digits b y : Int)-y)+2*((y:Int)-v) by omega]
  exact Int.dvd_add (digit_dvd (by omega) _) (by rw [show ∀ v : Int, 2*v=v+v from fun _ => by omega]; exact Int.dvd_add dv dv)

theorem lifted (hb : 11 ≤ b) (shift : η < b) (limit : v < b^5)
    (close : w ≤ v+η) (same : Aligned b η w v) :
    w+digits b w ≤ fast5 b v+2*η := by
  have base : 2 ≤ b := by omega
  by_cases low : w < η
  · rw [digits_small base w (by omega)]
    omega
  have cap := (fast5_envelope hb (Nat.le_refl _)).dominates limit
    (by omega : w-η ≤ v) (progression same (by omega))
  have add := digit_translate base (w-η) η
  rw [Nat.sub_add_cancel (by omega : η ≤ w)] at add
  omega

theorem update (hb : 11 ≤ b) (shift : η < b) (clock : u < b^4) (limit : v < b^5)
    (close : w ≤ v+η) (same : Aligned b η w v)
    (step : (y:Int) = w + (digits b w : Int) - (a+η) - digits b u) :
    (y:Int) ≤ output b a u v+η ∧
      (0 ≤ output b a u v → Aligned b η y (output b a u v).toNat) := by
  have := lifted hb shift limit close same
  rw [output,sum4_eq (by omega) clock]
  refine ⟨by omega,?_⟩
  intro pos
  unfold Aligned at *
  rw [Int.toNat_of_nonneg pos,show (y:Int)-η-((fast5 b v : Int)-a-digits b u) =
    ((digits b w : Int)-w) + 2*((w:Int)-η-v) - ((fast5 b v : Int)-2*v) by omega]
  exact Int.dvd_sub (Int.dvd_add (digit_dvd (by omega) _)
    (by rw [show ∀ v : Int, 2*v=v+v from fun _ => by omega]; exact Int.dvd_add same same)) (max_dvd hb limit)

end Classification.General.ExitEval
