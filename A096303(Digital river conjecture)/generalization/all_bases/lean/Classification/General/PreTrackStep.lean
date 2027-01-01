import Classification.General.PreTrackAttach
import Classification.General.ProgressionMax

/-! Once attached, preserve the gap on both sides of the origin.
The digit sum at the reference input is estimated after prefixing
one mesh block if the local tracked input is negative. -/
namespace Classification.General.PreTrack

variable {b g a q l lo hi t d y : Nat} {p Z : Int}
    {z : Nat → Int} {x : Nat → Nat}

theorem Price.keep (h : Price b g a) (small : d ≤ gap b a g) (eq : ↑d=(y:Int)-Z)
    (actual : Chart.Normal b a ⟨t,Z⟩ p) (ref : Chart.Normal b g ⟨t,y⟩ p) :
    d+digits b d+g ≤ gap b a g+a := by
  have cost := h.raise
  have tag : Chart.phase g ⟨t,y⟩%↑(b-1)=Chart.phase a ⟨t,Z⟩%↑(b-1) :=
    ref.trans actual.symm
  rw [Int.emod_eq_emod_iff_emod_sub_eq_zero] at tag
  have same : d%(b-1)=(gap b a g)%(b-1) := by
    rw [← digits_mod h.hb (gap b a g),h.digit]
    apply Int.ofNat_inj.mp
    rw [Int.ofNat_emod,Int.ofNat_emod,Int.emod_eq_emod_iff_emod_sub_eq_zero,
      show (d:Int)-↑(a-g:Nat)=Chart.phase g ⟨t,y⟩-Chart.phase a ⟨t,Z⟩
        by simp only [Chart.phase]; omega]
    exact tag
  have short := h.small
  have long := Nat.lt_trans short (Nat.pow_lt_pow_succ h.hb)
  have cap := PeakWord.progression_le (by have := h.base; omega : 11 ≤ b) long small same
  rw [PeakWord.progressionMax,if_neg (by omega),h.digit] at cap
  omega

theorem Price.borrow (h : Price b g a) (cost : 2*l+2 ≤ b) (bound : y < l*b^(meshExtra b+24))
    (neg : Z < 0) (close : (y:Int) ≤ Z+↑(gap b a g)) :
    1+digits b y+digits b (-1-Z).toNat ≤ (b-1)*(meshExtra b+24)+digits b ((y:Int)-Z).toNat := by
  have base := h.hb
  have pos : 0 < b^(meshExtra b+24) := Nat.pow_pos (by omega)
  have short := Nat.lt_of_lt_of_le h.small
    (Nat.pow_le_pow_right (by omega : 0 < b) (by omega : 3 ≤ (meshExtra b+24)))
  have days := digits_complement base (meshExtra b+24) (-1-Z).toNat (by omega)
  have rejoin := digits_add_le b (b^(meshExtra b+24)-1-(-1-Z).toNat) ((y:Int)-Z).toNat
  rw [show b^(meshExtra b+24)-1-(-1-Z).toNat+((y:Int)-Z).toNat=b^(meshExtra b+24)+y by omega] at rejoin
  have head := (Nat.div_lt_iff_lt_mul pos).mpr bound
  have low := Nat.mod_lt y pos
  have split := digits_prefix base (y/b^(meshExtra b+24)) (meshExtra b+24) _ low
  have up := digits_prefix base (y/b^(meshExtra b+24)+1) (meshExtra b+24) _ low
  have eq := Nat.div_add_mod y (b^(meshExtra b+24))
  rw [Nat.mul_comm] at eq
  rw [eq,digits_small base (y/b^(meshExtra b+24)) (by omega)] at split
  rw [Nat.succ_mul,show y/b^(meshExtra b+24)*b^(meshExtra b+24)+b^(meshExtra b+24)+y%b^(meshExtra b+24)=b^(meshExtra b+24)+y by omega,
    digits_small base (y/b^(meshExtra b+24)+1) (by omega)] at up
  omega

namespace Follow
variable (f : Follow b g a q l hi p z)
include f

theorem preserve (run : ExactPortion b g lo hi x) (phase : PortionPhase b g lo hi x p)
    (under : ∀ t, lo ≤ t → t < hi → x t < l*b^(meshExtra b+24))
    (left : lo ≤ t) (right : t < hi) (close : (x t:Int) ≤ z t+↑(gap b a g)) :
    (x (t+1):Int) ≤ z (t+1)+↑(gap b a g) := by
  have ref := run _ left right
  unfold Chart.positive at ref
  by_cases low : z t ≤ (x t:Int)
  · let d := ((x t:Int)-z t).toNat
    have eq : (d:Int)=(x t:Int)-z t := Int.toNat_of_nonneg (by omega)
    have cap := f.price.keep (by omega : d ≤ gap b a g) eq
      (f.phase t (by omega)) (phase t left (by omega))
    by_cases pos : 0 ≤ z t
    · have step := f.pos t right pos
      unfold Chart.positive at step
      have add := digits_add_le b (z t).toNat d
      rw [show (z t).toNat+d=x t by omega] at add
      omega
    have corr := f.price.borrow f.short (under t left right) (by omega) close
    have size := safe_size f.price.base (by have := f.order;omega : 24≤q)
    have small := f.price.width
    have step := f.neg t right (by omega) (by unfold radius floor at size; omega)
    have cost := Nat.mul_le_mul_left (b-1) f.order
    unfold d at cap
    omega
  have hb := f.price.base
  have := f.price.fast_entry
  have := f.price.raise
  have head : x t < b^(meshExtra b+25) := by
    have := f.short
    rw [Nat.pow_succ' (n:=(meshExtra b+24))]
    exact Nat.lt_of_lt_of_le (under t left right) (Nat.mul_le_mul_right _ (by omega))
  have := digits_power_bound f.price.hb head
  have extent := f.price.extent
  rw [Nat.mul_add (b-1) (meshExtra b)] at extent this
  have step := f.pos t right (by omega)
  unfold Chart.positive at step
  have := f.price.square
  have := f.price.width
  omega

theorem finish (run : ExactPortion b g lo hi x) (phase : PortionPhase b g lo hi x p)
    (under : ∀ t, lo ≤ t → t < hi → x t < l*b^(meshExtra b+24))
    (entry : x lo ≤ (b-1)*(meshExtra b+24)+g) (order : lo ≤ hi) (hit : l*b^(meshExtra b+24) ≤ x hi) (pos : 1 ≤ l) :
    ↑(l*b^(meshExtra b+24):Nat) ≤ z hi+↑(gap b a g) := by
  obtain ⟨j,left,right,close⟩ := f.attach run entry order hit pos
  have all (i : Nat) (l : j ≤ i) (u : i ≤ hi) : (x i:Int) ≤ z i+↑(gap b a g) := by
    induction i with
    | zero => rwa [show 0=j by omega]
    | succ i ih =>
      by_cases eq : i+1=j
      · rwa [eq]
      exact f.preserve run phase under (by omega) u (ih (by omega) (by omega))
  exact Int.le_trans (Int.ofNat_le.mpr hit) (all hi right (Nat.le_refl _))

end Follow
end Classification.General.PreTrack
