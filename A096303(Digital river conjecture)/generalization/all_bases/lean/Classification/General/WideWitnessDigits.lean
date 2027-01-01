import Classification.General.WideWitnessEval
import Classification.General.ExitDeficit

/-! The signed two-digit digit sum is a lower bound for the change
from a nonnegative prefix. It has the same residue as its argument,
including when the proposed local height is negative. -/
namespace Classification.General.WideWitness

variable {b i q : Nat} {A v z : Int}

theorem digit_eq (hb : 2 ≤ b) (small : i < B b) : digit b i = digits b i := by
  have limit : i/b < b := (Nat.div_lt_iff_lt_mul (by omega : 0 < b)).mpr
    (by rwa [← Nat.pow_two] : i < b*b)
  rw [digit,digits_eq hb i,digits_small hb _ limit,Nat.add_comm]

theorem pos (hb : 2 ≤ b) : (0:Int) < ↑(B b) :=
  Int.ofNat_pos.mpr (Nat.pow_pos (by omega : 0 < b))

theorem local_bound (hb : 2 ≤ b) (v : Int) :
    0 ≤ v%↑(B b) ∧ (v%↑(B b)).toNat < B b := by
  have lo := Int.emod_nonneg v (Int.ne_of_gt (pos hb))
  have hi := Int.emod_lt_of_pos v (pos hb)
  omega

theorem discount (hb : 2 ≤ b) (small : v < ↑(B b)) : v/↑(B b) ≤ 0 := by
  have h := Int.ediv_lt_of_lt_mul (pos hb) (by simpa using small : v < 1*↑(B b))
  omega

theorem signed_cap (hb : 2 ≤ b) (small : v < ↑(B b)) : signed b v ≤ 2*↑(b-1 : Nat) := by
  have h := (local_bound hb v).2
  have := digits_power_bound (k:=2) hb h
  have := discount hb small
  rw [signed,digit_eq hb h]
  omega

theorem block_divides (hb : 2 ≤ b) :
    (↑(b-1 : Nat) : Int) ∣ (↑(B b) : Int)-1 := by
  have step := ExitEval.digit_dvd hb (B b)
  have one : digits b (B b) = 1 := by
    simpa only [Nat.one_mul] using (digits_shift hb 1 2).trans (digits_small hb 1 hb)
  rw [one,Int.ofNat_one] at step
  obtain ⟨l,h⟩ := step
  exact ⟨-l,by rw [Int.mul_neg]; omega⟩

theorem signed_mod (hb : 2 ≤ b) (v : Int) :
    (↑(b-1 : Nat) : Int) ∣ signed b v - v := by
  let r := v%↑(B b)
  let q := v/↑(B b)
  obtain ⟨lo,hi⟩ := local_bound hb v
  have split : (↑(B b) : Int)*q+r = v := Int.ediv_add_emod _ _
  have ctl := ExitEval.digit_dvd hb r.toNat
  rw [Int.toNat_of_nonneg (by exact lo : 0 ≤ r)] at ctl
  have prod : (↑(b-1 : Nat) : Int) ∣ ((↑(B b) : Int)-1)*q := by
    obtain ⟨f,eq⟩ := block_divides hb
    exact ⟨f*q,by rw [eq,Int.mul_assoc]⟩
  rw [signed,digit_eq hb hi]
  change _ ∣ (↑(digits b r.toNat) : Int)+q-v
  rw [show (↑(digits b r.toNat) : Int)+q-v = ((↑(digits b r.toNat) : Int)-r)-
        ((↑(B b) : Int)-1)*q by rw [Int.sub_mul,Int.one_mul]; omega]
  exact Int.dvd_sub ctl prod

theorem lower_prefix (hb : 2 ≤ b) (small : v < ↑(B b))
    (nonneg : 0 ≤ ↑(q*B b : Nat)+v) :
    ↑(digits b q)+signed b v ≤ (digits b ((↑(q*B b : Nat) : Int)+v).toNat : Int) := by
  let l := v/↑(B b)
  let r := v%↑(B b)
  obtain ⟨low,high⟩ := local_bound hb v
  have cost : l ≤ 0 := discount hb small
  have split : (↑(B b) : Int)*l+r = v := Int.ediv_add_emod _ _
  have nz : (0:Int) ≤ (q : Int)+l := by
    apply Int.le_of_not_gt
    intro neg
    have bound := Int.mul_le_mul_of_nonneg_left (by omega : (q:Int)+l ≤ -1)
      (Int.le_of_lt (pos hb))
    rw [Int.mul_add,Int.mul_comm _ (q:Int),← Int.ofNat_mul,Int.mul_neg,Int.mul_one] at bound
    have := Int.emod_lt_of_pos v (pos hb)
    unfold r at split
    omega
  let j := ((q:Int)+l).toNat
  have hj : (j:Int) = (q:Int)+l := Int.toNat_of_nonneg nz
  have eq : ((↑(q*B b : Nat) : Int)+v).toNat = j*b^2+r.toNat := by
    apply Int.ofNat_inj.mp
    rw [Int.toNat_of_nonneg nonneg,Int.ofNat_add,Int.ofNat_mul,Int.toNat_of_nonneg
      (by exact low : 0 ≤ r),Int.ofNat_mul,hj,Int.add_mul]
    change (q:Int)*↑(B b)+v = (q:Int)*↑(B b)+l*↑(B b)+r
    rw [Int.mul_comm l]
    omega
  have grow := PeakWord.digit_translate hb j (q-j)
  rw [Nat.add_sub_of_le (by omega : j ≤ q)] at grow
  rw [eq,digits_prefix hb _ _ _ high,signed,digit_eq hb high]
  change ↑(digits b q)+((digits b r.toNat:Int)+l) ≤ ↑(digits b j+digits b r.toNat : Nat)
  omega

theorem clip_le (hb : 2 ≤ b) (z v : Int) : clip b z v ≤ v := by
  unfold clip
  split
  · exact Int.le_refl _
  have := Int.emod_nonneg (z-v) (by omega : (↑(b-1 : Nat):Int) ≠ 0)
  omega

theorem clip_mod (b : Nat) (z v : Int) : clip b z v % ↑(b-1 : Nat) = v%↑(b-1 : Nat) := by
  unfold clip
  split
  · rfl
  rw [Int.emod_eq_emod_iff_emod_sub_eq_zero,
    show z-(z-v)%↑(b-1 : Nat)-v = z-v-(z-v)%↑(b-1 : Nat) by omega,
    Int.sub_emod,Int.emod_emod,Int.sub_self,Int.zero_emod]

end Classification.General.WideWitness
