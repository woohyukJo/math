import Classification.General.CenterEval
import Classification.General.ProgressionMax

/-! Inversion of the nondecreasing map x + s(x) on a single
progression inside a three-digit block. The bounded evaluator may
test just three consecutive predecessors, including for a negative
target. -/
namespace Classification.General.Center

variable {b m n : Nat} {r w x y : Int}

def value (b : Nat) (x : Int) : Int := x + digits b x.toNat

theorem gap (lt : x < y) (same : y%↑m = x%↑m) : x+m ≤ y := by
  have div := Int.dvd_of_emod_eq_zero (Int.emod_eq_emod_iff_emod_sub_eq_zero.mp same)
  have := Int.le_of_dvd (by omega : 0 < y-x) div
  omega

theorem floor_spec (_hb : 2 ≤ b) (hr : 0 ≤ r) (top : r < ↑(b-1 : Nat)) (w : Int) :
    floorAt b r w ≤ w ∧ w < floorAt b r w + ↑(b-1 : Nat) ∧
    floorAt b r w % ↑(b-1 : Nat) = r := by
  have d : 0 < (↑(b-1 : Nat) : Int) := by omega
  have low := Int.emod_nonneg (w-r) (by omega : (↑(b-1 : Nat) : Int) ≠ 0)
  have high := Int.emod_lt_of_pos (w-r) d
  unfold floorAt
  refine ⟨by omega,by omega,?_⟩
  conv => rhs; rw [← Int.emod_eq_of_lt hr top]
  rw [Int.emod_eq_emod_iff_emod_sub_eq_zero,
    show w-(w-r)%↑(b-1 : Nat)-r = w-r-(w-r)%↑(b-1 : Nat) by omega,
    Int.sub_emod,Int.emod_emod,Int.sub_self,Int.zero_emod]

theorem floor_le (hb : 2 ≤ b) (le : x ≤ w) (eq : x%↑(b-1 : Nat) = r) :
    x ≤ floorAt b r w := by
  have low := Int.emod_nonneg x (by omega : (↑(b-1 : Nat) : Int) ≠ 0)
  have high := Int.emod_lt_of_pos x (by omega : (0:Int) < ↑(b-1 : Nat))
  have h := floor_spec (r:=r) hb (by omega) (by omega) w
  apply Int.le_of_not_gt
  intro lt
  have := gap lt (eq.trans h.2.2.symm)
  omega

theorem sum3_eq (hb : 2 ≤ b) {u : Nat} (short : u < Q b) : sum3 b u = digits b u := by
  have pos : 0 < b := by omega
  have lt : u/(b*b) < b := by
    apply (Nat.div_lt_iff_lt_mul (Nat.mul_pos pos pos)).mpr
    rwa [← Nat.pow_two, ← Nat.pow_succ']
  rw [sum3,digits_eq hb u,digits_eq hb (u/b),Nat.div_div_eq_div_mul,digits_small hb _ lt]
  omega

theorem value_mod (hb : 2 ≤ b) (hx : 0 ≤ x) :
    value b x % ↑(b-1 : Nat) = (x+x)%↑(b-1 : Nat) := by
  have h := congrArg (fun v : Nat => (v:Int)) (digits_mod hb x.toNat)
  dsimp only at h
  rw [Int.ofNat_emod, Int.ofNat_emod, Int.toNat_of_nonneg hx] at h
  rw [value,Int.add_emod,h,← Int.add_emod]

theorem value_mono (hb : 2 ≤ b) (hx : 0 ≤ x) (le : x ≤ y) (hy : y < Q b)
    (same : y%↑(b-1 : Nat) = x%↑(b-1 : Nat)) : value b x ≤ value b y := by
  by_cases eq : x = y
  · rw [eq]; exact Int.le_refl _
  have one := gap (by omega : x < y) same
  have mod : value b x % ↑(b-1 : Nat) = value b y % ↑(b-1 : Nat) := by
    rw [value_mod hb hx,value_mod hb (by omega),Int.add_emod,Int.add_emod y,same]
  have loss := PeakWord.digit_loss_lt (k:=2) hb (by omega : x.toNat < y.toNat)
    (by change y.toNat < Q b; omega)
  apply Int.le_of_not_gt
  intro strict
  have two := gap strict mod
  unfold value at two
  omega

theorem previous_spec (hb : 2 ≤ b) (lt : x < Q b) (le : x ≤ w) :
    previous b w n x ≤ x ∧ previous b w n x % ↑(b-1 : Nat) = x%↑(b-1 : Nat) ∧
    (0 ≤ previous b w n x → value b (previous b w n x) ≤ w ∨
      previous b w n x = x-↑n*↑(b-1 : Nat)) := by
  induction n generalizing x with
  | zero => simp [previous]
  | succ n ih =>
    rw [previous]
    split
    · rename_i good
      refine ⟨Int.le_refl _,rfl,fun pos => .inl ?_⟩
      simp only [Bool.or_eq_true,decide_eq_true_eq] at good
      rw [sum3_eq hb (by omega : x.toNat < Q b)] at good
      exact good.resolve_left (by omega)
    obtain ⟨bound,eq,limit⟩ := ih (by omega : x-↑(b-1 : Nat) < Q b) (by omega)
    rw [Int.emod_sub_cancel] at eq
    refine ⟨by omega,eq,fun pos => ?_⟩
    rcases limit pos with low|last
    · exact .inl low
    right
    rw [last,Int.natCast_succ,Int.add_mul,Int.one_mul]
    omega

theorem previous_upper (hb : 2 ≤ b) (hx : x < Q b)
    (hy : 0 ≤ y) (le : y ≤ x) (eq : x%↑(b-1 : Nat) = y%↑(b-1 : Nat))
    (ok : value b y ≤ w) : y ≤ previous b w n x := by
  induction n generalizing x with
  | zero => exact le
  | succ n ih =>
    rw [previous]
    split
    · exact le
    rename_i h
    simp only [Bool.or_eq_true,decide_eq_true_eq] at h
    rw [sum3_eq hb (by omega : x.toNat < Q b)] at h
    have ne : y ≠ x := by intro e; subst y; exact h (.inr ok)
    have := gap (by omega : y < x) eq
    exact ih (by omega) (by omega) (by rw [Int.emod_sub_cancel,eq])

theorem last_upper (hb : 2 ≤ b) (low : 0 ≤ y) (top : y < Q b)
    (eq : y%↑(b-1 : Nat) = r) (small : value b y ≤ w) : y ≤ last b r w := by
  have hd := Int.emod_nonneg y (by omega : (↑(b-1 : Nat):Int) ≠ 0)
  have hr := Int.emod_lt_of_pos y (by omega : (0:Int) < ↑(b-1 : Nat))
  have h := floor_spec (r:=r) hb (by omega) (by omega) (min w (↑(Q b)-1))
  have le : y ≤ w := Int.le_trans (by unfold value; omega) small
  have least : r ≤ y := by
    by_cases tiny : y < ↑(b-1 : Nat)
    · rw [Int.emod_eq_of_lt low tiny] at eq; omega
    omega
  have begin := floor_le hb (show y ≤ min w (↑(Q b)-1) by omega) eq
  rw [last,if_neg (by omega : ¬ w < r)]
  exact previous_upper hb (by omega) low begin (h.2.2.trans eq.symm) small

theorem last_lower (hb : 2 ≤ b) (low : 0 ≤ y) (_top : y < Q b)
    (eq : y%↑(b-1 : Nat) = r) (large : w < value b y) :
    last b r w+↑(b-1 : Nat) ≤ y := by
  have hd := Int.emod_nonneg y (by omega : (↑(b-1 : Nat):Int) ≠ 0)
  have hr := Int.emod_lt_of_pos y (by omega : (0:Int) < ↑(b-1 : Nat))
  have least : r ≤ y := by
    by_cases tiny : y < ↑(b-1 : Nat)
    · rw [Int.emod_eq_of_lt low tiny] at eq; omega
    omega
  rw [last]
  split
  · omega
  let z := floorAt b r (min w (↑(Q b)-1))
  have h := floor_spec (r:=r) hb (by omega) (by omega) (min w (↑(Q b)-1))
  have lt : z < Q b := by unfold z; omega
  have le : z ≤ w := by unfold z; omega
  obtain ⟨bound,same,limit⟩ := previous_spec (n:=3) hb lt le
  have mod := eq.trans (same.trans h.2.2).symm
  apply gap _ mod
  apply Int.lt_of_not_ge
  intro ge
  have valid : value b (previous b w 3 z) ≤ w := by
    rcases limit (by omega) with small|e
    · exact small
    have digits := digits_power_bound hb (k:=3)
      (by change (previous b w 3 z).toNat < Q b; omega)
    unfold value
    omega
  exact Int.not_le_of_gt large
    (Int.le_trans (value_mono hb low ge (by omega) mod.symm) valid)

end Classification.General.Center
