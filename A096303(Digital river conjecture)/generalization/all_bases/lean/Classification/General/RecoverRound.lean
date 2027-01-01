import Classification.General.RecoverWhole

/-! The refined clock checks are allowed to start on any rotation.
The value of a comparison bound itself need not be admissible. We use
the largest admissible value below it when taking a phase maximum. -/
namespace Classification.General.RecoverEval

open PeakWord Recover

variable {b w j p u K K' W i t R : Nat} {v tag a : Int} {focus : Bool}
  {r : Obstruction.Row} {path : Nat → Int}

theorem limit_eq (b : Nat) (focus : Bool) :
    limit b focus = if focus then b^5 else b^6 := by
  cases focus <;> simp only [limit,Bool.false_eq_true,if_false,if_true] <;>
    simp only [show b^6=b^5*b from Nat.pow_succ _ _,
      show b^5=b^4*b from Nat.pow_succ _ _,show b^4=b^3*b from Nat.pow_succ _ _,
      show b^3=b^2*b from Nat.pow_succ _ _,Nat.pow_two]

theorem fast_eq (b w : Nat) : fast b w = fast5 b w := by
  unfold fast fast5
  rw [show b^4=b*b*b*b by rw [Nat.pow_succ b 3,Nat.pow_succ b 2,Nat.pow_two]]

theorem clipped (hb : 11 ≤ b) (le : (w:Int) ≤ v)
    (mod : (w:Int)%↑(b-1) = tag%↑(b-1)) :
    w ≤ lower b v tag ∧ lower b v tag ≤ v.toNat ∧
      w%(b-1) = lower b v tag%(b-1) := by
  let m := (v-tag)%↑(b-1)
  have pos : 0 ≤ m := Int.emod_nonneg _ (by omega : (↑(b-1) : Int) ≠ 0)
  have h : m = (v-w)%↑(b-1) := by
    unfold m
    rw [Int.sub_emod,← mod,← Int.sub_emod]
  have small : m ≤ v-w := by
    rw [h,← Int.toNat_of_nonneg (by omega : 0 ≤ v-w),← Int.ofNat_emod]
    exact Int.ofNat_le.mpr (Nat.mod_le _ _)
  change w ≤ (v-m).toNat ∧ (v-m).toNat ≤ v.toNat ∧ w%(b-1) = (v-m).toNat%(b-1)
  refine ⟨by omega,by omega,?_⟩
  apply Int.ofNat_inj.mp
  rw [Int.ofNat_emod,Int.ofNat_emod,Int.toNat_of_nonneg (by omega : 0 ≤ v-m),eq_comm,
    Int.emod_eq_emod_iff_emod_sub_eq_zero,show v-m-w=v-w-m by omega,Int.sub_emod,
    ← h,Int.emod_emod,Int.sub_self,Int.zero_emod]

theorem top_bound (hb : 11 ≤ b) (fit : v.toNat < limit b focus)
    (le : (w:Int) ≤ v) (mod : focus = true → (w:Int)%↑(b-1) = tag%↑(b-1)) :
    w+digits b w ≤ top b focus v tag := by
  rw [limit_eq] at fit
  cases focus with
  | false => exact whole_bound hb fit (by omega : w ≤ v.toNat)
  | true =>
    obtain ⟨low,high,same⟩ := clipped hb le (mod rfl)
    change _ ≤ fast b (lower b v tag)
    rw [fast_eq]
    exact (fast5_envelope hb (Nat.le_refl _)).dominates (Nat.lt_of_le_of_lt high fit) low same

def Represents (r : Obstruction.Row) (focus : Bool) (p i j : Nat) :=
  focus = true → (p : Int)%↑(r.b-1) = phase r i j%↑(r.b-1)

theorem Represents.next (h : Represents r focus p i j) :
    Represents r focus (double r.b focus p) i (j+1) := by
  intro mark
  have same := h mark
  rw [mark,double,if_pos rfl,Int.ofNat_emod,Int.emod_emod,Int.ofNat_mul,Int.ofNat_two,
    Int.mul_emod,same,← Int.mul_emod,phase,phase,← Nat.add_assoc,Nat.pow_succ',
    Nat.mul_assoc,Int.ofNat_mul 2,Int.ofNat_two]

theorem injection_bound (hb : 11 ≤ r.b) (matchAt : Represents r focus p i j)
    (upper : K ≤ K') (a : Int) (u : Nat) :
    fresh r.b K u a (phase r i j) ≤ injection r.b K' focus ((p:Int)-u-a) - a - digits r.b u := by
  unfold fresh injection
  split
  · rename_i on
    have same : (phase r i j-u-a)%↑(r.b-1) = ((p:Int)-u-a)%↑(r.b-1) := by
      rw [eq_comm,Int.emod_eq_emod_iff_emod_sub_eq_zero,
        show (p:Int)-u-a-(phase r i j-u-a)=(p:Int)-phase r i j by omega,
        ← Int.emod_eq_emod_iff_emod_sub_eq_zero,matchAt on]
    rw [same]
    omega
  have := Int.emod_nonneg (phase r i j-u-a) (by omega : (↑(r.b-1) : Int) ≠ 0)
  omega

theorem tag_eq (proc : Process r a K W t i R path)
    (matchAt : Represents r focus p i j)
    (l : t ≤ j) (u : j ≤ W+R) (live : 0 ≤ path j)
    (value : tag=(W:Int)-j+a-2-p) :
    focus = true → ((path j).toNat:Int)%↑(r.b-1) = tag%↑(r.b-1) := by
  intro h
  have eq := proc.tags _ l u
  rw [Int.toNat_of_nonneg live,Int.emod_eq_emod_iff_emod_sub_eq_zero,
    show path j-tag=(path j-(W:Int)+j-a+2)-(-(p:Int)) by omega,
    ← Int.emod_eq_emod_iff_emod_sub_eq_zero,eq]
  have diff := (Int.emod_eq_emod_iff_emod_sub_eq_zero.mp (matchAt h))
  rw [Int.emod_eq_emod_iff_emod_sub_eq_zero,
    show -phase r i j - - (p:Int) = (p:Int) - phase r i j by omega,diff]

theorem first_bound (proc : Process r a K W t i R path)
    (hb : 11 ≤ r.b) (matchAt : Represents r focus p i j) (l : t ≤ j)
    (uTime : j+u+1 = W) (space : u < r.b^5) (upper : K ≤ K')
    (fit : v.toNat < limit r.b focus)
    (le : 0 ≤ path j → path j ≤ v) :
    path (j+1) ≤ firstStep r.b K' focus a u p v := by
  rw [firstStep,sum5_eq (by omega) space]
  by_cases live : 0 ≤ path j
  · have ok := top_bound hb fit (by rw [Int.toNat_of_nonneg live]; exact le live)
      (tag_eq proc matchAt l (by omega) live
        (show -1-((p:Int)-u-a)=(W:Int)-j+a-2-p by omega))
    have now := (proc.pre j l (by omega) live).1
    rw [show W-1-j=u by omega, Chart.positive] at now
    omega
  have drop := proc.entry j l (by omega) (by omega)
  rw [show W-1-j=u by omega] at drop
  exact Int.le_trans (Int.le_trans drop (injection_bound hb matchAt upper a u)) (by omega)

theorem next_bound (proc : Process r a K W t i R path)
    (hb : 11 ≤ r.b) (matchAt : Represents r focus p i (W+j)) (time : j < R)
    (space : j < r.b^5) (low : K' ≤ K)
    (fit : v.toNat < limit r.b focus) (live : 0 ≤ path (W+j)) (le : path (W+j) ≤ v) :
    path (W+j+1) ≤ nextStep r.b K' focus a j p v := by
  have start := proc.clock
  have ok := top_bound hb fit (by rw [Int.toNat_of_nonneg live]; exact le)
    (tag_eq proc matchAt (by omega) (by omega) live
      (show a-2-j-p=(W:Int)-↑(W+j : Nat)+a-2-p by omega))
  have now := (proc.post j time live).1
  rw [tail] at now
  rw [nextStep,sum5_eq (by omega) space]
  omega

end Classification.General.RecoverEval
