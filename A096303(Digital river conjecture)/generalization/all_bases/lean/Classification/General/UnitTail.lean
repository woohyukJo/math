import Classification.General.UnitTurn

/-!
A carried height just before a diagonal cut Y = m*b^n is small.
On the final b^(n-1) inputs, removing Y from space and the previous
clock boundary from time lowers the coefficient. This first gives
a linear height bound, which the final clock digits then sharpen.
-/
namespace Classification.General.UnitTurn

open Matched

variable {b m n r Y t k K : Nat} {d p : Int} {x : Nat → Nat} {allow : Int → Prop}

theorem edge (hb : 2 ≤ b) (hm : 1 ≤ m) (mb : m < b) (n : Nat) :
    digits b (m*b^(n+1)-b^n) = (m-1)+(b-1) := by
  have pos : 0 < b^n := Nat.pow_pos (by omega)
  have one := digits_complement hb n 0 pos
  rw [digits_zero,Nat.add_zero,Nat.sub_zero] at one
  have wider : b^n ≤ b^(n+1) := Nat.pow_le_pow_right (by omega : 0 < b) (Nat.le_succ n)
  have eq := digits_before_boundary hb hm (n+1) (b^n-1) (by omega)
  rw [show m*b^(n+1)-1-(b^n-1) = m*b^(n+1)-b^n by omega,
    digits_small hb (m-1) (by omega),one,Nat.mul_succ] at eq
  omega

theorem prebound (hb : 3 ≤ b) (hm : 1 ≤ m) (mb : m < b) (cost : d ≤ 1)
    (value : Y = m*b^(n+1))
    (peak : LinearPeak b d K allow) (rot : Rotates (b^n) allow)
    (seg : ExactPortion b d (Y-b^n) Y x) (ok : allow p)
    (phase : PortionPhase b d (Y-b^n) Y x p)
    (init : x (Y-b^n) < Y)
    (under : ∀ t, Y-b^n ≤ t → t < Y → x t < Y+b^(n+1))
    (low : Y-b^n ≤ t) (top : t ≤ Y) :
    x t ≤ Y + K*((b-1)*(n+2)+1+1) := by
  have base : 2 ≤ b := by omega
  have pos : 0 < b := by omega
  have last : b^n ≤ Y := by
    rw [value]
    exact Nat.le_trans (Nat.pow_le_pow_right pos (Nat.le_succ n))
      (Nat.le_mul_of_pos_left _ hm)
  have width : Y+b^(n+1) ≤ b^(n+2) := by
    rw [value,← Nat.succ_mul,Nat.pow_succ' (n:=n+1)]
    exact Nat.mul_le_mul_right _ mb
  have topSeg : BeforeTop b d (b^(n+2)) (Y-b^n) Y x :=
    ⟨seg,fun i l u => Nat.lt_of_lt_of_le (under i l u) width⟩
  by_cases hit : Y ≤ x t
  · let E := (b-1)*(n+2)+1
    obtain ⟨j,lo,hi,first,above⟩ := topSeg.excess_start base (Nat.le_refl _)
      low top (by omega : x (Y-b^n) ≤ Y+E) (by unfold E; omega) hit
    let T := Y-b^n
    have space : b^(n+1) ∣ Y := by rw [value]; exact Nat.dvd_mul_left _ _
    have clock : b^n ∣ T :=
      Nat.dvd_sub (Nat.dvd_trans (Nat.pow_dvd_pow _ (Nat.le_succ n)) space)
        (Nat.dvd_refl _)
    have path := (seg.restrict lo top).shift_prefixes base clock space lo
      (by unfold T; omega) above (fun i l h => under i (by omega) (by omega))
    have norm := normal_drop base lo (above j (Nat.le_refl _) hi) (phase j lo (by omega))
    have small : coefficient b d T Y ≤ d-1 := by
      rw [coefficient,show T=m*b^(n+1)-b^n by rw [← value],value,
        digits_shift base,digits_small base m mb,edge base hm mb]
      omega
    have estimate := peak small (by unfold T; omega : j-T ≤ t-T) path
      (rot _ clock p ok) (path.phase base norm)
    rw [drop_eval _ _ lo,drop_eval _ _ low] at estimate
    have := Nat.mul_le_mul_left K (by omega : x j-Y+1 ≤ E+1)
    unfold E at *
    omega
  omega

theorem end_step (hb : 4 ≤ b) (hm : 1 ≤ m) (mb : m < b) (cost : d ≤ 1)
    (value : Y = m*b^n) (size : 2*r+1 ≤ n)
    (le : Y-b^r ≤ t) (lt : t < Y) (small : x t < Y+b^r)
    (step : (x (t+1) : Int) = Chart.positive b d t (x t)) :
    x (t+1) ≤ Y+(b-1)*n ∨ x (t+1)+1 ≤ x t := by
  have base : 2 ≤ b := by omega
  have span := Nat.pow_le_pow_right (by omega : 0 < b) (by omega : r ≤ n)
  have short : Y-1-t < b^r := by omega
  have clock := digits_before_boundary base hm n (Y-1-t) (by omega)
  rw [← value,show Y-1-(Y-1-t) = t by omega,digits_small base (m-1) (by omega)] at clock
  have := digits_power_bound base short
  have room := Nat.mul_le_mul_left (b-1) size
  rw [Nat.mul_succ,Nat.mul_left_comm] at room
  unfold Chart.positive at step
  by_cases above : Y ≤ x t
  · right
    have h := digits_prefix base m n (x t-Y) (by omega)
    rw [← value,Nat.add_sub_of_le above,digits_small base m mb] at h
    have := digits_power_bound base (by omega : x t-Y < b^r)
    omega
  left
  have cap : x t < b^(n+1) := by
    rw [Nat.pow_succ']
    exact Nat.lt_trans (by omega : x t < m*b^n)
      (Nat.mul_lt_mul_of_pos_right mb (Nat.pow_pos (by omega)))
  have h := digits_power_bound base cap
  rw [Nat.mul_succ] at h
  omega

theorem settle (hb : 4 ≤ b) (hm : 1 ≤ m) (mb : m < b) (cost : d ≤ 1)
    (value : Y = m*b^n) (size : 2*r+1 ≤ n)
    (seg : ExactPortion b d (Y-b^r) Y x)
    (bound : ∀ t, Y-b^r ≤ t → t ≤ Y → x t < Y+b^r) :
    x Y ≤ Y+(b-1)*n := by
  have pos : b^r ≤ Y := by
    rw [value]
    exact Nat.le_trans (Nat.pow_le_pow_right (by omega : 0 < b) (by omega))
      (Nat.le_mul_of_pos_left _ hm)
  have est (j : Nat) (l : Y-b^r ≤ j) (u : j ≤ Y) : x j+j ≤ Y+(b-1)*n+Y := by
    induction j with
    | zero => have := bound 0 l u; omega
    | succ j ih =>
      by_cases first : j+1 = Y-b^r
      · have := bound _ l u
        omega
      have earlier := ih (by omega) (by omega)
      have h := end_step hb hm mb cost value size (by omega : Y-b^r ≤ j) u
        (bound _ (by omega) (by omega)) (seg _ (by omega) u)
      omega
  exact Nat.le_of_add_le_add_right (est Y (by omega) (Nat.le_refl _))

theorem fit (hb : 2 ≤ b) (K : Nat) :
    ∃ N, ∀ n ≥ N, ∃ r, 2*r+1 ≤ n+1 ∧ K*((b-1)*(n+2)+1+1) < b^r := by
  obtain ⟨H,large⟩ := affine_pow hb (K*(b-1)*2) (K*((b-1)*3+1+1))
  refine ⟨2*H,?_⟩
  intro n hn
  let r := n/2
  refine ⟨r,by unfold r; omega,?_⟩
  have le := Nat.mul_le_mul_left (b-1) (by unfold r; omega : n+2 ≤ 2*r+3)
  have up := Nat.mul_le_mul_left K (by omega :
    (b-1)*(n+2)+1+1 ≤ (b-1)*(2*r+3)+1+1)
  rw [Nat.mul_add (b-1) (2*r), Nat.add_assoc _ ((b-1)*3),
    Nat.add_assoc _ ((b-1)*3+1), Nat.mul_add K ((b-1)*(2*r)),← Nat.mul_assoc K,
    ← Nat.mul_assoc _ 2] at up
  exact Nat.lt_of_le_of_lt up (large r (by unfold r; omega))

/-- The loss test at order n+1 needs only the standard input ceiling
(n+1)(b-1), even if a line witness has a much larger absolute error. -/
theorem reset (hb : 4 ≤ b) (hm : 1 ≤ m) (mb : m < b) (cost : d ≤ 1)
    (value : Y = m*b^(n+1))
    (peak : LinearPeak b d K allow) (rot : Rotates (b^n) allow)
    (seg : ExactPortion b d (Y-b^n) Y x) (ok : allow p)
    (phase : PortionPhase b d (Y-b^n) Y x p)
    (init : x (Y-b^n) < Y)
    (under : ∀ t, Y-b^n ≤ t → t < Y → x t < Y+b^(n+1))
    (room : ∃ r, 2*r+1 ≤ n+1 ∧ K*((b-1)*(n+2)+1+1) < b^r) :
    x Y ≤ Y+(b-1)*(n+1) := by
  obtain ⟨r,size,tiny⟩ := room
  have le := Nat.pow_le_pow_right (by omega : 0 < b) (by omega : r ≤ n)
  apply settle hb hm mb cost value size (seg.restrict (by omega) (Nat.le_refl _))
  intro t l u
  have h := prebound (by omega) hm mb cost value peak rot seg ok phase init under
    (by omega : Y-b^n ≤ t) u
  omega

end Classification.General.UnitTurn
