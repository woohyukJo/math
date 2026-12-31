import Classification.General.PeakLift

/-!
Set w = (n-17)/4 using integer division. For n at least 17 a
(15+2w)-digit clock block is long enough to dissipate any inherited
excess and short enough to respect the deficit at the second cut.
-/
namespace Classification.General.UnitTurn
open Matched

variable {b n w : Nat} {d : Int} {allow : Int → Prop}

theorem depth_clock (hb : 43 ≤ b) (low : 17+4*w ≤ n) (high : n ≤ 20+4*w) :
    2*(b*(n+1)*b^(15+2*w)) < b^n := by
  have pos : 0 < b := by omega
  have short (v) : 2*(21+4*v) < b^(v+1) := by
    induction v with
    | zero => simp; omega
    | succ v ih =>
      have := Nat.mul_le_mul_left (b^(v+1)) (by omega : 2 ≤ b)
      rw [Nat.pow_succ b (v+1)]
      omega
  have bound := Nat.lt_of_le_of_lt (Nat.mul_le_mul_left 2
    (by omega : n+1 ≤ 21+4*w)) (short w)
  calc
    _ = 2*(n+1)*b^(15+2*w+1) := by rw [Nat.pow_succ]; ac_rfl
    _ < b^(w+1)*b^(15+2*w+1) :=
      Nat.mul_lt_mul_of_pos_right bound (Nat.pow_pos pos)
    _ ≤ b^n := by rw [← Nat.pow_add]; exact Nat.pow_le_pow_right pos (by omega)

private theorem tiny (hb : 43 ≤ b) (h : n ≤ 92) :
    (b-1)*n ≤ b^6/4 := by
  have room := Nat.mul_le_mul hb hb
  have up : 4*n ≤ b^5 := by
    have le := Nat.pow_le_pow_right (by omega : 0 < b) (by decide : 2 ≤ 5)
    rw [Nat.pow_two] at le
    omega
  apply (Nat.le_div_iff_mul_le (by decide : 0 < 4)).mpr
  rw [Nat.mul_assoc,Nat.mul_comm n,Nat.pow_succ' (n:=5)]
  exact Nat.mul_le_mul (Nat.sub_le _ _) up

private theorem linear_fit (hb : 43 ≤ b) (hw : 18 ≤ w) (high : n ≤ 20+4*w) :
    2*b^21*((b-1)*n+1) < b^(7+w) := by
  have pos : 0 < b := by omega
  let v := w-18
  have room (i : Nat) : 92+4*i ≤ b^(i+2) := by
    induction i with
    | zero =>
      rw [Nat.zero_add,Nat.pow_two]
      have := Nat.mul_le_mul hb hb
      omega
    | succ i ih =>
      have := Nat.mul_le_mul_left (b^(i+2)) (by omega : 2 ≤ b)
      rw [Nat.pow_succ b (i+2)]
      omega
  have cap : (b-1)*n+1 ≤ b^(v+3) := by
    have large := Nat.mul_le_mul_left (b-1) (by unfold v; omega : n ≤ 92+4*v)
    have diff := Nat.succ_mul (b-1) (92+4*v)
    rw [show (b-1).succ = b by omega] at diff
    rw [Nat.pow_succ' (n:=v+2)]
    exact Nat.le_trans (by omega : (b-1)*n+1 ≤ b*(92+4*v)) (Nat.mul_le_mul_left _ (room _))
  calc
    _ ≤ 2*b^21*b^(v+3) := Nat.mul_le_mul_left _ cap
    _ = 2*b^(21+(v+3)) := by rw [Nat.mul_assoc,← Nat.pow_add]
    _ < b*b^(21+(v+3)) := Nat.mul_lt_mul_of_pos_right (by omega) (Nat.pow_pos pos)
    _ = b^(7+w) := by
      rw [← Nat.pow_succ',show (21+(v+3)).succ = 7+w by unfold v; omega]

theorem depth_peak (hb : 43 ≤ b) (cost : d ≤ 1)
    (rot : ∀ j, 8 ≤ j → Rotates (b^j) allow)
    (seed : SmallPeak b (d-1) allow) (high : n ≤ 20+4*w) :
    PeakLift.Bound b (d-1) allow ((b-1)*n) (b^(7+w)) := by
  intro c p lo hi x le order seg ok phase init
  by_cases short : w < 18
  · have h := seed le order seg ok phase (Nat.le_trans init (tiny hb (by omega)))
    have fit : 2*b^6 ≤ b^(7+w) := by
      have next := Nat.mul_le_mul_right (b^6) (by omega : 2 ≤ b)
      rw [← Nat.pow_succ'] at next
      exact Nat.le_trans next (Nat.pow_le_pow_right (by omega) (by omega))
    exact Nat.lt_of_lt_of_le h fit
  have bound := seed.linear (by omega) (by omega) rot le order seg ok phase
  exact Nat.lt_of_le_of_lt (Nat.le_trans bound (Nat.mul_le_mul_left _
    (Nat.succ_le_succ init))) (linear_fit hb (by omega) high)

end Classification.General.UnitTurn
