import Classification.General.MissProjection
import Classification.General.MissCover

/-!
The order-k exceptional list contains only deficits outside the
launch window but inside the cubic delay window. Every exception has
a predecessor at the penultimate cut. The predecessor determines the
successor by the original exact recurrence. Once the list sizes stop
decreasing, projection from the last cell keeps the deficit unchanged.
-/
namespace Classification.General.CutGap

open Projection Matched Launch

variable {b k n U L K I M y v lo : Nat} {W : Nat} {a d p : Int} {x : Nat → Nat}
  {allow : Int → Prop}

def threshold (b k : Nat) := 1 + 5*((b-1)*k)/4

theorem threshold_ge (hb : 2 ≤ b) (k : Nat) : k ≤ threshold b k := by
  have := Nat.le_mul_of_pos_left k (by omega : 0 < b-1)
  unfold threshold
  omega

theorem threshold_mono (b k : Nat) : threshold b k ≤ threshold b (k+1) := by
  have := Nat.mul_le_mul_left (b-1) (show k ≤ k+1 by omega)
  unfold threshold
  omega

theorem close_iff {B u : Nat} (eq : u+y = B) :
    WaitLevel.Close b B k (u : Int) ↔ y ≤ threshold b k := by
  unfold WaitLevel.Close threshold
  omega

def ExceptionAt (b U : Nat) (a : Int) (allow : Int → Prop) (k y : Nat) : Prop :=
  threshold b k < y ∧ y ≤ gap b U (k+2) ∧
    ∃ lo x p, Lane b k a allow lo (b^k) x p ∧ x (b^k)+y = b^k

/-- Iterate only the exact path starting at the chosen cut. The
function remains total on inputs that do not arise from a path. -/
def continueAt (b T : Nat) (a : Int) (u : Nat) : Nat → Nat
  | 0 => u
  | n+1 => (Chart.positive b a (T+n) (continueAt b T a u n)).toNat

theorem continue_eq {T : Nat} (start : lo ≤ T)
    (path : ExactPortion b a lo (T+n) x) :
    continueAt b T a (x T) n = x (T+n) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [continueAt,ih (path.restrict (Nat.le_refl _) (by omega)),
      ← path (T+n) (by omega) (by omega),Int.toNat_ofNat, Nat.add_assoc]

def nextGap (b k : Nat) (a : Int) (v : Nat) :=
  b^(k+1)-continueAt b (pivot b k) a (pivot b k-v) (b^k)

/-- All comparisons used to go from order k+1 back to order k. -/
structure Stage (b U L K I M W : Nat) (a d : Int) (allow : Int → Prop) (k : Nat) : Prop where
  high : 1 ≤ k
  coeff : a.toNat ≤ k+1
  space : Space b U L (k+1)
  kit : Kit b k I M a allow
  control : Control b (k-1) K a d allow
  delay : Pace b a allow U L W
  reserve : W*b^(k-1)+L*(b*(k+1)+1)+gap b U (k+1+2) < b^k

namespace Stage

variable (st : Stage b U L K I M W a d allow k)
include st

/-- A near miss of the full power forces entry before the penultimate
cut and a cubic bound at that cut. A start after the cut is also
covered by the delayed comparison. -/
theorem at_pivot (path : Lane b (k+1) a allow lo (b^(k+1)) x p)
    (last : x (b^(k+1))+y = b^(k+1)) (near : y ≤ gap b U (k+1+2)) :
    lo ≤ pivot b k ∧ pivot b k ≤ x (pivot b k) + gap b U (k+1) := by
  have hb := st.kit.base
  have space : square (k+1)+L*(b*(k+1)+1)+gap b U (k+1+2) < b^k := st.space
  have big : b^k ≤ pivot b k := Nat.le_mul_of_pos_left _ (by omega : 0 < b-1)
  have full := Projection.width (by omega : 2 ≤ b) k
  have before : pivot b k ≤ x (max lo (pivot b k)) + gap b U (k+1) := by
    apply Nat.le_of_not_gt
    intro far
    have span : b^(k+1)-(b-1)*b^k ≤ b^(k-1+1) := by
      rw [Nat.sub_add_cancel st.high]
      change _-pivot b k ≤ _
      omega
    have low := below_pace (by omega : 2 ≤ b) (Nat.succ_pos k) st.coeff st.delay
      st.kit.rotates path.top path.ok path.phase path.order (Nat.le_refl _)
      (q:=b-1) span (by change pivot b k ≤ _; omega) far
    change x (b^(k+1)) ≤ pivot b k+(W*b^(k-1)+L*(b*(k+1)+1)) at low
    have := st.reserve
    omega
  by_cases start : lo ≤ pivot b k
  · rw [Nat.max_eq_right start] at before
    exact ⟨start,before⟩
  rw [Nat.max_eq_left (by omega : pivot b k ≤ lo)] at before
  have := gap_mono b U (by omega : k+1 ≤ k+1+2)
  have := path.small
  omega

/-- Project the last cell. This has no dependence on the value of
the predecessor. Only a possible increase of the cutoff must be
excluded before using this projection. -/
theorem inherit_gap (bad : ExceptionAt b U a allow (k+1) y)
    (tiny : y ≤ gap b U (k+2)) : ExceptionAt b U a allow k y := by
  obtain ⟨large,near,l,X,p,path,last⟩ := bad
  have hb := st.kit.base
  have full := Projection.width (by omega : 2 ≤ b) k
  have space : square (k+1)+L*(b*(k+1)+1)+gap b U (k+1+2) < b^k := st.space
  have high : pivot b k ≤ X (pivot b k+b^k) := by rw [full]; omega
  have inner : ∀ i, l ≤ i → pivot b k ≤ i → i ≤ pivot b k+b^k →
      X i < pivot b k+b^k := by
    rw [full]
    exact fun i lo _ hi => path.upper i lo hi
  obtain ⟨m,z,Y,portion,out⟩ := path.project st.control st.high
    (by omega : 1 ≤ b-1) (by omega) (Nat.le_of_eq full)
    (by rw [← show pivot b k=(b-1)*b^k from rfl,full]; exact path.order) high inner
  change Y (b^k)+pivot b k = X (pivot b k+b^k) at out
  rw [full] at out
  exact ⟨Nat.lt_of_le_of_lt (threshold_mono b k) large,tiny,m,Y,z,portion,by omega⟩

/-- Project the preceding cell. A near deficit there on the launch
side would force a hit in the last cell, hence the predecessor is
itself exceptional. The cubic bound has the smaller order already. -/
theorem predecessor (bad : ExceptionAt b U a allow (k+1) y) :
    ∃ v, ExceptionAt b U a allow k v ∧ v ≤ gap b U (k+1) ∧ nextGap b k a v = y := by
  obtain ⟨_,near,l,X,p,path,last⟩ := bad
  have hb := st.kit.base
  have full := Projection.width (by omega : 2 ≤ b) k
  have space : square (k+1)+L*(b*(k+1)+1)+gap b U (k+1+2) < b^k := st.space
  obtain ⟨start,low⟩ := st.at_pivot path last near
  have miss := path.previous_miss st.kit start
  let B := (b-2)*b^k
  have split : B+b^k = pivot b k := by
    unfold B pivot
    rw [← Nat.succ_mul,show (b-2).succ=b-1 by omega]
  have high : B ≤ X (B+b^k) := by
    rw [split]
    have := gap_mono b U (by omega : k+1 ≤ k+1+2)
    omega
  have inner : ∀ i, l ≤ i → B ≤ i → i ≤ B+b^k → X i < B+b^k := by
    rw [split]
    intro i lo bound upper
    exact path.no_cross st.kit.wait (by omega : 1 ≤ b-1) (by omega)
      (by change pivot b k ≤ _; omega) miss lo
      (by change pivot b k ≤ _; omega) upper
  obtain ⟨m,z,Y,portion,out⟩ := path.project st.control st.high
    (by omega : 1 ≤ b-2) (by omega) (by change B+b^k ≤ _; omega)
    (by change l ≤ B+b^k; omega) high inner
  change Y (b^k)+B = X (B+b^k) at out
  rw [split] at out
  let v := pivot b k - X (pivot b k)
  have eq : X (pivot b k)+v = pivot b k := by
    unfold WaitLevel.Close at miss
    unfold v
    omega
  have tight : v ≤ gap b U (k+1) := by omega
  refine ⟨v,⟨Nat.lt_of_not_ge (fun h => miss (close_iff eq |>.mpr h)),
    Nat.le_trans tight (gap_mono b U (by omega)),m,Y,z,portion,by omega⟩,tight,?_⟩
  rw [nextGap,show pivot b k-v=X (pivot b k) by omega,
    continue_eq start (path.exact.restrict (Nat.le_refl _) (Nat.le_of_eq full)),full]
  omega

end Stage
end Classification.General.CutGap
