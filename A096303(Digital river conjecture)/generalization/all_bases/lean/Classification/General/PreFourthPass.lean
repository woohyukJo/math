import Classification.General.PreShortChain
import Classification.General.PreTagStable

/-!
Use the original price g in the fourth word. The long passage test
at target (b−1)H forces the ordinary record at the second cut: a
large miss at 2Q would prevent that long passage. No signed launch
or speed assumption at g+4 is needed.
-/
namespace Classification.General.PreFourth

open PreShort PreTerminal

variable {b g k K U j t L : Nat} {d p : Int} {allow : Int → Prop} {x : Nat → Nat}

private def follow (b g y : Nat) : Nat → Int
  | 0 => ↑y
  | t+1 => if 0 ≤ follow b g y t then
      Chart.positive b g t (follow b g y t).toNat else -1

private theorem positive {y : Nat} (endpt : 0 ≤ follow b g y t)
    (hj : j ≤ t) : 0 ≤ follow b g y j := by
  induction t with
  | zero => rwa [show j = 0 by omega]
  | succ t ih =>
    by_cases eq : j = t+1
    · rwa [eq]
    rw [follow] at endpt
    split at endpt
    · exact ih (by assumption) (by omega)
    omega

def Long (b g : Nat) (allow : Int → Prop) (k : Nat) : Prop :=
  ∀ {p : Int} {y : Nat}, allow p → Chart.Normal b g ⟨0,↑y⟩ p → b^(k+1) ≤ 1000*y →
    ∃ t ≤ b^(k+1), ∃ x : Nat → Nat, x 0 = y ∧ ExactPortion b g 0 t x ∧
      (b-1)*b^(k+1) ≤ x t

theorem long (src : Input b g K d allow) : ∃ N, ∀ k ≥ N, Long b g allow k := by
  have hb := src.base
  obtain ⟨N,M,pass⟩ := src.pass
  refine ⟨N+1000*M,?_⟩
  intro k hk p y ok norm low
  have large := pow_grows (by omega : 2 ≤ b) (k+1)
  have steps (t : Nat) (_ : t < (b-1+1)*b^k) (h : 0 ≤ follow b g y t) :
      follow b g y (t+1) = Chart.positive b g t (follow b g y t).toNat := by
    rw [follow,if_pos h]
  obtain ⟨t,ht,hit⟩ := pass k (by omega) (b-1) (by omega) (by omega)
    p (follow b g y) ok norm (by change ↑M ≤ (↑y : Int); omega) steps
  have pos : 0 ≤ follow b g y t := by omega
  refine ⟨t,by rw [Nat.sub_add_cancel (by omega), ← Nat.pow_succ'] at ht; exact ht,
    fun j => (follow b g y j).toNat,rfl,?_,by dsimp; omega⟩
  intro j _ hj
  rw [Int.toNat_of_nonneg (positive pos hj),steps j (by omega) (positive pos (by omega))]

/-- The large target cannot have been reached early, nor can it be
reached after a missed second cut. -/
theorem near (stage : Stage b g d allow K U k)
    (pass : Long b g allow k) (ok : allow p) (norm : Chart.Normal b g ⟨0,↑(x 0)⟩ p)
    (low : b^(k+1) ≤ 1000*x 0) (small : 100*x 0 ≤ 3*b^(k+1))
    (path : ExactPortion b g 0 (2*b^k+1) x) :
    2*b^(k+1) ≤ x (2*b^k)+gap b U k := by
  have hb := stage.base
  obtain ⟨t,ht,y,start,run,hit⟩ := pass ok norm low
  have tag := run.phase (by omega) (p := p) (by rw [start]; exact norm)
  have init : 20*y 0 ≤ b^(k+1) := by rw [start]; omega
  have big := Nat.mul_le_mul_right (b^(k+1)) (by omega : 120 ≤ b-1)
  have pos := Nat.pow_pos (by omega : 0 < b) (n := k+1)
  have early : 2*b^k ≤ t := by
    by_cases short : t ≤ 2*b^k
    · have := (stage.cap (by omega : 2 ≤ b) run ok tag (Nat.zero_le _) short init).1
      omega
    omega
  have same := agree (path.restrict (Nat.le_refl _) (by omega : 2*b^k ≤ 2*b^k+1))
    run start.symm (Nat.zero_le _) early
  apply Nat.le_of_not_gt
  intro miss
  have behind : y (max 0 (2*b^k))+gap b U k < 2*b^(k+1) := by
    rw [Nat.max_eq_right (Nat.zero_le _),← same]
    exact miss
  have last := stage.lowCase run ok tag (Nat.zero_le _) early ht behind
  rw [Nat.add_mul,Nat.mul_assoc 3] at last
  rw [Nat.sub_mul,Nat.one_mul] at hit
  rw [Nat.sub_mul,Nat.one_mul] at big
  omega

theorem second (stage : Stage b g d allow K U k)
    (pass : Long b g allow k) (ok : allow p)
    (low : b^(k+1) ≤ 1000*x 0) (small : 100*x 0 ≤ 3*b^(k+1))
    (path : ExactPortion b g 0 (2*b^k+1) x)
    (phase : PortionPhase b g 0 (2*b^k+1) x p) :
    ∃ t c, Record b g allow K U k c ∧ Event (2*b^k) (2*b^(k+1)) 0 t x c := by
  have start := phase 0 (Nat.le_refl _) (Nat.zero_le _)
  have atCut := near stage pass ok start low small path
  obtain ⟨t,c,miss,event⟩ := first (Nat.zero_le _) atCut
  have time := event.clock
  have stop : t ≤ 2*b^k+1 := by omega
  have hb := stage.base
  exact ⟨t,c,stage.project (q := 1) (by decide) (by omega)
    (path.restrict (Nat.le_refl _) stop) ok (phase.restrict (Nat.le_refl _) stop)
    (by omega) (c := c) (Nat.le_trans miss (gap_mono b U (by omega : k ≤ k+1))) event,event⟩

end Classification.General.PreFourth
