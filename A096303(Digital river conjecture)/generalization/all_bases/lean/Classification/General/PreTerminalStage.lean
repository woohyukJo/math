import Classification.General.PreTerminalLaw

/-! Time iteration and the uniform constants used at a simple cut.
Here S = b^k and B = b^(k+1). Both fresh and inherited entries
fit in the linear bound entry. The deficit allowance is cubic. -/
namespace Classification.General.PreTerminal
open Matched LinePortion

variable {b k L U : Nat} {d g : Int} {allow : Int → Prop}

def Late (b : Nat) (g : Int) (allow : Int → Prop) (U : Nat) : Prop :=
  ∀ {n lo hi : Nat} {x : Nat → Nat} {p : Int},
    U*(x lo+1) ≤ lo → lo ≤ hi → hi ≤ b^(n+1) →
    ExactPortion b g lo hi x → allow p → PortionPhase b g lo hi x p →
      10*x hi ≤ 3*b*b^(n+1)

theorem Delay.late (delay : Delay b g allow) (hb : 128 ≤ b) :
    ∃ U, 1 ≤ U ∧ Late b g allow U := by
  obtain ⟨N,test⟩ := delay
  let U := b^N+10
  have hu : 10 ≤ U := Nat.le_add_left _ _
  refine ⟨U,by omega,?_⟩
  intro n lo hi x p wait
  have beginAt : b^N < lo := by
    have : U ≤ U*(x lo+1) := Nat.le_mul_of_pos_right U (Nat.succ_pos (x lo))
    unfold U at *
    omega
  induction n generalizing hi with
  | zero =>
    intro ord stop seg ok phase
    have bound : N ≤ 0 := by
      apply Nat.le_of_not_gt
      intro bad
      have := Nat.pow_le_pow_right (by omega : 0 < b) (by omega : 0+1 ≤ N)
      omega
    have small := Nat.mul_le_mul_right (x lo+1) hu
    exact test 0 bound (by rw [Nat.pow_zero]; omega) ord stop (by omega) seg ok phase
  | succ n ih =>
    intro ord stop seg ok phase
    by_cases short : hi ≤ b^(n+1)
    · have := ih ord short seg ok phase
      exact Nat.le_trans this (Nat.mul_le_mul_left _
        (Nat.pow_le_pow_right (by omega) (Nat.le_succ _)))
    have bound : N ≤ n+1 := by
      apply Nat.le_of_not_gt
      intro bad
      have := Nat.pow_le_pow_right (by omega : 0 < b) (by omega : n+1+1 ≤ N)
      omega
    by_cases forward : b^(n+1) ≤ lo
    · have small := Nat.mul_le_mul_right (x lo+1) hu
      exact test _ bound forward ord stop (by omega) seg ok phase
    have input := ih (hi:=b^(n+1)) (by omega) (Nat.le_refl _)
      (seg.restrict (Nat.le_refl _) (by omega)) ok (phase.restrict (Nat.le_refl _) (by omega))
    rw [Nat.mul_assoc,← Nat.pow_succ'] at input
    exact test _ bound (Nat.le_refl _) (by omega) stop input
      (seg.restrict (by omega) (Nat.le_refl _)) ok (phase.restrict (by omega) (Nat.le_refl _))

def entry (b L k : Nat) := (L+1)*(b*(k+2)+1)
def gap (b U k : Nat) := CutGap.gap b U (k+2)
def early (d g : Int) := (g-d).toNat+2
def width (b : Nat) := (b+19)/20

theorem entry_mono (b L : Nat) {k j : Nat} (le : k ≤ j) : entry b L k ≤ entry b L j :=
  Nat.mul_le_mul_left _ (Nat.succ_le_succ (Nat.mul_le_mul_left _ (by omega)))

theorem gap_mono (b U : Nat) {k j : Nat} (le : k ≤ j) : gap b U k ≤ gap b U j :=
  CutGap.gap_mono b U (by omega)

theorem fresh (b L k : Nat) : b*(k+2)+1 ≤ entry b L k :=
  Nat.le_mul_of_pos_left _ (Nat.succ_pos _)

structure Stage (b : Nat) (g d : Int) (allow : Int → Prop) (L U k : Nat) : Prop where
  base : 128 ≤ b
  cost : 1 ≤ g
  price : g ≤ ↑b
  low : d ≤ g
  fit : early d g < b
  large : b ≤ k
  rot : ∀ j, k-1 ≤ j → Rotates (b^j) allow
  peak : LinearPeak b d L allow
  late : Late b g allow U
  small : 20*(gap b U (k+2) + entry b L (k+1)) < b^(k+1)
  floor : 3*b*(gap b U (k+2) + entry b L (k+1)) < b^(k+1)
  forbid : PreObserve.Exclusion b g allow 0 (early d g) (width b) (k-1)

theorem stages {R₀ : Nat} (hb : 128 ≤ b) (span : 25*(g-d) ≤ 17*(b:Int)) (low : d ≤ g)
    (cost : 1 ≤ g) (price : g ≤ ↑b)
    (rot : ∀ j, R₀ ≤ j → Rotates (b^j) allow)
    (peak : LinearPeak b d L allow) (fast : ∀ c, Realizes b c 1 allow → g ≤ c)
    (delay : Delay b g allow) :
    ∃ U N, ∀ k ≥ N, Stage b g d allow L U k := by
  obtain ⟨U,_,late⟩ := delay.late hb
  have fit : early d g < b := by unfold early; omega
  have sq : b ≤ b^2 := by rw [Nat.pow_two]; exact Nat.le_mul_of_pos_left _ (by omega)
  obtain ⟨I,forbid⟩ := PreObserve.eventual hb
    (by unfold early; omega : 0 < early d g) (by omega)
    (by unfold width; omega : width b ≤ b) (by unfold early width; omega)
    rot (PreObserve.line_bound hb (by omega : g-d ≤ ↑b) price (Int.le_refl _) peak fast)
  obtain ⟨J,room⟩ := CutGap.eventually_space (by omega : 2 ≤ b) ((3*b)*(U+(L+1))) 0
  refine ⟨U,b+I+J+1+R₀,?_⟩
  intro k large
  have bound := room (k+2) (by omega)
  let y := b*(k+2+2)+1
  have linear : b*(k+1+2)+1 ≤ y^3 := by
    have hy : b*(k+1+2)+1 ≤ y := Nat.succ_le_succ (Nat.mul_le_mul_left b (by omega))
    have hp := Nat.pow_le_pow_right (show 0 < y from Nat.succ_pos _) (by decide : 1 ≤ 3)
    rw [Nat.pow_one] at hp
    omega
  have total : 3*b*(gap b U (k+2)+entry b L (k+1)) < b^(k+1) := by
    have cap : 3*b*(U+(L+1))*y^3 < b^(k+1) := Nat.lt_of_le_of_lt (Nat.le_add_left _ _) bound
    rw [Nat.mul_assoc (3*b),Nat.add_mul] at cap
    exact Nat.lt_of_le_of_lt (Nat.mul_le_mul_left _ (Nat.add_le_add_left
      (Nat.mul_le_mul_left (L+1) linear) (U*y^3))) cap
  exact ⟨hb,cost,price,low,fit,by omega,fun j hj => rot j (by omega),peak,late,
    Nat.lt_of_le_of_lt (Nat.mul_le_mul_right _ (by omega)) total,total,forbid (k-1) (by omega)⟩

end Classification.General.PreTerminal
