/-
  A096303, round 3: kernel-reducible evaluators for `s₂`, `F` and `G`.

  `s2` is defined by well-founded recursion, which the kernel does not unfold well. The
  fuel-based copy `s2k` reduces with the kernel's built-in arithmetic, so small concrete
  facts (`G 17 = 19`, a few updates of a comparison process, …) are proved by `decide`.
  These are single values of explicit functions, not tables of orbits.
-/
import DRCompare

namespace DR
namespace Cand

/-- Fuel-based binary digit sum (`f` halvings at most). -/
def s2k : Nat → Nat → Nat
  | 0, _ => 0
  | f + 1, n => if n = 0 then 0 else n % 2 + s2k f (n / 2)

theorem s2k_eq : ∀ f n, n < 2 ^ f → s2k f n = s2 n := by
  intro f
  induction f with
  | zero => intro n hn; simp at hn; subst hn; simp [s2k, s2_zero]
  | succ f ih =>
    intro n hn
    simp only [s2k]
    split
    · subst_vars; exact s2_zero.symm
    · rw [ih (n / 2) (by rw [Nat.pow_succ] at hn; omega), s2_eq n]; omega

/-- Digit sum with enough fuel for any argument. -/
def s2c (n : Nat) : Nat := s2k (n + 1) n

theorem s2c_eq (n : Nat) : s2c n = s2 n :=
  s2k_eq (n + 1) n (Nat.lt_of_lt_of_le (lt_two_pow' n) (Nat.pow_le_pow_right (by decide) (by omega)))

theorem s2_val (n v : Nat) (h : s2c n = v) : s2 n = v := by rw [← s2c_eq]; exact h

/-- `F` through `s2c`. -/
def stepc (n : Nat) : Nat := n + s2c n

theorem stepc_eq (n : Nat) : stepc n = step n := by unfold stepc step; rw [s2c_eq]

/-- `max_{x−j ≤ u ≤ x} F u` through `s2c`. -/
def wmaxc (x : Nat) : Nat → Nat
  | 0 => stepc x
  | j + 1 => max (wmaxc x j) (stepc (x - (j + 1)))

theorem wmaxc_eq (x : Nat) : ∀ j, wmaxc x j = wmax x j := by
  intro j
  induction j with
  | zero => exact stepc_eq x
  | succ j ih => simp only [wmaxc, wmax, ih, stepc_eq]

/-- Fuel-based bit length (`Nat.log2` is well-founded and does not reduce in the kernel). -/
def blk : Nat → Nat → Nat
  | 0, _ => 0
  | f + 1, n => if n = 0 then 0 else 1 + blk f (n / 2)

theorem lt_pow_blk : ∀ f n, n < 2 ^ f → n < 2 ^ blk f n := by
  intro f
  induction f with
  | zero => intro n hn; simp at hn; subst hn; simp [blk]
  | succ f ih =>
    intro n hn
    simp only [blk]
    split
    · subst_vars; decide
    · have := ih (n / 2) (by rw [Nat.pow_succ] at hn; omega)
      rw [Nat.add_comm, Nat.pow_succ]; omega

/-- `G` through its last `bits(x) + 1` arguments. -/
def Gc (x : Nat) : Nat := wmaxc x (blk (x + 1) x)

theorem Gc_eq (x : Nat) : Gc x = G x := by
  unfold Gc; rw [wmaxc_eq, G_eq_wmax (blk (x + 1) x) x]
  exact lt_pow_blk _ _ (Nat.lt_of_lt_of_le (lt_two_pow' x) (Nat.pow_le_pow_right (by decide) (by omega)))

theorem G_val (x v : Nat) (h : Gc x = v) : G x = v := by rw [← Gc_eq]; exact h

/-- `revStep` through `Gc`, `s2c`. -/
def revStepc (b : Int) (H i Y : Nat) : Nat :=
  (max (H : Int) ((Gc Y : Int) + b - (s2c i : Int))).toNat

theorem revStepc_eq (b : Int) (H i Y : Nat) : revStepc b H i Y = revStep b H i Y := by
  unfold revStepc revStep; rw [Gc_eq, s2c_eq]

/-- `runW` through `revStepc`. -/
def runWc (b : Int) (H n : Nat) : Nat → Nat → Nat
  | 0, Y => Y
  | k + 1, Y => revStepc b H (2 ^ n - 1 - k) (runWc b H n k Y)

theorem runWc_eq (b : Int) (H n : Nat) : ∀ k Y, runWc b H n k Y = runW b H n k Y := by
  intro k
  induction k with
  | zero => intro Y; rfl
  | succ k ih => intro Y; simp only [runWc, runW, ih, revStepc_eq]

/-- Bounded universal check over `k ≤ K` of the word prefix values, for `decide`. -/
def runWcAll (b : Int) (H n Y M : Nat) : Nat → Bool
  | 0 => runWc b H n 0 Y ≤ M
  | k + 1 => runWc b H n (k + 1) Y ≤ M && runWcAll b H n Y M k

theorem runWcAll_sound (b : Int) (H n Y M : Nat) :
    ∀ K, runWcAll b H n Y M K = true → ∀ k, k ≤ K → runW b H n k Y ≤ M := by
  intro K
  induction K with
  | zero =>
    intro h k hk
    rw [show k = 0 by omega, ← runWc_eq]; simpa [runWcAll] using h
  | succ K ih =>
    intro h k hk
    simp only [runWcAll, Bool.and_eq_true, decide_eq_true_eq] at h
    rcases Nat.lt_or_ge k (K + 1) with hk' | hk'
    · exact ih h.2 k (by omega)
    · rw [show k = K + 1 by omega, ← runWc_eq]; exact h.1

end Cand
end DR
