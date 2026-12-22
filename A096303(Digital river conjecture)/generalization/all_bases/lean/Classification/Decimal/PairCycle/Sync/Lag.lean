import Classification.Decimal.PairCycle.Sync.Interior

namespace Classification.Decimal.PairCycle.Sync
open Envelope (Track)
open Ascend (Path)

variable {k T K e B i j : Nat} {y : Nat → Int}

theorem Word.smallStart (g : Word k T K e B y) (q : Interior T B y i T) (lo : i≤T)
    (sm : i=0 ∨ dist T (y (B-i))≤30*k) : dist T (y (B-i))≤30*k := by
  rcases sm with a|a
  · subst i;have := g.lags q (Nat.le_refl _) lo (by decide);omega
  exact a

/-- Advancing the comparison clock by one changes the inequality
    and switches the phase, while preserving the height. -/
theorem Word.shift (g : Word k T K e B y) (q : Interior T B y i T)
    (lo : i≤j) (hi : j≤T) :
    Lag (i+1) (dist T (y (B-i))) (j+1) (dist T (y (B-j))) := by
  induction j with
  | zero =>
    have e : i=0 := by omega
    subst i
    have tag := g.tag hi (q 0 (Nat.le_refl _) hi)
    apply Lag.start
    unfold Tag at tag
    unfold Stamp Envelope.phase
    simp only [Nat.zero_mod,if_true] at tag
    rw [if_neg (by decide : ¬(0+1)%2=0)];omega
  | succ j ih =>
    by_cases eq : i=j+1
    · subst i
      have tag := g.tag hi (q (j+1) (Nat.le_refl _) hi)
      apply Lag.start
      unfold Tag at tag
      unfold Stamp Envelope.phase
      split at tag <;> split <;> omega
    have old := ih (by omega) (by omega)
    have a := q (j+1) lo hi
    have step : dist T (y (B-(j+1)))+D.s j=
        dist T (y (B-j))+D.s (dist T (y (B-j))) := by
      have r := g.rule hi (q j (by omega) (by omega))
      unfold inside at a
      unfold dist at *;omega
    apply Lag.step old
    · intro h
      have := g.lags q (by omega : i≤j) (by omega) (by omega);omega
    · have := D.nextDigit j;omega
    have := residue j
    have := residue (dist T (y (B-j)))
    unfold Envelope.phase;omega

theorem Word.terminal (g : Word k T K e B y) (q : Interior T B y i T)
    (lo : i<T) : dist T (y (B-T))≤dist T (y (B-(T-1))) := by
  have prev := q (T-1) (by omega) (by omega)
  have r := g.rule (by omega : T-1<T) prev
  rw [Nat.sub_add_cancel (by omega : 1≤T)] at r
  have last := q T (by omega) (Nat.le_refl _)
  have d := g.complement (by omega : 0<T)
  rw [Nat.sub_zero,D.s_zero] at d
  unfold inside at prev last
  have b := g.complement (by omega : (y (B-(T-1))).toNat<T)
  rw [show T-1-(y (B-(T-1))).toNat=dist T (y (B-(T-1))) by unfold dist;omega] at b
  unfold dist at *;omega

theorem Word.lastLag (g : Word k T K e B y) (q : Interior T B y i T) (lo : i<T) :
    Lag (i+1) (dist T (y (B-i))) T (dist T (y (B-(T-1)))) := by
  have p := g.shift q (by omega : i≤T-1) (by omega)
  rw [Nat.sub_add_cancel (by omega : 1≤T)] at p
  exact p

end Classification.Decimal.PairCycle.Sync
