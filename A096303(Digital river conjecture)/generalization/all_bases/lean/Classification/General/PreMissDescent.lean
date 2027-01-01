import Classification.General.PreTerminalGap

/-! A future near-hit forces all earlier high simple cuts to be
near-hits. Apply the delay estimate separately in each translated
cell. This requires no smallness of the original launch. -/
namespace Classification.General.PreMiss
open PreTerminal

variable {b L U h n k q N : Nat} {g d p : Int} {x : Nat → Nat} {allow : Int → Prop}

/-- An ordinary path on all finite intervals. -/
structure Run (b : Nat) (g : Int) (x : Nat → Nat) (p : Int) : Prop where
  path : ∀ {lo hi}, ExactPortion b g lo hi x
  phase : ∀ {lo hi}, PortionPhase b g lo hi x p

def Near (b U k q : Nat) (x : Nat → Nat) : Prop :=
  q*b^(k+1) ≤ x (q*b^k)+gap b U (k+2)

theorem prior (stage : Stage b g d allow L U k) (run : Run b g x p) (ok : allow p)
    (lt : q < b) (last : Near b U k (q+1) x) :
    q*b^(k+1) ≤ x (q*b^k)+gap b U k := by
  apply Nat.le_of_not_gt
  intro behind
  have size := stage.small
  have hb := stage.base
  have hk := stage.large
  have budget : 3*b*b^(k-1+1) = 3*b^(k+1) := by
    rw [Nat.sub_add_cancel (by omega : 1 ≤ k),Nat.pow_succ',Nat.mul_assoc]
  have stop : (q+1)*b^k ≤ b^(k+1) := by
    rw [Nat.pow_succ']
    exact Nat.mul_le_mul_right _ lt
  have order : q*b^k ≤ (q+1)*b^k := by rw [Nat.succ_mul]; omega
  have span : (q+1)*b^k-q*b^k ≤ b^(k-1+1) := by
    rw [Nat.succ_mul,Nat.sub_add_cancel (by omega : 1 ≤ k)]
    omega
  have room : 10*(q*b^(k+1))+3*b*b^(k-1+1) < 10*b^(k+2) := by
    have := Nat.mul_le_mul_right (b^(k+1)) (by omega : q+1 ≤ b)
    rw [Nat.succ_mul] at this
    rw [Nat.pow_succ' (n:=k+1)]
    omega
  have estimate := stage.deficit run.path ok run.phase order order stop span room
    (by rw [Nat.max_self]; exact behind)
  unfold Near at last
  rw [Nat.succ_mul q (b^(k+1))] at last
  omega

theorem earlier (stage : Stage b g d allow L U k) (run : Run b g x p) (ok : allow p)
    (lt : q ≤ n) (top : n ≤ b) (last : Near b U k n x) : Near b U k q x := by
  induction n with
  | zero => rwa [show q=0 by omega]
  | succ n ih =>
    by_cases same : q=n+1
    · rwa [same]
    have := prior stage run ok (by omega : n < b) last
    have := gap_mono b U (by omega : k ≤ k+2)
    exact ih (by omega) (by omega) (by unfold Near; omega)

theorem lower (all : ∀ k ≥ N, Stage b g d allow L U k) (run : Run b g x p) (ok : allow p)
    (large : N ≤ h) (span : h ≤ k) (last : Near b U k b x) :
    Near b U h b x := by
  induction k with
  | zero => rwa [show h=0 by omega]
  | succ k ih =>
    by_cases same : h=k+1
    · rwa [same]
    have stage := all (k+1) (by omega)
    have hb := stage.base
    have two := earlier stage run ok (by omega : 2 ≤ b) (Nat.le_refl _) last
    have one := prior (q:=1) stage run ok (by omega) two
    rw [Nat.one_mul,Nat.one_mul] at one
    have extra := gap_mono b U (by omega : k+1 ≤ k+2)
    apply ih (by omega)
    rw [Near,← Nat.pow_succ' (n:=k+1),← Nat.pow_succ' (n:=k)]
    exact Nat.le_trans one (Nat.add_le_add_left extra _)

/-- The deadline j+1 has at least the height required at cut j. -/
theorem deadline (all : ∀ k ≥ N, Stage b g d allow L U k) (run : Run b g x p) (ok : allow p)
    (large : N ≤ h) (span : h ≤ k) (last : Near b U k b x) (lt : q < b) :
    q*b^(h+1) ≤ x ((q+1)*b^h) := by
  have stage := all h large
  have full := lower all run ok large span last
  have here := earlier stage run ok (by omega : q+1 ≤ b) (Nat.le_refl _) full
  have := stage.small
  rw [Near,Nat.succ_mul q (b^(h+1))] at here
  omega

end Classification.General.PreMiss
