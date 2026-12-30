import Classification.General.MassData

/-!
Strict margins for the two tests of FiniteEntrance §2. Reserve one unit
for error at entry and another for error in the mass increment, each
measured in units of 10^(-14) of the normalized Bernoulli mass.
-/

namespace Classification.General.Mass.Slack

def scale : Nat := 100000000000000

abbrev Room (used capacity unit : Nat) :=
  scale * used + unit + unit < scale * capacity

/-- An error of at most one unit after rescaling to a common denominator. -/
abbrev Within (a b unit : Nat) := scale * (a-b) ≤ unit

theorem Within.bound {a b u : Nat} (h : Within a b u) : scale*a ≤ u + scale*b := by
  apply Nat.sub_le_iff_le_add.mp
  rw [← Nat.mul_sub_left_distrib]
  exact h

theorem Room.refine {a b u m : Nat} (h : Room a b u) (hm : 0 < m) :
    Room (a*m) (b*m) (u*m) := by
  unfold Room
  rw [← Nat.mul_assoc, ← Nat.mul_assoc, ← Nat.add_mul, ← Nat.add_mul]
  exact Nat.mul_lt_mul_of_pos_right h hm

/-- A scalar comparison at the actual first coefficient j = a−d. -/
abbrev ScalarRoom (r : Request) (z : Weight) (j : Nat) :=
  Room (z.q^(r.u-j)*before z r.b r.v)
    (z.n^(r.u-j)*(geom z r.b - before z r.b (j+r.w)))
    (z.n^(r.u-j)*geom z r.b)

abbrev StepRoom (r : Request) (s x : Nat) (c : Cut) :=
  Room (balance r c.z 8 c.time x) (balance r c.z 8 s c.pos)
    (factorD r c.z*(geom c.z r.b)^8)

def traceRoom (r : Request) : Nat → Nat → List Cut → Bool
  | _, _, [] => true
  | s, x, c :: tail =>
    decide (StepRoom r s x c) && traceRoom r c.time c.pos tail

def scalarRoomCheck (s : ScalarCase) := decide (ScalarRoom s.req s.z s.req.h)
def intervalRoomCheck (c : IntervalCase) := traceRoom c.req 0 (initial c.req) c.cuts

variable {r : Request} {z : Weight} {b i j k : Nat}

/-- Moving one digit left increases the remaining mass by at least q/n. -/
private theorem tail_step (hz : z.Valid) (hi : i < b) :
    z.q * (geom z b - before z b (i+1)) ≤ z.n * (geom z b - before z b i) := by
  have eq : z.q * scaled z b (i+1) = z.n * scaled z b i := by
    unfold scaled
    rw [show b-i = b-(i+1)+1 by omega, Nat.pow_succ', Nat.pow_succ' (n := b-(i+1))]
    ac_rfl
  apply Nat.le_of_mul_le_mul_right _ (Nat.sub_pos_of_lt hz.2)
  rw [Nat.mul_assoc, Nat.mul_assoc z.n, before_tail hz hi,
    before_tail hz (Nat.le_of_lt hi), Nat.mul_sub_left_distrib,
    Nat.mul_sub_left_distrib, eq]
  exact Nat.sub_le_sub_left (Nat.mul_le_mul_right _ (Nat.le_of_lt hz.2)) _

private theorem scalar_prev (hr : r.Valid) (hz : z.Valid) (hj : j+1 ≤ r.h)
    (ok : ScalarRoom r z (j+1)) : ScalarRoom r z j := by
  have hu := hr.2.2.1
  have hw := hr.2.2.2.2.2.2.1
  have tail := tail_step hz (by omega : j+r.w < r.b)
  have hq := ok.refine hz.qpos
  have hn := Nat.le_of_lt hz.2
  unfold ScalarRoom Room
  rw [show r.u-j = r.u-(j+1)+1 by omega, Nat.pow_succ, Nat.pow_succ z.n]
  apply Nat.lt_of_le_of_lt _ (Nat.lt_of_lt_of_le hq _)
  · rw [Nat.mul_right_comm (z.q ^ _), Nat.mul_right_comm (z.n ^ _)]
    exact Nat.add_le_add (Nat.add_le_add (Nat.le_refl _) (Nat.mul_le_mul_left _ hn))
      (Nat.mul_le_mul_left _ hn)
  · rw [show j+1+r.w = j+r.w+1 by omega, Nat.mul_assoc, Nat.mul_assoc,
      Nat.mul_comm _ z.q]
    exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ tail)

/-- Checking just the worst allowed coefficient certifies all smaller ones. -/
theorem scalar_all (hr : r.Valid) (hz : z.Valid) (ok : ScalarRoom r z r.h)
    (hj : j ≤ r.h) : ScalarRoom r z j := by
  suffices ∀ m j, j+m = r.h → ScalarRoom r z j from this (r.h-j) j (by omega)
  intro m
  induction m with
  | zero =>
    intro j eq
    rw [show j = r.h by omega]
    exact ok
  | succ m ih =>
    intro j eq
    exact scalar_prev hr hz (by omega) (ih (j+1) (by omega))

theorem scalar_refine (h : ScalarRoom r z j) (hr : r.Valid) (hz : z.Valid)
    (hj : j ≤ r.h) (k : Nat) :
    Room (z.q^(r.u-j) * cumulative z r.b (8+k) (deadline r*r.b^k))
      (z.n^(r.u-j) * (cumulative z r.b (8+k) (r.b^(8+k)) -
        cumulative z r.b (8+k) ((j+r.w)*r.b^7*r.b^k)))
      (z.n^(r.u-j) * (geom z r.b)^(8+k)) := by
  have hv := hr.2.2.2.2.2.1
  have hw := hr.2.2.2.2.2.2.1
  have hv' : r.v ≤ r.b^1 := by rw [Nat.pow_one]; omega
  have hw' : j+r.w ≤ r.b^1 := by rw [Nat.pow_one]; omega
  have time := cumulative_refine z hr.base hv' (7+k)
  have pos := cumulative_refine z hr.base hw' (7+k)
  rw [show 1+(7+k) = 8+k by omega, Nat.pow_add r.b 7 k, ← Nat.mul_assoc,
    cumulative_first] at time pos
  rw [deadline, time, pos, cumulative_top z hr.base, show (geom z r.b)^(8+k) =
      geom z r.b * (geom z r.b)^(7+k) by rw [← Nat.pow_succ', Nat.succ_add],
    ← Nat.sub_mul, ← Nat.mul_assoc, ← Nat.mul_assoc, ← Nat.mul_assoc]
  exact Room.refine h (Nat.pow_pos (geom_pos hz hr.base))

end Classification.General.Mass.Slack
