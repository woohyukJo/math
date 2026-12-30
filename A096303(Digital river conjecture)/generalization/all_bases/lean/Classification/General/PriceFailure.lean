import Classification.General.CoarseExtremal
import Classification.General.LimitPrice

/-!
From a failure of the normalized line estimate to an often-high cell.
One failing sample bounds all permitted prices. Round their common upper
bound on the grid of denominator 2E, retaining a full tick of separation.
-/

namespace Classification.General.LinePrice

open Mass Mass.Slack CoarseExtremal

variable {r : Request} {z : Weight} {d a A : Int} {E P Q U V T s t : Nat}

/-- The permitted family is always inhabited by a unit line. -/
theorem permitted_unit (r : Request) (d a : Int) : Permitted r d a a 0 :=
  ⟨by omega, by omega, by omega, by omega⟩

private def StrictUpper (r : Request) (z : Weight) (d a A : Int) (P Q : Nat) : Prop :=
  ∀ c v, Permitted r d a c v → Q * (line r z A c v).num < P * (line r z A c v).den

private def Fails (r : Request) (z : Weight) (d a A : Int) (E T U V : Nat) : Prop :=
  ∀ c v, Permitted r d a c v →
    (line r z A c v).den * T <
      E * ((line r z A c v).den * V - (line r z A c v).num * U)

/- The first grid point strictly above every permitted price has a
predecessor reached by some permitted price. -/
private theorem first_upper (upper : StrictUpper r z d a A P Q) :
    ∃ p : Nat, StrictUpper r z d a A (p+1) Q ∧
      ∃ c v, Permitted r d a c v ∧ p * (line r z A c v).den ≤ Q * (line r z A c v).num := by
  induction P with
  | zero =>
    have h := upper a 0 (permitted_unit r d a)
    rw [Nat.zero_mul] at h
    omega
  | succ p ih =>
    by_cases h : StrictUpper r z d a A p Q
    · exact ih h
    refine ⟨p, upper, ?_⟩
    apply Classical.byContradiction
    intro missing
    exact h (fun c v ok => Nat.lt_of_not_ge fun le => missing ⟨c, v, ok, le⟩)

private theorem rate_gap {x : Rate} (below : P*x.den ≤ 2*E*x.num)
    (input : U ≤ T) (gap : x.den*T < E*(x.den*V - x.num*U)) :
    (P+2)*U < 2*E*V := by
  rw [Nat.mul_sub] at gap
  have strict := Nat.add_lt_of_lt_sub gap
  apply Nat.lt_of_mul_lt_mul_left (a := x.den)
  calc
    _ = (P*x.den)*U + 2*(x.den*U) := by rw [Nat.add_mul, Nat.mul_add]; ac_rfl
    _ ≤ (2*E*x.num)*U + 2*(x.den*T) :=
      Nat.add_le_add (Nat.mul_le_mul_right _ below)
        (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ input))
    _ = 2*(x.den*T + E*(x.num*U)) := by rw [Nat.mul_add 2]; ac_rfl
    _ < 2*(E*(x.den*V)) := Nat.mul_lt_mul_of_pos_left strict (by decide)
    _ = _ := by ac_rfl

/- The price separator is fixed by one failure and works at every later
failure, even if the sampled masses themselves vary without bound. -/
private theorem separator (pos : 0 < U) (failure : Fails r z d a A E T U V) :
    ∃ P Q : Nat, 0 < P ∧ 0 < Q ∧ StrictUpper r z d a A P Q ∧
      ∀ T U V, U ≤ T → Fails r z d a A E T U V → (P+1)*U < Q*V := by
  have he : 0 < E := by
    have h := failure a 0 (permitted_unit r d a)
    exact Nat.pos_of_mul_pos_right (Nat.lt_of_le_of_lt (Nat.zero_le _) h)
  have hq : 0 < 2*E := by omega
  have cap : StrictUpper r z d a A (2*E*V) (2*E) := by
    intro c v ok
    let x := line r z A c v
    have h : x.den*T < E*(x.den*V-x.num*U) := failure c v ok
    have hdiff := Nat.pos_of_mul_pos_left (Nat.lt_of_le_of_lt (Nat.zero_le _) h)
    have small := Nat.lt_of_le_of_lt (Nat.le_mul_of_pos_right x.num pos) (Nat.lt_of_sub_pos hdiff)
    calc
      _ < 2*E*(x.den*V) := Nat.mul_lt_mul_of_pos_left small hq
      _ = _ := by unfold x; ac_rfl
  obtain ⟨p, above, c, v, ok, below⟩ := first_upper cap
  refine ⟨p+1, 2*E, Nat.succ_pos _, hq, above, ?_⟩
  intro T' U' V' input fail
  exact rate_gap below input (fail c v ok)

/- A strict increase of the difference of two quantities has a strict
increase across at least one adjacent pair of indices. -/
private theorem high_step (u v : Nat → Nat) (hst : s < t)
    (high : u t + v s < u s + v t) :
    ∃ i : Nat, s ≤ i ∧ i < t ∧ u (i+1) + v i < u i + v (i+1) := by
  induction t with
  | zero => omega
  | succ t ih =>
    by_cases last : u (t+1) + v t < u t + v (t+1)
    · exact ⟨t, Nat.le_of_lt_succ hst, Nat.lt_succ_self _, last⟩
    have lt : s < t := by
      by_cases eq : s = t
      · subst s; omega
      omega
    obtain ⟨i, hi, hi', h⟩ := ih lt (by omega)
    exact ⟨i, hi, Nat.lt_succ_of_lt hi', h⟩

theorem ratio_step (u v : Nat → Nat) (hst : s < t)
    (mono : ∀ i j, i ≤ j → j ≤ t → u i ≤ u j)
    (high : P*(u t-u s) < Q*(v t-v s)) :
    ∃ i : Nat, s ≤ i ∧ i < t ∧ P*(u (i+1)-u i) < Q*(v (i+1)-v i) := by
  rw [Nat.mul_sub, Nat.mul_sub] at high
  have ord := Nat.mul_le_mul_left P (mono s t (Nat.le_of_lt hst) (Nat.le_refl _))
  have h : P*u t + Q*v s < P*u s + Q*v t := by omega
  obtain ⟨i, hi, hi', step⟩ := high_step (fun j => P*u j) (fun j => Q*v j) hst h
  refine ⟨i, hi, hi', ?_⟩
  have le := Nat.mul_le_mul_left P (mono i (i+1) (Nat.le_succ _) hi')
  rw [Nat.mul_sub, Nat.mul_sub]
  omega

theorem often_one {test : Nat → Nat → Prop}
    (often : ∀ N, ∃ n ≥ N, ∃ i, s ≤ i ∧ i < t ∧ test n i) :
    ∃ i, s ≤ i ∧ i < t ∧ ∀ N, ∃ n ≥ N, test n i := by
  apply Classical.byContradiction
  intro miss
  have each (i : Nat) (hi : i ∈ List.range t) : Eventually fun n => s ≤ i → ¬ test n i := by
    by_cases low : s ≤ i
    · have ne : ¬ ∀ N, ∃ n ≥ N, test n i :=
        fun ex => miss ⟨i, low, List.mem_range.mp hi, ex⟩
      obtain ⟨N, hN⟩ := Classical.not_forall.mp ne
      exact ⟨N, fun n hn _ h => hN ⟨n, hn, h⟩⟩
    exact ⟨0, fun _ _ h => False.elim (low h)⟩
  obtain ⟨N, all⟩ := Requests.eventually_all (List.range t) each
  obtain ⟨n, hn, i, hi, hi', test⟩ := often N
  exact all n hn i (List.mem_range.mpr hi') hi test

variable {depth : Nat → Nat} {y : Nat → Nat → Nat}

/-- Read integer endpoints of the eight-digit grid in the finer records. -/
def recordSample (r : Request) (depth : Nat → Nat) (y : Nat → Nat → Nat) (n i : Nat) :=
  y n (i * r.b^(depth n))

private def inputMass (r : Request) (z : Weight) (depth : Nat → Nat) (n i : Nat) :=
  mass r z (depth n) (lift r (depth n) i)

private def outputMass (r : Request) (z : Weight) (depth : Nat → Nat)
    (y : Nat → Nat → Nat) (n i : Nat) :=
  mass r z (depth n) (recordSample r depth y n i)

private theorem highAt_iff (R : Records r.b (fun n => 8+depth n) y) (hz : z.Valid)
    (n i P Q : Nat) :
    HighAt (R.grids hz n) P Q 8 i ↔
      P * (inputMass r z depth n (i+1) - inputMass r z depth n i) <
        Q * (outputMass r z depth y n (i+1) - outputMass r z depth y n i) := by
  simp only [HighAt, High, origin, Records.grids, ExtremalCell.bernoulli, ExtremalCell.X,
    ExtremalCell.Y, ExtremalCell.span, Nat.add_sub_cancel_left, inputMass, outputMass,
    mass, lift, recordSample, Nat.succ_mul]

/-- Failure on a fixed interval yields a single recurring cell and a
positive rational separator. The cell exceeds (P+1)/Q infinitely often,
while every permitted line is strictly cheaper than P/Q. -/
theorem price_failure (R : Records r.b (fun n => 8+depth n) y) (hz : z.Valid)
    (hst : s < t) (ht : t ≤ r.b^8)
    (bad : ¬ Approximable r z d a A depth (recordSample r depth y) s t) :
    ∃ i P Q : Nat, s ≤ i ∧ i < t ∧ 0 < P ∧ 0 < Q ∧
      OftenHigh (R.grids hz) (P+1) Q 8 i ∧
      ∀ c v, Permitted r d a c v → Q*(line r z A c v).num < P*(line r z A c v).den := by
  have hb : 0 < r.b := Nat.lt_trans Nat.zero_lt_one R.base
  let u := inputMass r z depth
  let w := outputMass r z depth y
  have top (n : Nat) : lift r (depth n) t ≤ r.b^(8+depth n) := by
    rw [lift, Nat.pow_add]
    exact Nat.mul_le_mul_right _ ht
  have mono (n i j : Nat) (hij : i ≤ j) (hj : j ≤ t) : u n i ≤ u n j := by
    exact cumulative_mono hz hb (Nat.mul_le_mul_right (r.b^(depth n)) hij)
      (Nat.le_trans (Nat.mul_le_mul_right _ hj) (top n))
  have pos (n : Nat) : 0 < u n t - u n s :=
    Nat.sub_pos_of_lt (cumulative_strict hz hb
      (Nat.mul_lt_mul_of_pos_right hst (Nat.pow_pos hb)) (top n))
  have input (n : Nat) : u n t - u n s ≤ total r z (depth n) := by
    have h := cumulative_mono hz hb (top n) (Nat.le_refl _)
    rw [cumulative_top z hb] at h
    exact Nat.le_trans (Nat.sub_le _ _) h
  unfold Approximable at bad
  obtain ⟨E, fail⟩ := Classical.not_forall.mp bad
  have frequent (N : Nat) :
      ∃ n ≥ N, Fails r z d a A E (total r z (depth n)) (u n t-u n s) (w n t-w n s) := by
    apply Classical.byContradiction
    intro never
    apply fail
    refine ⟨N, ?_⟩
    intro n hn
    apply Classical.byContradiction
    intro none
    exact never ⟨n, hn, fun c v ok => Nat.lt_of_not_ge (fun h => none ⟨c, v, ok, h⟩)⟩
  obtain ⟨n₀, _, first⟩ := frequent 0
  obtain ⟨P, Q, hp, hq, cap, over⟩ := separator (pos n₀) first
  have often (N : Nat) : ∃ n ≥ N, ∃ i, s ≤ i ∧ i < t ∧ HighAt (R.grids hz n) (P+1) Q 8 i := by
    obtain ⟨n, hn, hn'⟩ := frequent N
    have ratio := over _ _ _ (input n) hn'
    obtain ⟨i, hi, hi', high⟩ := ratio_step (u n) (w n) hst (mono n) ratio
    exact ⟨n, hn, i, hi, hi', (highAt_iff R hz n i (P+1) Q).mpr high⟩
  obtain ⟨i, hi, hi', high⟩ := often_one often
  exact ⟨i, P, Q, hi, hi', hp, hq, high, cap⟩

/-- It is enough to pay one grid tick below every recurrent threshold.
No uniform choice of line across cells or thresholds is required. -/
theorem approximable_of_gap (R : Records r.b (fun n => 8+depth n) y) (hz : z.Valid)
    (hst : s < t) (ht : t ≤ r.b^8)
    (pay : ∀ i, s ≤ i → i < t → ∀ P Q : Nat, 0 < P → 0 < Q →
      OftenHigh (R.grids hz) (P+1) Q 8 i →
      ∃ c v, Permitted r d a c v ∧ P*(line r z A c v).den ≤ Q*(line r z A c v).num) :
    Approximable r z d a A depth (recordSample r depth y) s t := by
  apply Classical.byContradiction
  intro bad
  obtain ⟨i, P, Q, hi, hi', hp, hq, high, cap⟩ := price_failure R hz hst ht bad
  obtain ⟨c, v, ok, paid⟩ := pay i hi hi' P Q hp hq high
  exact Nat.not_le_of_gt (cap c v ok) paid

theorem approximable_of_often_high (R : Records r.b (fun n => 8+depth n) y) (hz : z.Valid)
    (hst : s < t) (ht : t ≤ r.b^8)
    (pay : ∀ i, s ≤ i → i < t → ∀ P Q : Nat, 0 < P → 0 < Q →
      OftenHigh (R.grids hz) P Q 8 i →
      ∃ c v, Permitted r d a c v ∧ P*(line r z A c v).den ≤ Q*(line r z A c v).num) :
    Approximable r z d a A depth (recordSample r depth y) s t := by
  apply approximable_of_gap R hz hst ht
  intro i hi hi' P Q _ hq high
  obtain ⟨c, v, ok, paid⟩ := pay i hi hi' (P+1) Q (Nat.succ_pos _) hq high
  exact ⟨c, v, ok, Nat.le_trans (Nat.mul_le_mul_right _ (Nat.le_succ P)) paid⟩

/-- The diagonal argument can instead return a line separately for each
strictly smaller positive rational. -/
theorem approximable_of_smaller (R : Records r.b (fun n => 8+depth n) y) (hz : z.Valid)
    (hst : s < t) (ht : t ≤ r.b^8)
    (pay : ∀ i, s ≤ i → i < t → ∀ P Q : Nat, 0 < P → 0 < Q →
      OftenHigh (R.grids hz) P Q 8 i → ∀ p q : Nat, 0 < p → 0 < q → p*Q < P*q →
      ∃ c v, Permitted r d a c v ∧ p*(line r z A c v).den ≤ q*(line r z A c v).num) :
    Approximable r z d a A depth (recordSample r depth y) s t := by
  apply approximable_of_gap R hz hst ht
  intro i hi hi' P Q hp hq high
  exact pay i hi hi' (P+1) Q (Nat.succ_pos _) hq high P Q hp hq
    (Nat.mul_lt_mul_of_pos_right (Nat.lt_succ_self _) hq)

/-- The violating fixed cell yields a diagonal with the same full tick of
separation. Only the diagonal extraction uses coarse-level caps. -/
theorem diagonal_of_price_failure {M : Nat}
    (R : Records r.b (fun n => 8+depth n) y) (hz : z.Valid)
    (hst : s < t) (ht : t ≤ r.b^8) (caps : LevelCaps (R.grids hz) M)
    (bad : ¬ Approximable r z d a A depth (recordSample r depth y) s t) :
    ∃ (i P Q : Nat) (p : Nat → Pick), s ≤ i ∧ i < t ∧ 0 < P ∧ 0 < Q ∧
      Diagonal (R.grids hz) M (P+1) Q 8 i p ∧
      ∀ c v, Permitted r d a c v → Q*(line r z A c v).num < P*(line r z A c v).den := by
  obtain ⟨i, P, Q, hi, hi', hp, hq, high, cap⟩ := price_failure R hz hst ht bad
  obtain ⟨p, diag⟩ := R.diagonal hz (Nat.lt_of_lt_of_le hi' ht) caps high
  exact ⟨i, P, Q, p, hi, hi', hp, hq, diag, cap⟩

/-- Interface for a price supplied from the extracted diagonal. -/
theorem approximable_of_diagonal {M : Nat}
    (R : Records r.b (fun n => 8+depth n) y) (hz : z.Valid)
    (hst : s < t) (ht : t ≤ r.b^8) (caps : LevelCaps (R.grids hz) M)
    (pay : ∀ i, s ≤ i → i < t → ∀ P Q : Nat, 0 < P → 0 < Q →
      ∀ p, Diagonal (R.grids hz) M (P+1) Q 8 i p →
      ∃ c v, Permitted r d a c v ∧ P*(line r z A c v).den ≤ Q*(line r z A c v).num) :
    Approximable r z d a A depth (recordSample r depth y) s t := by
  apply Classical.byContradiction
  intro bad
  obtain ⟨i, P, Q, p, hi, hi', hp, hq, diag, cap⟩ :=
    diagonal_of_price_failure R hz hst ht caps bad
  obtain ⟨c, v, ok, paid⟩ := pay i hi hi' P Q hp hq p diag
  exact Nat.not_le_of_gt (cap c v ok) paid

/-- Transport to a separately named depth sequence and sampling function.
Only agreement at the two endpoints is required. -/
theorem sampled_approximable {H : Nat → Nat} {f : Nat → Nat → Nat}
    (R : Records r.b H y) (hz : z.Valid) (hst : s < t) (ht : t ≤ r.b^8)
    (depth_eq : ∀ n, H n = 8+depth n)
    (start : ∀ n, f n s = y n (s*r.b^(depth n)))
    (finish : ∀ n, f n t = y n (t*r.b^(depth n)))
    (pay : ∀ i, s ≤ i → i < t → ∀ P Q : Nat, 0 < P → 0 < Q →
      OftenHigh (R.grids hz) (P+1) Q 8 i →
      ∃ c v, Permitted r d a c v ∧ P*(line r z A c v).den ≤ Q*(line r z A c v).num) :
    Approximable r z d a A depth f s t := by
  have hH : H = fun n => 8+depth n := funext depth_eq
  subst H
  intro E
  apply (approximable_of_gap R hz hst ht pay E).imp
  intro n hn
  rw [start, finish]
  exact hn

end Classification.General.LinePrice
