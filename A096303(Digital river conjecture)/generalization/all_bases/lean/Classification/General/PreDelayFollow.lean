import Classification.General.PreDelayRecord
import Classification.General.PreDelayChecked

/-! A finite chain has one order threshold, obtained by taking
the maximum of the finitely many thresholds for successive records.
The record is constant before entry and clipped at the first hit. -/
namespace Classification.General.PreDelay
open Matched LinePortion DigitBand

variable {b L u h k : Nat} {A g d : Int} {allow : Int → Prop} {cuts : List Cut}

def Stops (b : Nat) (A : Int) (allow : Int → Prop) (u h : Nat) : Prop :=
  ∃ K, ∀ k ≥ K, ∀ {l t τ e : Nat} {x : Nat → Nat} {p : Int},
    PortionHit b A (b^(3+k)) l t x τ e → allow p → PortionPhase b A l t x p →
    record b k l t x u ≤ h*b^k → t ≤ b^2*b^k → False

theorem chain (hb : 128 ≤ b) (rot : ∀ k, 8 ≤ k → Rotates (b^k) allow)
    (bounds : ∀ strong, Bound b (wt b strong) A allow (rate b (wt b strong)))
    (ok : trace b u h cuts = true) : Stops b A allow u h := by
  induction cuts generalizing u h with
  | nil =>
    rw [trace,decide_eq_true_eq] at ok
    refine ⟨0,?_⟩
    intro k _ l t τ e x p hit _ _ small last
    have stop := Nat.le_trans last (Nat.mul_le_mul_right (b^k) ok.1)
    rw [record,hit.record_end stop,Nat.pow_add] at small
    exact Nat.not_le_of_gt (Nat.mul_lt_mul_of_pos_right ok.2
      (Nat.pow_pos (by omega : 0 < b))) small
  | cons c rest ih =>
    rw [trace,Bool.and_eq_true] at ok
    obtain ⟨N,step⟩ := single hb rot (bounds _) ok.1
    obtain ⟨M,finish⟩ := ih ok.2
    refine ⟨N+M,?_⟩
    intro k hk l t τ e x p hit group tag small last
    have next := step k (by omega) hit group tag small
    exact finish k (by omega) hit group tag next last

private theorem member_at {js : List Job} {n first : Nat}
    (rs : js.map Job.b = (List.range n).map (first+·)) (hb : first ≤ b)
    (top : b < first+n) : b ∈ js.map Job.b := by
  rw [rs]
  exact List.mem_map.mpr ⟨b-first,List.mem_range.mpr (by omega),by omega⟩

theorem find_in {js : List Job} (ok : js.all test = true)
    (member : b ∈ js.map Job.b) :
    ∃ cuts, validStrong b = true ∧ trace b b (start b) cuts = true := by
  obtain ⟨J,whereAt,eq⟩ := List.mem_map.mp member
  have checked := List.all_eq_true.mp ok J whereAt
  unfold test at checked
  rw [eq] at checked
  exact ⟨J.cuts,Bool.and_eq_true_iff.mp checked⟩

theorem find (hb : 128 ≤ b) (top : b ≤ 256) :
    ∃ cuts, validStrong b = true ∧ trace b b (start b) cuts = true :=
  find_in verified (member_at roster hb (by omega))

theorem stops (hb : 128 ≤ b) (top : b ≤ 256)
    (span : 5*(g-d) ≤ 3*(b:Int)) (cap : g ≤ ↑b)
    (rot : ∀ k, 8 ≤ k → Rotates (b^k) allow)
    (peak : LinearPeak b d L allow) (speed : ∀ c, Realizes b c 1 allow → g ≤ c)
    (high : A ≤ g) :
    Stops b (A-↑(bump b)) allow b (start b) := by
  obtain ⟨cuts,valid,ok⟩ := find hb top
  exact chain hb rot (line_price hb span cap peak speed valid high) ok

end Classification.General.PreDelay
