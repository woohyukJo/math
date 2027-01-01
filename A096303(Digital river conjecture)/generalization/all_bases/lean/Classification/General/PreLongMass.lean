import Classification.General.PreLongPrice
import Classification.General.PreLongGrid

/-! An exact clock-mass test on the weak two-digit grid. -/
namespace Classification.General.PreLong

open Mass PreObserve Matched LinePortion LinePrice DigitBand
variable {b k u v w P Q : Nat} {A : Int} {allow : Int → Prop}

theorem exact_exclusion (hb : 128 ≤ b) (ord : u < v) (cap : v ≤ b^2) (fit : w ≤ b)
    (gap : G b*time b u v < T b*gain b w)
    (rot : ∀ k, 8 ≤ k → Rotates (b^k) allow)
    (price : Bound b (z b) A allow (rate b)) :
    ∃ N, ∀ k ≥ N, Exclusion b A allow u v w k :=
  Grid.exclusion hb (valid hb) ord cap fit (R:=rate b) gap rot price

variable {g i K : Nat} {c : Int}

theorem exclusion (src : PreShort.Input b g K c allow)
    (hi : 1 ≤ i) (upper : i+2 ≤ span g c) :
    ∃ N, ∀ k ≥ N, Exclusion b (coefficient g i-4) allow 0
      (delay (span g c) i) (4+budget b i) k := by
  have hb := src.base
  have span' := src.span
  have cheap := src.high
  have le : span g c ≤ 3*b/5 := by unfold span; omega
  have big := Nat.mul_le_mul_right b hb
  rw [← Nat.pow_two b] at big
  have key := price hb src.top le hi upper
  let u := delay (span g c) i
  have small : u ≤ b := by unfold u delay; omega
  have hp := Nat.mul_pos (geom_pos (valid hb) (by omega : 0 < b))
    (Nat.pow_pos (n := b-1) (valid hb).qpos)
  have gap : G b*time b 0 u < T b*gain b (4+budget b i) := by
    rw [time,cumulative_zero,Nat.sub_zero,Grid.one (by omega) (valid hb) small,gain,
      ← Nat.mul_assoc,← Nat.mul_assoc,Nat.mul_comm (T b) (G b)]
    apply Nat.mul_lt_mul_of_pos_left _ hp
    change before (z b) b u + _ < _ at key
    omega
  exact exact_exclusion hb (by unfold delay; omega) (by omega)
    (by unfold budget; omega) gap src.rot
    (line_bound hb (by omega : (g:Int)-c ≤ ↑b) (by omega)
      (by unfold coefficient; omega) src.peak src.speed)

theorem early (src : PreShort.Input b g K c allow) :
    ∃ N, ∀ k ≥ N, ∀ i, 1 ≤ i → i+2 ≤ span g c →
      Exclusion b (coefficient g i-4) allow 0 (delay (span g c) i) (4+budget b i) k := by
  let J := span g c-2
  have each (i : Fin J) := exclusion src (i := i.val+1) (by omega)
    (by have := i.isLt; unfold J at *; omega)
  obtain ⟨N,valid⟩ := Classical.axiomOfChoice each
  obtain ⟨M,hM⟩ := fin_bound N
  refine ⟨M,?_⟩
  intro k hk i hi upper lo t lead excess x p hit
  let e : Fin J := ⟨i-1,by unfold J; omega⟩
  obtain ⟨_,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : i ≠ 0)
  exact valid e k (Nat.le_trans (hM e) hk) hit

end Classification.General.PreLong
