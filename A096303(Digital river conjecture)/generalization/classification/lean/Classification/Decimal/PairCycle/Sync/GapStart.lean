import Classification.Decimal.PairCycle.Sync.Seed

namespace Classification.Decimal.PairCycle.Sync
open Envelope

private theorem removePhase {B j y : Nat} (time : B≤j) (top : B≤y) :
    phase 1 0 j y=phase 1 0 (j-B) (y-B) := by
  unfold phase;omega

private theorem removeStamp {B j y : Nat} (ten : 10 ∣ B) (time : B≤j) (top : B≤y)
    (tag : Stamp 3 1 0 j y) : Stamp 3 1 0 (j-B) (y-B) := by
  unfold Stamp at tag ⊢
  rw [removePhase time top,show j%2=(j-B)%2 by omega] at tag
  exact tag

/-- Keep only the last portion above B. A common shift by a multiple
    of ten preserves both the phase parity and the lag test. -/
theorem strip {m B i x j y : Nat} (align : 10^m ∣ B) (ten : 10 ∣ B)
    (room : B≤100*10^m) (start : B≤i) (small : x≤B+9*m+40)
    (path : Lag i x j y) (stop : j≤B+10^m) (top : B≤y) :
    ∃ a b, b≤9*m+40 ∧ Lag a b (j-B) (y-B) := by
  induction path with
  | start tag =>
    exact ⟨_,_,by omega,.start (removeStamp ten start top tag)⟩
  | @step t v w past lag le update ih =>
    have time : B≤t := Nat.le_trans start past.track.time
    by_cases low : v<B
    · have bound : D.s v≤9*(m+2) :=
        D.lowDigits (m+2) v (by change v<10^(m+2);rw [Nat.pow_add];omega)
      have tag := (Lag.step past lag le update).last
      exact ⟨_,_,by omega,.start (removeStamp ten (by omega) top tag)⟩
    have above : B≤v := by omega
    obtain ⟨a,b,h,r⟩ := ih (by omega) above
    have digits := Speed.prefixDigits align (by omega : t-B<10^m)
    rw [Nat.add_sub_of_le time] at digits
    have bound := D.subadd B (v-B)
    rw [Nat.add_sub_of_le above] at bound
    rw [removePhase (by omega : B≤t+1) top,removePhase time above,
      show t+1-B=t-B+1 by omega] at update
    rw [show t+1-B=t-B+1 by omega]
    exact ⟨a,b,h,.step r (by omega) (by omega) update⟩

/-- At B+2 the lag test bounds any existing excess by one.
    A later fresh input starts below the pivot. -/
theorem tailQuarter {m B i x y : Nat} (big : 4≤m) (align : 10^m ∣ B)
    (room : B≤100*10^m) (small : x≤B) (path : Lag i x (B+10^m) y) :
    4*y≤4*B+10^m := by
  have size : 10000≤10^m := D.pow_mono big
  have ten : 10 ∣ B := Nat.dvd_trans (Nat.pow_dvd_pow 10 (by omega : 1≤m)) align
  by_cases early : y<B
  · omega
  have segment : ∃ t v, B≤t ∧ v≤B+9*m+40 ∧ Lag t v (B+10^m) y := by
    by_cases late : B+2≤i
    · exact ⟨i,x,by omega,by omega,path⟩
    obtain ⟨z,_,r,h⟩ := path.cut (by omega : i≤B+2) (by omega)
    have := h (by omega)
    exact ⟨B+2,z,by omega,by omega,r⟩
  obtain ⟨t,v,time,low,q⟩ := segment
  obtain ⟨a,b,h,r⟩ := strip align ten room time low q (Nat.le_refl _) (by omega)
  rw [Nat.add_sub_cancel_left] at r
  have := PairCycle.quarter big h r
  omega

theorem gapStart {i x y : Nat} (low : x≤40000) (path : Lag i x 1000000 y) :
    y+6500≤1000000 := by
  have := tailQuarter (m:=5) (B:=900000) (by decide) (by decide)
    (by decide) (by omega : x≤900000) path
  omega

theorem endLag {k i x y : Nat} (hk : 96≤k) (top : x≤9*10^k-10^(k-1))
    (path : Lag i x (9*10^k) y) : 4*y+3*10^(k-1)≤4*(9*10^k) := by
  have scale : 10^k=10*10^(k-1) := by
    rw [← Nat.pow_succ',show (k-1).succ=k by omega]
  have endTime : 9*10^k=89*10^(k-1)+10^(k-1) := by omega
  rw [endTime] at path
  have := tailQuarter (by omega : 4≤k-1) (Nat.dvd_mul_left (10^(k-1)) 89)
    (by omega) (by omega : x≤89*10^(k-1)) path
  omega

end Classification.Decimal.PairCycle.Sync
