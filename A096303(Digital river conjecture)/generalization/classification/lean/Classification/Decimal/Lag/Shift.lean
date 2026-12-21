import Classification.Decimal.Lag.Defs

namespace Classification.Decimal.Lag
open Envelope

private theorem shiftPhase {B j y : Nat} (time : B≤j) (top : B≤y) :
    phase 2 0 j y=phase 2 0 (j-B) (y-B) := by
  unfold phase;omega

/-- Keep the last portion above the position threshold B. Removing
    the same prefix from the clock preserves the strict lag. -/
private theorem strip {m B i x j y : Nat} (align : 10^m ∣ B) (room : B≤9*10^m)
    (start : B≤i) (small : x≤B+9*m+40)
    (path : Trail i x j y) (stop : j≤B+10^m) (top : B≤y) :
    ∃ a b, b≤9*m+40 ∧ Trail a b (j-B) (y-B) := by
  induction path with
  | start tag =>
    unfold Tagged at tag
    rw [shiftPhase start top] at tag
    exact ⟨_,_,by omega,.start tag⟩
  | @step t v w past lag le update ih =>
    have time : B≤t := Nat.le_trans start past.track.time
    by_cases low : v<B
    · have bound : D.s v≤9*(m+1) := by
        exact D.lowDigits (m+1) v (by change v<10^(m+1);rw [Nat.pow_succ];omega)
      have tag := (Trail.step past lag le update).last
      unfold Tagged at tag
      rw [shiftPhase (by omega : B≤t+1) top] at tag
      exact ⟨_,_,by omega,.start tag⟩
    have above : B≤v := by omega
    obtain ⟨a,b,h,r⟩ := ih (by omega) above
    have digits := Speed.prefixDigits align (by omega : t-B<10^m)
    rw [Nat.add_sub_of_le time] at digits
    have bound := D.subadd B (v-B)
    rw [Nat.add_sub_of_le above] at bound
    rw [shiftPhase (by omega : B≤t+1) top,shiftPhase time above,
      show t+1-B=t-B+1 by omega] at update
    rw [show t+1-B=t-B+1 by omega]
    exact ⟨a,b,h,.step r (by omega) (by omega) update⟩

theorem lastTenth {m i x y : Nat} (big : 4≤m) (low : x≤9*(m+2)+40)
    (path : Trail i x (10^(m+1)) y)
    (ih : ∀ {a b z}, b≤9*m+40 → Trail a b (10^m) z → 4*z≤10^m) :
    4*y≤37*10^m := by
  let B := 9*10^m
  have size : 10000≤10^m := D.pow_mono big
  have eq : 10^(m+1)=B+10^m := by unfold B;rw [Nat.pow_succ];omega
  rw [eq] at path
  by_cases early : y<B
  · unfold B at early;omega
  have segment : ∃ t v, B≤t ∧ v≤B+9*m+40 ∧ Trail t v (B+10^m) y := by
    by_cases late : B≤i
    · exact ⟨i,x,late,by unfold B;omega,path⟩
    obtain ⟨z,_,r,h⟩ := path.cut (by omega : i≤B) (by omega)
    exact ⟨B,z,Nat.le_refl _,by omega,r⟩
  obtain ⟨t,v,time,small,q⟩ := segment
  obtain ⟨a,b,h,r⟩ := strip (m:=m) (B:=B) (Nat.dvd_mul_left _ _) (Nat.le_refl _) time small q
    (Nat.le_refl _) (by omega)
  rw [Nat.add_sub_cancel_left] at r
  have := ih h r
  unfold B at *;omega

end Classification.Decimal.Lag
