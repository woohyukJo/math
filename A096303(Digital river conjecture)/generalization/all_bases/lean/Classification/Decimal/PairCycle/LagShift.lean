import Classification.Decimal.PairCycle.LagDefs

namespace Classification.Decimal.PairCycle
open Envelope

variable {i x j y : Nat}

theorem Lag.track (p : Lag i x j y) : Track 1 0 i x j y := by
  induction p with
  | start => exact .start
  | step _ _ le e ih => exact .step ih le e

theorem Lag.tag (p : Lag i x j y) : Stamp 3 1 0 i x := by
  induction p with
  | start t => exact t
  | step _ _ _ _ ih => exact ih

theorem Lag.last (p : Lag i x j y) : Stamp 3 1 0 j y := p.tag.last p.track

theorem Lag.cut {b : Nat} (p : Lag i x j y) (lo : i≤b) (hi : b<j) :
    ∃ z, Lag i x b z ∧ Lag b z j y ∧ (b%10=2 → z<b) := by
  induction p with
  | start => omega
  | @step t v w past lag le e ih =>
    by_cases eq : b=t
    · subst b;exact ⟨v,past,.step (.start past.last) lag le e,lag⟩
    obtain ⟨z,l,r,a⟩ := ih (by omega)
    exact ⟨z,l,.step r lag le e,a⟩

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
private theorem strip {m B i x j y : Nat} (align : 10^m ∣ B) (ten : 10 ∣ B)
    (room : B≤9*10^m) (start : B≤i) (small : x≤B+9*m+40)
    (path : Lag i x j y) (stop : j≤B+10^m) (top : B≤y) :
    ∃ a b, b≤9*m+40 ∧ Lag a b (j-B) (y-B) := by
  induction path with
  | start tag =>
    exact ⟨_,_,by omega,.start (removeStamp ten start top tag)⟩
  | @step t v w past lag le update ih =>
    have time : B≤t := Nat.le_trans start past.track.time
    by_cases low : v<B
    · have bound : D.s v≤9*(m+1) :=
        D.lowDigits (m+1) v (by change v<10^(m+1);rw [Nat.pow_succ];omega)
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

theorem lastTenth {m i x y : Nat} (big : 4≤m) (low : x≤9*(m+2)+40)
    (path : Lag i x (10^(m+1)) y)
    (ih : ∀ {a b z}, b≤9*m+40 → Lag a b (10^m) z → 4*z≤10^m) :
    4*y≤37*10^m := by
  let B := 9*10^m
  have size : 10000≤10^m := D.pow_mono big
  have align : 10^m ∣ B := Nat.dvd_mul_left _ _
  have ten : 10 ∣ B := Nat.dvd_trans (Nat.pow_dvd_pow 10 (by omega : 1≤m)) align
  have eq : 10^(m+1)=B+10^m := by unfold B;rw [Nat.pow_succ];omega
  rw [eq] at path
  by_cases early : y<B
  · unfold B at early;omega
  have segment : ∃ t v, B≤t ∧ v≤B+9*m+40 ∧ Lag t v (B+10^m) y := by
    by_cases late : B+2≤i
    · exact ⟨i,x,by omega,by unfold B;omega,path⟩
    obtain ⟨z,l,r,h⟩ := path.cut (by omega : i≤B+2) (by omega)
    have below : z<B := by
      have lag := h (by omega)
      have label := l.last.2
      rw [if_pos (by omega : (B+2)%2=0)] at label
      unfold phase at label;omega
    exact ⟨B+2,z,by omega,by omega,r⟩
  obtain ⟨t,v,time,small,q⟩ := segment
  obtain ⟨a,b,h,r⟩ := strip align ten (Nat.le_refl _) time small q (Nat.le_refl _) (by omega)
  rw [Nat.add_sub_cancel_left] at r
  have := ih h r
  unfold B at *;omega

end Classification.Decimal.PairCycle
