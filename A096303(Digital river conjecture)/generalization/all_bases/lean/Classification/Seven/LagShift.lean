import Classification.Seven.Delay

namespace Classification.Seven

/-- The strict inequality is required at every input, with no
    condition on the final output. -/
inductive Lag : Nat → Nat → Nat → Nat → Prop
  | start {i x} (tag : Tagged 1 0 i x) : Lag i x i x
  | step {i x j y z} (past : Lag i x j y) (lag : y<j)
      (le : z+R.s j≤y+R.s y+1) (update : phase 1 0 (j+1) z=2*phase 1 0 j y%6) :
      Lag i x (j+1) z

variable {i x j y : Nat}

theorem Lag.track (p : Lag i x j y) : Track 1 0 i x j y := by
  induction p with
  | start => exact .start
  | step _ _ le e ih => exact .step ih le e

theorem Lag.tag (p : Lag i x j y) : Tagged 1 0 i x := by
  induction p with
  | start t => exact t
  | step _ _ _ _ ih => exact ih

theorem Lag.last (p : Lag i x j y) : Tagged 1 0 j y := p.track.tagged p.tag

theorem Lag.cut {b : Nat} (p : Lag i x j y) (lo : i≤b) (hi : b<j) :
    ∃ z, Lag i x b z ∧ Lag b z j y ∧ z<b := by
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

private theorem removeTag {B j y : Nat} (time : B≤j) (top : B≤y)
    (tag : Tagged 1 0 j y) : Tagged 1 0 (j-B) (y-B) := by
  unfold Tagged at tag ⊢
  rw [removePhase time top] at tag
  exact tag

private theorem prefixCost {B t m : Nat} (align : 7^m ∣ B) (time : B≤t) (lt : t<B+7^m) :
    R.s t=R.s B+R.s (t-B) := by
  obtain ⟨q,h⟩ := align
  rw [Nat.mul_comm] at h
  have zero : R.s (q*7^m+0)=R.s q+R.s 0 := R.prefixSum _ m _ (R.pow_pos _)
  rw [Nat.add_zero,R.s_zero,Nat.add_zero,← h] at zero
  have e : R.s (q*7^m+(t-B))=R.s q+R.s (t-B) :=
    R.prefixSum _ m _ (by change t-B<7^m;omega)
  rw [← h,Nat.add_sub_of_le time,← zero] at e
  exact e

/-- Translate the last portion over B, keeping the strict lag.
    A fresh crossing from below has at most m+2 digits on its input. -/
theorem strip {m B i x j y : Nat} (align : 7^m ∣ B)
    (room : B≤49*7^m) (start : B≤i) (small : x≤B+6*m+24)
    (path : Lag i x j y) (stop : j≤B+7^m) (top : B≤y) :
    ∃ a b, b≤6*m+24 ∧ Lag a b (j-B) (y-B) := by
  induction path with
  | start tag =>
    exact ⟨_,_,by omega,.start (removeTag start top tag)⟩
  | @step t v w past lag le update ih =>
    have time : B≤t := Nat.le_trans start past.track.time
    by_cases low : v<B
    · have bound : R.s v≤6*(m+2) :=
        R.lowDigits (m+2) v (by change v<7^(m+2);rw [Nat.pow_add];omega)
      have tag := (Lag.step past lag le update).last
      exact ⟨_,_,by omega,.start (removeTag (by omega) top tag)⟩
    have above : B≤v := by omega
    obtain ⟨a,b,h,r⟩ := ih (by omega) above
    have digits := prefixCost align time (by omega)
    have bound := R.subadd B (v-B)
    rw [Nat.add_sub_of_le above] at bound
    rw [removePhase (by omega : B≤t+1) top,removePhase time above,
      show t+1-B=t-B+1 by omega] at update
    rw [show t+1-B=t-B+1 by omega]
    exact ⟨a,b,h,.step r (by omega) (by omega) update⟩

theorem lastSeventh {m i x y : Nat} (big : 4≤m) (low : x≤6*(m+2)+24)
    (path : Lag i x (7^(m+1)) y)
    (ih : ∀ {a b z}, b≤6*m+24 → Lag a b (7^m) z → 2*z≤7^m) :
    2*y≤13*7^m := by
  let B := 6*7^m
  have size : 300*m+600<7^m := by
    by_cases four : m=4
    · subst m;decide
    exact Reverse.growth R _ (by omega)
  have align : 7^m ∣ B := Nat.dvd_mul_left _ _
  have eq : 7^(m+1)=B+7^m := by unfold B;rw [Nat.pow_succ];omega
  rw [eq] at path
  by_cases early : y<B
  · unfold B at early;omega
  have segment : ∃ t v, B≤t ∧ v≤B+6*m+24 ∧ Lag t v (B+7^m) y := by
    by_cases late : B≤i
    · exact ⟨i,x,late,by unfold B;omega,path⟩
    obtain ⟨z,_,r,h⟩ := path.cut (by omega : i≤B) (by omega)
    exact ⟨B,z,Nat.le_refl _,by omega,r⟩
  obtain ⟨t,v,time,small,q⟩ := segment
  obtain ⟨a,b,h,r⟩ := strip align (by unfold B;omega) time small q
    (Nat.le_refl _) (by omega)
  rw [Nat.add_sub_cancel_left] at r
  have := ih h r
  unfold B at *;omega

end Classification.Seven
