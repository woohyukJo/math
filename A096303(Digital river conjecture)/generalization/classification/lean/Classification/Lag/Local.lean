import Classification.Lag.Power

namespace Classification.Octal.Lag
open Envelope

/-- The larger entry allowance is available only at clock zero.
    Every later crossing under the translated clock starts below 64. -/
private theorem lastEntry {Y d H i j x y : Nat} (lim : Y<4096)
    (lo : 64≤H) (entry : x≤4096*Y+64 ∨ i=0 ∧ x≤4096*Y+H)
    (tag : Tagged 2 3 d i x) (path : Track 3 d i x j y) (top : 4096*Y≤y) :
    ∃ k z, (z≤64 ∨ k=0 ∧ z≤H) ∧ Tagged 2 (3+O.s Y) d k z ∧
      Track (3+O.s Y) d k z j (y-4096*Y) := by
  have digits : O.s (4096*Y)=O.s Y := by
    have e : O.s (Y*4096+0)=O.s Y+O.s 0 := O.prefixSum Y 4 _ (O.pow_pos _)
    rw [Nat.mul_comm]
    simpa only [Nat.add_zero,O.s_zero] using e
  have balance : (3+O.s Y)+d=3+O.s (4096*Y)+d := by rw [digits]
  induction path with
  | start =>
    have allowance : x≤4096*Y+H := by omega
    unfold Tagged at tag
    rw [excessPhase balance top] at tag
    exact ⟨i,x-4096*Y,by omega,tag,.start⟩
  | @step t v w past step e ih =>
    by_cases below : v<4096*Y
    · have : O.s v≤56 := O.lowDigits 8 _ (by change v<8^8;omega)
      have g := (Track.step past step e).tagged tag
      unfold Tagged at g
      rw [excessPhase balance top] at g
      exact ⟨t+1,w-4096*Y,.inl (by omega),g,.start⟩
    have bound : 4096*Y≤v := by omega
    obtain ⟨k,z,hz,h,r⟩ := ih bound
    have b := O.subadd (4096*Y) (v-4096*Y)
    rw [Nat.add_sub_of_le bound,digits] at b
    rw [excessPhase balance top,excessPhase balance bound] at e
    exact ⟨k,z,hz,h,.step r (by omega) e⟩

theorem localWord {Y t H W i j x y : Nat} (lim : Y<4096) (lo : 64≤H) (wl : 64≤W)
    (useWord : ∀ ⦃a b v w⦄, b≤64 → (v≤64 ∨ a=0 ∧ v≤H) →
      Tagged 2 (3+O.s Y) (O.s t) a v → Track (3+O.s Y) (O.s t) a v b w →
      w≤4095 ∧ (b=64 → w≤W))
    (beginAt : t*64≤i) (endAt : j=t*64+64)
    (entry : x≤4096*Y+64 ∨ i=t*64 ∧ x≤4096*Y+H)
    (tag : Tagged 2 3 0 i x) (path : Track 3 0 i x j y) :
    y≤4096*Y+W := by
  by_cases low : y≤4096*Y+64
  · omega
  have p : Track 3 0 (t*8^2+(i-t*64)) x (t*8^2+64) y := by
    rw [show (8:Nat)^2=64 by decide,Nat.add_sub_of_le beginAt,← endAt]
    exact path
  have ph : Tagged 2 3 (0+O.s t) (i-t*64) x := by
    unfold Tagged
    rw [← originPhase t 2 0 3,show (8:Nat)^2=64 by decide,Nat.add_sub_of_le beginAt]
    exact tag
  have r := removeClock p (by decide)
  rw [Nat.zero_add] at r ph
  have initial : x≤4096*Y+64 ∨ i-t*64=0 ∧ x≤4096*Y+H := by omega
  obtain ⟨k,z,hz,label,q⟩ := lastEntry lim lo initial ph r (by omega)
  have := (useWord (Nat.le_refl _) hz label q).2 rfl
  omega

end Classification.Octal.Lag
