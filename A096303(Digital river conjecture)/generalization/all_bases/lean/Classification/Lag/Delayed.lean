import Classification.OctalTimingLag

namespace Classification.Octal.Lag
open Timing Ascend Envelope

/-- Keep the time of the last entry above the pivot. This retains
    the lower clock cutoff when the path is translated. -/
private theorem laterExcess {B D H i x j y : Nat} (balance : O.s B=1)
    (inject : ∀ z<B, z+O.s z+3≤B+H) (late : D≤i) (small : x≤B+H)
    (tag : Tagged 2 3 0 i x) (p : Track 3 0 i x j y) (top : B≤y) :
    ∃ k z, D≤k ∧ z≤H ∧ Tagged 2 4 0 k z ∧ Track 4 0 k z j (y-B) := by
  have shift : 4+0=3+O.s B+0 := by omega
  induction p with
  | start =>
    unfold Tagged at tag
    rw [excessPhase shift top] at tag
    exact ⟨i,x-B,late,by omega,tag,.start⟩
  | @step t v w past step e ih =>
    by_cases before : v<B
    · have b := inject v before
      have := past.time
      have g := (Track.step past step e).tagged tag
      unfold Tagged at g
      rw [excessPhase shift top] at g
      exact ⟨t+1,w-B,by omega,by omega,g,.start⟩
    have low : B≤v := by omega
    obtain ⟨k,z,time,sz,h,r⟩ := ih low
    have b := O.subadd B (v-B)
    rw [Nat.add_sub_of_le low] at b
    rw [excessPhase shift top,excessPhase shift low] at e
    exact ⟨k,z,time,sz,h,.step r (by omega) e⟩

theorem delayed {n i x y : Nat} (hn : 100≤n) (small : x≤63*8^n)
    (tag : Tagged 2 3 0 i x) (p : Path 3 i x (7*8^(n+1)) y) (top : 64*8^n≤y) :
    ∃ k z, 8^(n/2+22)≤k ∧ z≤7*(n+2)+4 ∧ Tagged 2 4 0 k z ∧
      Track 4 0 k z (7*8^(n+1)) (y-64*8^n) := by
  let d := n/2+22
  have pivot : 64*8^n=8^(n+2) := by rw [Nat.pow_add];omega
  have balance : O.s (64*8^n)=1 := by rw [pivot];exact O.powSum _
  have inject (z : Nat) (lt : z<64*8^n) : z+O.s z+3≤64*8^n+(7*(n+2)+4) := by
    have : O.s z≤7*(n+2) := O.lowDigits (n+2) _ (by change z<8^(n+2);omega)
    omega
  have path := fromPath p
  by_cases late : 8^d≤i
  · exact laterExcess balance inject late (by omega) tag path top
  have sz : 8^d≤8^n := O.pow_mono (by unfold d;omega : d≤n)
  have big : 300*(n-d)+600<8^(n-d) := Reverse.growth O _ (by unfold d;omega)
  have step : 7*(n+2)+3<8^(n-d) := by unfold d at *;omega
  have budget := Nat.mul_lt_mul_of_pos_right step (show 0<8^d from O.pow_pos _)
  rw [← Nat.pow_add,Nat.sub_add_cancel (by unfold d;omega : d≤n)] at budget
  have h : Delay 2 3 0 (63*8^n) (8^(n+2)) (8^d) := basicDelay (by omega)
  obtain ⟨v,l,r⟩ := path.cutAt (by omega : i≤8^d) (by rw [Nat.pow_succ 8 n];omega)
  have bound := h (Nat.le_refl _) small tag l
  exact laterExcess balance inject (Nat.le_refl (8^d)) (by omega) (l.tagged tag) r top

end Classification.Octal.Lag
