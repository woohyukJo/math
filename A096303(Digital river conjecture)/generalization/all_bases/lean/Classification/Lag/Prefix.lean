import Classification.OctalTimingLag

namespace Classification.Octal.Lag
open Timing Ascend Envelope

variable {n C i x j y k z : Nat}

/-- Both the clock and the position gain the same digit sum when
    the origins C and 8C are restored. -/
private theorem translation (eq : C=7*8^n) (time : j<8^n) (low : z<8*8^n) :
    O.s (C+j)=O.s C+O.s j ∧ O.s (8*C+z)=O.s C+O.s z := by
  have div : 8^n ∣ C := by rw [eq];exact Nat.dvd_mul_left _ _
  have scaled : 8^(n+1) ∣ 8*C := by rw [Nat.pow_succ'];exact Nat.mul_dvd_mul_left 8 div
  have h := Speed.prefixDigits scaled (show z<8^(n+1) by rw [Nat.pow_succ'];exact low)
  rw [Speed.octShift] at h
  exact ⟨Speed.prefixDigits div time,h⟩

/-- Lift every local prefix up to the terminal clock. The avoidance
    test at the original endpoint keeps each translated input in range. -/
private theorem lift (eq : C=7*8^n) (hn : 100≤n)
    (avoid : Avoid (8*8^n) i x) (hit : Path 4 i x (C+k) (8*C+z))
    (p : Path 4 k z j y) (stop : j≤8^n) :
    Path 4 i x (C+j) (8*C+y) := by
  have div : 64 ∣ 8*8^n :=
    Nat.dvd_mul_left_of_dvd (Nat.pow_dvd_pow 8 (by omega : 2≤n)) 8
  induction p with
  | refl => exact hit
  | @step t v w a b e rest ih =>
    have := rest.order
    have cap := avoid _ div (Nat.le_refl _) _ _ (by omega) (by omega) hit
    obtain ⟨clock,pos⟩ := translation eq (by omega : t<8^n) (by omega : v<8*8^n)
    have step : 8*C+w+O.s (C+t)=8*C+v+O.s (8*C+v)+4 := by omega
    exact ih (hit.trans (.step step (.refl _ _))) stop

private theorem localAvoid (eq : C=7*8^n) (hn : 100≤n)
    (avoid : Avoid (8*8^n) i x) (hit : Path 4 i x (C+k) (8*C+z)) :
    Avoid (8^n) k z := by
  have div : 64 ∣ C := by
    rw [eq];exact Nat.dvd_mul_left_of_dvd (Nat.pow_dvd_pow 8 (by omega : 2≤n)) 7
  intro B bd high t v lim time p
  have q := lift eq hn avoid hit p lim
  have := avoid _ (Nat.dvd_add div bd) (by omega) _ _ (by omega) (by omega) q
  omega

/-- Read off the final uninterrupted segment above 8C. Its first
    local value comes from a crossing in the last clock word. -/
private theorem finalPortion (eq : C=7*8^n) (hn : 100≤n)
    (small : x<8*C) (avoid : Avoid (8*8^n) i x)
    (p : Path 4 i x j y) (lo : C≤j) (stop : j≤8*8^n) (high : 8*C≤y) :
    ∃ k z, z≤7*n+19 ∧ Path 4 i x (C+k) (8*C+z) ∧ Path 4 k z (j-C) (y-8*C) := by
  have div : 64 ∣ C := by
    rw [eq];exact Nat.dvd_mul_left_of_dvd (Nat.pow_dvd_pow 8 (by omega : 2≤n)) 7
  have full : 64 ∣ 8*8^n :=
    Nat.dvd_mul_left_of_dvd (Nat.pow_dvd_pow 8 (by omega : 2≤n)) 8
  induction j generalizing y with
  | zero => have : 0<8^n := O.pow_pos _;omega
  | succ j ih =>
    have early : C≤j := by
      by_cases h : j<C
      · have := avoid _ div (by omega) _ _ stop (by omega) p;omega
      omega
    have lt := p.strict (by omega)
    obtain ⟨v,_,last,path⟩ := p.read
    obtain ⟨prev,step⟩ := path j (by omega) (by omega)
    rw [last] at step
    by_cases prior : 8*C≤v j
    · obtain ⟨k,z,hz,hit,q⟩ := ih prev early (by omega) prior
      have cap := avoid _ full (Nat.le_refl _) _ _ (by omega) (by omega) prev
      obtain ⟨clock,pos⟩ := translation eq (by omega : j-C<8^n) (by omega : v j-8*C<8*8^n)
      rw [Nat.add_sub_of_le early] at clock
      rw [Nat.add_sub_of_le prior] at pos
      rw [show j+1-C=j-C+1 by omega]
      refine ⟨k,z,hz,hit,q.trans (.step ?_ (.refl _ _))⟩
      omega
    have cost : O.s (v j)≤7*(n+2) :=
      O.lowDigits (n+2) _ (by change v j<8^(n+2);rw [Nat.pow_add];omega)
    refine ⟨j+1-C,y-8*C,by omega,?_,.refl _ _⟩
    rw [Nat.add_sub_of_le lo,Nat.add_sub_of_le high]
    exact p

theorem prefixBound {n i x y : Nat} (hn : 100≤n) (lag : Timing.Lag n)
    (small : x≤7*(n+2)+19) (tag : Tagged 2 4 0 i x)
    (p : Path 4 i x (8*8^n) y) (avoid : Timing.Avoid (8*8^n) i x) :
    y≤63*8^n := by
  let C := 7*8^n
  have g : 16*n+16<8^n := O.linearGrowth n (by omega)
  by_cases high : 8*C≤y
  · obtain ⟨k,z,hz,hit,q⟩ :=
      finalPortion (C:=C) rfl hn (by unfold C;omega) avoid p (by unfold C;omega) (Nat.le_refl _) high
    have phaseTag := (fromPath hit).tagged tag
    unfold Tagged at phaseTag
    rw [Fast.alignPhase] at phaseTag
    rw [show 8*8^n-C=8^n by unfold C;omega] at q
    have := lag k z _ hz phaseTag q (localAvoid rfl hn avoid hit)
    unfold C at *;omega
  unfold C at *;omega

end Classification.Octal.Lag
