import Classification.OctalTimingHold

namespace Classification.Octal.Timing
open Ascend Envelope

/-- Exact paths with the same start agree through the shorter time. -/
theorem suffix {c i x j y k z : Nat} (p : Path c i x j y)
    (q : Path c i x k z) (order : j≤k) : Path c j y k z := by
  induction p with
  | refl => exact q
  | step e tail ih =>
    have := tail.order
    cases q with
    | refl => omega
    | step eq rest =>
      rw [Nat.add_right_cancel (e.trans eq.symm)] at ih
      exact ih rest order

/-- Two additional steps cannot bridge a deficit of 8*8^m. -/
private theorem nearEnd {m i x j y : Nat} (hm : 70≤m)
    (time : j≤i+2) (top : 8*(7*8^m)≤y) (p : Path 4 i x j y) :
    6*(8*8^m)≤x := by
  have big : 300*m+600<8^m := Reverse.growth O m (by omega)
  have scale : 8^(m+2)=64*8^m := by rw [Nat.pow_add];omega
  have digit (z : Nat) (small : z<64*8^m) : O.s z≤7*(m+2) :=
    O.lowDigits (m+2) _ (by change z<8^(m+2);omega)
  by_cases done : 6*(8*8^m)≤x
  · exact done
  cases p with
  | refl => omega
  | @step i x v j y eq tail =>
    have dx := digit x (by omega)
    have dv := digit v (by omega)
    cases tail with
    | refl => omega
    | step e rest =>
      have := rest.order
      have s := (fromPath rest).same (by omega)
      omega

/-- At clock 7R the path is already at least 48R. An early hit of
    56R uses retention after shifting the clock by R. A later hit
    uses the two-step bound. -/
theorem fastEnd {m C i x y : Nat} (hm : 70≤m) (dvd : 64 ∣ C) (limit : C≤7*8^m)
    (time : i≤C+2) (high : 8*C≤x) (tag : Tagged 2 4 0 i x)
    (path : Path 4 i x (7*8^m) y) : 6*(8*8^m)≤y := by
  have div : 64 ∣ 7*8^m := Nat.dvd_mul_left_of_dvd (Nat.pow_dvd_pow 8 (by omega : 2≤m)) 7
  obtain ⟨j,z,lim,top,hit⟩ := Fast.attain (.inr rfl) div dvd limit time high tag
  change j≤7*8^m+2 at lim
  by_cases early : j≤7*8^m
  · have e : 8^(m+1)=8*8^m := Nat.pow_succ'
    obtain ⟨w,b,ret⟩ := hold (p:=1) (q:=7) (m:=m+1) (by omega) (.inr ⟨rfl,rfl⟩)
      (by rw [e];omega : 8^m+j≤1*8^(m+1))
      (by rw [e];omega) (by rw [e];omega : 7*8^(m+1)≤z)
    rw [e,Nat.one_mul] at ret
    have q := GateBound.shiftExact (m:=m) (c:=4) (by omega) (Nat.le_refl _) ret
    rw [Nat.add_sub_cancel_left,show 8*8^m-8^m=7*8^m by omega] at q
    have s := (fromPath (suffix path (hit.trans q) (Nat.le_refl _))).same rfl
    rw [e] at b
    omega
  exact nearEnd hm lim top (suffix path hit (by omega))

end Classification.Octal.Timing
