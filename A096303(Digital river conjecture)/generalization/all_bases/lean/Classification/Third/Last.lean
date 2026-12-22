import Classification.Third.Start
import Classification.Third.Lag

namespace Classification.Octal.Third
open Ascend Envelope

/-- Only the last eighth of the clock is needed. An arbitrary height
    is allowed at its left endpoint. Later starts are small. -/
theorem lastWord {m i x y : Nat} (hm : 64≤m) (lo : 7*8^(m+2)≤i)
    (entry : 7*8^(m+2)<i → x≤7*(m+4)+5)
    (tag : Tagged 1 4 0 i x) (path : Path 4 i x (8^(m+3)) y)
    (avoid : ∀ t v, t≤8^(m+3) → Path 4 i x t v → v<8^(m+2)) :
    y≤5*8^(m+1)+8^(m-13) := by
  obtain ⟨p,hp,size,room,short,_,scale⟩ := length (by omega : 19≤m)
  have tiny : 8^p≤8^(m-13) := O.pow_mono (scale hm)
  have a : 8^(m+1)=8*8^m := Nat.pow_succ'
  have b : 8^(m+2)=8*8^(m+1) := Nat.pow_succ'
  have c : 8^(m+3)=8*8^(m+2) := Nat.pow_succ'
  have big : 300*m+600<8^m := Reverse.growth O _ (by omega)
  let J := 7*8^(m+2)+8^(m+1)
  have last {t z : Nat} (time : J≤t) (gap : 2*z+8^m≤2*(5*8^(m+1)))
      (lab : Tagged 1 4 0 t z) (q : Path 4 t z (8^(m+3)) y) :
      y≤5*8^(m+1)+8^(m-13) := by
    rw [c] at q
    have f : y≤5*8^(m+1)+8^p := close (r:=7) (b:=4) (by omega : 19≤m) hp size room short
      (by decide) (by decide) (by decide : 4≤4) (by decide) time gap lab q
    omega
  by_cases late : J≤i
  · have := entry (by unfold J at late;omega)
    exact last late (by omega) tag path
  obtain ⟨v,l,t⟩ := Timing.cutPath path (by omega : i≤J) (by unfold J;omega)
  obtain ⟨k,e,ph,past,guard⟩ := earlyWord (b:=4) (r:=7) (m:=m+1)
    (by omega) (by decide) (by decide) (by decide) lo tag l
    (fun j z lim => avoid j z (by omega))
  have bound : 4*8^(m+1)<4*8^(m+1)+k → x≤4*8^(m+1)+(7*(m+1)+26) := by
    intro h
    have := entry (by omega)
    omega
  have g := offset (by omega : 2≤m+1) (by decide : 4≤7) rfl
    bound (by omega) (large (by omega)) ph guard past
  exact last (Nat.le_refl _) (by omega) ((fromPath l).tagged tag) t

end Classification.Octal.Third
