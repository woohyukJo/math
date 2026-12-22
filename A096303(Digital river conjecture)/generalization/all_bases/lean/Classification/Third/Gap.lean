import Classification.Third.Length
import Classification.Third.Floor
import Classification.Third.Small

namespace Classification.Octal.Third
open Ascend Envelope
variable {m p c i x j y b r B : Nat}

theorem short (hc : c≤4) (lim : B≤8^(m+2)) (low : 2*x+8^m≤2*B)
    (path : Track c 0 i x j y) (time : j≤i+8^(2*p+10))
    (room : 2*(7*(m+2)+4)*8^(2*p+10)<8^m) : y<B := by
  suffices g : y≤x+(7*(m+2)+4)*(j-i) by
    have : 0<8^(2*p+10) := O.pow_pos _
    have := Nat.mul_le_mul_left (2*(7*(m+2)+4)) (by omega : j-i≤8^(2*p+10))
    simp only [Nat.mul_assoc 2] at this room
    omega
  induction path with
  | start => omega
  | @step t v w a step ph ih =>
    have bound := ih (by omega)
    have := a.time
    have small : v<8^(m+2) := by
      have := Nat.mul_le_mul_left (2*(7*(m+2)+4)) (by omega : t-i≤8^(2*p+10))
      simp only [Nat.mul_assoc 2] at this room
      omega
    have : O.s v≤7*(m+2) := O.lowDigits _ _ small
    rw [show t+1-i=t-i+1 by omega,Nat.mul_succ]
    omega

theorem close (hm : 19≤m) (hp : 3≤p) (size : 7*(m+2)+4≤8^p)
    (room : 2*(7*(m+2)+4)*8^(2*p+10)<8^m) (shorter : 2*p+10<m)
    (hb : b≤4) (hr : r≤7) (hc : c≤4) (eq : c+b=1+r)
    (time : r*8^(m+2)+8^(m+1)≤i)
    (low : 2*x+8^m≤2*((b+1)*8^(m+1))) (tag : Tagged 1 c 0 i x)
    (path : Path c i x ((r+1)*8^(m+2)) y) :
    y≤(b+1)*8^(m+1)+8^p := by
  let J := r*8^(m+2)+8^(m+1)+8^(2*p+10)
  have pos : 0<8^m := O.pow_pos _
  by_cases late : J≤i
  · exact floor hm hp size shorter hb hr hc eq late (by omega) tag (fromPath path)
  have bound : 8^(2*p+10)≤8^(m+1) := O.pow_mono (by omega : 2*p+10≤m+1)
  have scale : 8^(m+2)=8*8^(m+1) := Nat.pow_succ'
  have fit : (b+1)*8^(m+1)≤8^(m+2) := by
    rw [scale];exact Nat.mul_le_mul_right _ (by omega)
  have stop : J≤(r+1)*8^(m+2) := by unfold J;rw [Nat.succ_mul r];omega
  obtain ⟨z,l,t⟩ := Timing.cutPath path (by omega : i≤J) stop
  have small := short hc fit low (fromPath l) (by unfold J;omega) room
  exact floor hm hp size shorter hb hr hc eq (Nat.le_refl _) (by omega) ((fromPath l).tagged tag) (fromPath t)

end Classification.Octal.Third
