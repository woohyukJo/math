import Classification.Quartic.Small
import Classification.OctalTruncatedPeak
import Classification.OctalShortEntry
import Classification.OctalFiveOutput

namespace Classification.Octal.Fifth
open Envelope GateBound

variable {h i x j y H B U m k : Nat}

def Short (H B U : Nat) :=
  ∀ ⦃i j x y⦄, j≤U → x≤H → Tagged 2 3 0 i x → Track 3 0 i x j y → y≤B

theorem toShort {W : Nat} (g : Bound 2 3 0 U H B W) : Short H B U :=
  fun _ _ _ _ time low tag path => (g time low tag path).1

/-- Comparing an excess after the clock and position have each lost
    a single digit of weight one. -/
theorem extend (first : Short H (8^k+B) (8^m))
    (init : H≤8^k+B) (cost : 7*k+2≤B)
    (time : U≤7*8^m) (later : Short B j U) (room : B≤j) :
    Short H (8^k+j) (8^m+U) := by
  intro i t x y stop low tag path
  have after (s z : Nat) (lo : 8^m≤s) (start : z≤8^k+B) (ph : Tagged 2 3 0 s z)
      (p : Track 3 0 s z t y) : y≤8^k+j := by
    by_cases top : 8^k≤y
    · obtain ⟨label,q⟩ := shiftOne (m:=m) lo (by omega) ph p
      have e : 3+0=2+O.s (8^k)+0 := by rw [show O.s (8^k)=1 from O.powSum _]
      have entry (w : Nat) (hw : w<8^k) : w+O.s w+2≤8^k+B+0 := by
        have : O.s w≤7*k := O.lowDigits k w hw
        omega
      obtain ⟨_,_,small,b,r⟩ := excess e entry start label q top
      have := later (by omega) small b r
      omega
    omega
  by_cases early : t≤8^m
  · have := first early low tag path
    omega
  by_cases late : 8^m≤i
  · exact after i x late (Nat.le_trans low init) tag path
  obtain ⟨z,l,r⟩ := path.cutAt (by omega : i≤8^m) (by omega)
  exact after (8^m) z (Nat.le_refl _) (first (Nat.le_refl _) low tag l) (l.tagged tag) r

theorem five (ha : a=1 ∨ a=2) (hh : 72≤h) :
    Bound a (a+1) 0 (5*8^h) (8^(h-17)) (5*8^h+8^(h-17)) (5*8^h+8^(h-17)) := by
  have floor : 7*(h+1)+3≤8^(h-17) := by
    have g : 300*(h-17)+600<8^(h-17) := Reverse.growth O _ (by omega)
    omega
  have blocks (t : Nat) (ht : t≤4) :
      Block a (a+1) 0 (0+t*8^h) (8^h) (0+t*8^h) (8^(h-17))
        (8^h+8^(h-17)) (8^h+8^(h-17)) := by
    rw [Nat.zero_add]
    apply translate (c':=a+1) (d':=0) _ _ (Grid.onePower ha hh)
    · have eq : O.s (t*8^h+0)=O.s t+O.s 0 := O.prefixSum _ _ _ (O.pow_pos _)
      rw [Nat.add_zero,O.s_zero,Nat.add_zero] at eq
      rw [eq];omega
    intro z hz
    have g := Nat.mul_le_mul_right (8^h) ht
    have high : z<8^(h+1) := by rw [Nat.pow_succ];omega
    have : O.s z≤7*(h+1) := O.lowDigits _ _ high
    omega
  have c := concat (R:=8^h) (by omega) blocks
  intro i j x y time low tag path
  have b := c (Nat.zero_le _) (by omega) (by omega) tag path
  exact ⟨by omega,fun _ => by omega⟩

end Classification.Octal.Fifth
