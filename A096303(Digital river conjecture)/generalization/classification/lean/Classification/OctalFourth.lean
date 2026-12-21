import Classification.OctalAfterR
import Classification.OctalFast
import Classification.OctalFront

namespace Classification.Octal.GateBound
open Clock Envelope

variable {h u i r x M : Nat}

/-- A lower bound on elapsed time for reaching P from the indicated
    nonnegative entry range. Only exact comparisons are required. -/
def HoldOff (a c H P T : Nat) :=
  ∀ ⦃i j x y⦄, x≤H → Tagged a c 0 i x → Ascend.Path c i x j y → j≤T → y<P

theorem fromBand (s : Scene h 2 2 u) (hh : 74≤h)
    (wait : HoldOff 2 4 M (8^h) (8^(h-2))) (run : Run O h 4 u i r x)
    (small : x≤M) (time : i≤2) : Quiet h 2 u := by
  have tag := runTag s run (by omega)
  rw [Int.toNat_ofNat] at tag
  have div : 64 ∣ 8^(h-1) := Nat.pow_dvd_pow 8 (by omega : 2≤h-1)
  obtain ⟨j,y,lim,top,path⟩ := Fast.speed (a:=2) (.inr rfl) div time tag
  change j≤8^(h-1)+2 at lim
  have big : 64≤8^(h-1) := O.pow_mono (by omega : 2≤h-1)
  have pow : 8*8^(h-1)=8^h := by rw [← Nat.pow_succ',show (h-1).succ=h by omega]
  rw [pow] at top
  obtain ⟨k,z,t,b,p,rep⟩ := GateBound.truncate s run path (by omega) top
  have late : 8^(h-2)≤k := by
    by_cases early : k+1≤8^(h-2)
    · have := wait small tag p early;omega
    omega
  exact protectedByRepeat s hh late (by omega) rep

theorem fourth (s : Scene h 2 2 u) (hh : 74≤h)
    (wide : 7*h+5≤M) (wait : HoldOff 2 4 M (8^h) (8^(h-2)))
    (enter : 8*u≤9*(7*h) ∨ 8^h≤u+M) : Quiet h 2 u := by
  rcases enter with small|right
  · obtain ⟨i,t,rep⟩ := Front.small (by omega : 64≤h) (.inr rfl) s.setup small
    have : 64≤8^h := O.pow_mono (by omega : 2≤h)
    obtain ⟨r,x,lim,run⟩ := reset s rep (by omega)
    exact fromBand s hh wait run (by omega) (by omega)
  obtain ⟨i,x,time,size,p⟩ := GateBound.start s
  exact fromBand s hh wait p (by omega) time

def FourthInput (h u : Nat) :=
  8*u≤9*(7*h) ∨ 2*8^(h-1)≤u+8^(h-2)+8^(h-17)

def FourthDelay (h : Nat) :=
  HoldOff 2 4 (6*8^(h-1)+8^(h-2)+8^(h-17)) (8^h) (8^(h-2))

theorem fourthQuiet (s : Scene h 2 2 u) (hh : 74≤h)
    (wait : FourthDelay h) (input : FourthInput h u) : Quiet h 2 u := by
  have g : 300*(h-1)+600<8^(h-1) := Reverse.growth O _ (by omega)
  have pow : 8*8^(h-1)=8^h := by rw [← Nat.pow_succ',show (h-1).succ=h by omega]
  have : 0<8^(h-2) := O.pow_pos _
  have : 0<8^(h-17) := O.pow_pos _
  apply fourth s hh _ wait
  · unfold FourthInput at input;omega
  omega

end Classification.Octal.GateBound
