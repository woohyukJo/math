import Classification.OctalFifthSteps
namespace Classification.Octal.Fifth
open Envelope GateBound
variable {h : Nat}

def entry (h : Nat) := 4*8^(h-3)+8^(h-17)

theorem init (hh : 80≤h) : entry h≤8^(h-2) := by
  have : 8^(h-17)≤8^(h-3) := O.pow_mono (by omega : h-17≤h-3)
  rw [entry,show 8^(h-2)=8*8^(h-3) by
    rw [← Nat.pow_succ',show (h-3).succ=h-2 by omega]]
  omega

theorem throughR (data : Quartic.DataOK) (hh : 80≤h) :
    Short (entry h) (8^(h-2)+(7*8^(h-3)+8^(h-3-17))) (8^(h-2)) := by
  have g : Delay 2 3 0 (entry h) (8^(h-2)) (2*8^(h-4)+8^(h-8)) := Quartic.smallDelay data hh
  have first : Bound 2 3 0 (8^(h-2-1)) (entry h)
      (8^(h-2)+8^(h-2-20)) (8^(h-2)+8^(h-2-20)) := by
    apply shortPeak (by omega) (init hh)
    rw [Nat.succ_mul (2*8^4),Nat.mul_assoc 2,← Nat.pow_add,
      show 4+(h-2-6)=h-4 by omega,show h-2-6=h-8 by omega]
    exact g
  rw [show h-2-1=h-3 by omega] at first
  have b : 8^(h-2-20)≤8^(h-3-17) := O.pow_mono (by omega : h-2-20≤h-3-17)
  have f : Short (entry h) (8^(h-2)+8^(h-3-17)) (8^(h-3)) := by
    intro i j x y lim small tag p
    have := (first lim small tag p).1
    omega
  have big : 300*(h-3-17)+600<8^(h-3-17) := Reverse.growth O _ (by omega)
  have e := extend f (by have := init hh;omega) (by omega)
    (Nat.le_refl (7*8^(h-3)))
    (toShort (Grid.seven (.inr rfl) (by omega : 72≤h-3))) (by omega)
  rw [show 8^(h-3)+7*8^(h-3)=8^(h-2) by
    rw [show 8^(h-2)=8*8^(h-3) by rw [← Nat.pow_succ',show (h-3).succ=h-2 by omega]]
    omega] at e
  exact e

theorem throughQ (data : Quartic.DataOK) (hh : 80≤h) :
    Bound 2 3 0 (8^(h-1)) (entry h)
      (8^(h-1)+8^(h-1-20)) (8^(h-1)+8^(h-1-20)) := by
  let R := 8^(h-2)
  have pow : 8^(h-1)=8*R := by unfold R;rw [← Nat.pow_succ',show (h-2).succ=h-1 by omega]
  have pos : 0<R := O.pow_pos _
  have low : 8^(h-17)≤R := O.pow_mono (by omega : h-17≤h-2)
  apply nextPeak (by omega) (by have := init hh;unfold R at *;omega)
  let B := 7*8^(h-3)+8^(h-1-17)
  have sz : 8^(h-3)=8^(h-1-2) := by rw [show h-1-2=h-3 by omega]
  have near : B<7*R := by
    have sub : 8^(h-1-17)≤8^(h-3) := O.pow_mono (by omega : h-1-17≤h-3)
    have e : R=8*8^(h-3) := by unfold R;rw [← Nat.pow_succ',show (h-3).succ=h-2 by omega]
    unfold B;omega
  have t : Short (entry h) (8^(h-2)+B) (8^(h-2)) := by
    intro i j x y lim small tag p
    have := throughR data hh lim small tag p
    have : 8^(h-3-17)≤8^(h-1-17) := O.pow_mono (by omega : h-3-17≤h-1-17)
    unfold B;omega
  have extra : 8^(h-1-5)≤R := O.pow_mono (by omega : h-1-5≤h-2)
  have short : Short B (7*R-1) (R+8^(h-1-5)) := by
    intro i j x y lim small tag path
    have g := Grid.shortEntry (a:=2) (.inr rfl) (by omega : 72≤h-1)
      (i:=i) (j:=j) (x:=x) (y:=y)
    unfold B at small
    rw [sz] at small
    have hi : y<7*R := g lim small tag path
    omega
  have big : 300*(h-1-17)+600<8^(h-1-17) := Reverse.growth O _ (by omega)
  have d := extend t (by have := init hh;omega) (by unfold B;omega)
    (show R+8^(h-1-5)≤7*8^(h-2) by change _≤7*R;omega)
    short (by omega)
  intro i j x y time small tag path
  have cut : (2*8^4+1)*8^(h-1-5)=8^(h-2)+(R+8^(h-1-5)) := by
    rw [Nat.succ_mul (2*8^4),Nat.mul_assoc 2,← Nat.pow_add,
        show 4+(h-1-5)=h-2 by omega]
    unfold R;omega
  rw [cut] at time
  have g : y≤R+(7*R-1) := d time small tag path
  omega

theorem lowBranch (data : Quartic.DataOK) (hh : 80≤h) : SmallFive h := by
  have big : 300*(h-1-17)+600<8^(h-1-17) := Reverse.growth O _ (by omega)
  have f : Short (entry h) (8^(h-1)+8^(h-1-17)) (8^(h-1)) := by
    intro i j x y time small tag p
    have := (throughQ data hh time small tag p).1
    have : 8^(h-1-20)≤8^(h-1-17) := O.pow_mono (by omega : h-1-20≤h-1-17)
    omega
  have cap : entry h≤8^(h-1) := Nat.le_trans (init hh) (O.pow_mono (by omega : h-2≤h-1))
  have g := extend f (by omega) (by omega) (show 5*8^(h-1)≤7*8^(h-1) by omega)
    (toShort (five (.inr rfl) (by omega : 72≤h-1))) (by omega)
  intro i j x y time small tag p
  have ht : j≤8^(h-1)+5*8^(h-1) := by omega
  have b := g ht small tag p
  have : 8^(h-1-17)<8^(h-2) := O.powStrict (by omega : h-1-17<h-2)
  omega

end Classification.Octal.Fifth
