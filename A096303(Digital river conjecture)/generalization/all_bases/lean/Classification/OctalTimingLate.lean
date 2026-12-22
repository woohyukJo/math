import Classification.OctalHighGap

namespace Classification.Octal.GateBound
open Clock Envelope

/-- In [Q+2R+8^(h-8),2Q) each eight-digit clock prefix has
    weight at least four: 1 from Q, 2 from 2R, and at least one more. -/
private theorem timingWeight {q : Nat}
    (lo : 8^7+2*8^6+1≤q) (hi : q<2*8^7) : 4≤O.s q := by
  have g : O.s q=O.s (q/8^6)+O.s (q%8^6) := O.splitDigit q 6
  have e : O.s (q/8^6)=O.s (q/8^6/8)+(q/8^6)%8 := O.s_div _
  rw [show q/8^6/8=1 by omega,show O.s 1=1 from O.small _ O.nontriv] at e
  by_cases low : q/8^6=10
  · have := O.s_pos (q%8^6) (by omega)
    omega
  omega

theorem timingLate {h u r i : Nat} {w : Int} (hh : 80≤h) (s : Scene h 2 3 u)
    (p : Clock.Run O h 5 u (2*8^(h-1)) r w) (rep : RepeatAt h 5 u i)
    (lo : 8^(h-1)+2*8^(h-2)+8^(h-8)≤i) (hi : i<2*8^(h-1)) :
    w≤((4*8^(h-3):Nat):Int) := by
  by_cases neg : w<0
  · omega
  have pow : 8*8^(h-1)=8^h := by rw [← Nat.pow_succ',show (h-1).succ=h by omega]
  have smallAt (n : Nat) (z : Int) (t : Run O h 5 u i n z)
      (ready : trial O h 5 i z<((8^h:Nat):Int)) : z≤((7*h+5:Nat):Int) :=
    Int.le_of_lt (RunOrder.afterRepeat s.setup (by omega) rep t ready).2
  obtain ⟨k,x,l,b,g,q⟩ := lastPortion s (Nat.le_refl _) smallAt p
    (by omega) (by omega) (by intro;omega)
  let m := (h-18)/2
  let L := 8^(h-8)
  let A := 8^7+2*8^6+1
  let n := 2*8^7-A-1
  have start : A*L=8^(h-1)+2*8^(h-2)+8^(h-8) := by
    unfold A L
    rw [Nat.add_mul,Nat.one_mul,Nat.add_mul,Nat.mul_assoc 2,
      ← Nat.pow_add,← Nat.pow_add,show 7+(h-8)=h-1 by omega,show 6+(h-8)=h-2 by omega]
  have span : A*L+(n+1)*L=2*8^(h-1) := by
    rw [← Nat.add_mul,show A+(n+1)=2*8^7 by unfold n A;omega]
    unfold L
    rw [Nat.mul_assoc,← Nat.pow_add,show 7+(h-8)=h-1 by omega]
  obtain ⟨hm,len,base,small,_⟩ := size h (by omega)
  have blocks (t : Nat) (ht : t≤n) :
      Block 2 5 0 (A*L+t*L) L (0+t*0) (8^m) (2*8^(m+4)) (8^m) := by
    rw [← Nat.add_mul,Nat.mul_zero,Nat.zero_add]
    have cost := timingWeight (show 8^7+2*8^6+1≤A+t by unfold A;omega)
      (by unfold n A at *;omega)
    apply translate (n:=h-8) (c':=1) (d':=O.s (A+t)-4)
      _ _ (longFloor (a:=2) (.inr rfl) hm len _)
    · rw [O.s_zero];omega
    intro;omega
  have tail := concat (R:=0) (by omega) blocks
  rw [Nat.mul_zero,Nat.zero_add,Nat.zero_add] at tail
  have result := (tail (by omega) (Nat.le_of_eq span.symm) (by unfold m;omega) g (fromPath q)).1
  have : 8^(h/2)≤8^(h-3) := O.pow_mono (by omega : h/2≤h-3)
  unfold m at result
  omega

end Classification.Octal.GateBound
