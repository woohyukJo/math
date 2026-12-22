import Classification.OctalFourth

namespace Classification.Octal.GateBound

/-- A left input forces a repeat before Q. After that repeat, or
    from a right input, the uninterrupted final portion falls within
    the coefficient-three delay estimate. -/
theorem threeQuiet {h u : Nat} (s : Scene h 1 2 u) (hh : 74≤h)
    (input : u≤3*8^(h-1)+14*h ∨ 8^h≤u+8^(h/2))
    (hold : HoldOff 1 3 (5*8^(h-3)+8^(h-17)) (8^h) (late h 2)) :
    Quiet h 1 u := by
  intro j low high hit
  have time : j<8^h := by
    have q : 8^h=8*8^(h-1) := by rw [← Nat.pow_succ',show (h-1).succ=h by omega]
    have stop : late h 2=2*8^(h-1)+8^(h-8) := by
      rw [late,Nat.succ_mul,Nat.mul_assoc,← Nat.pow_add,show 7+(h-8)=h-1 by omega]
    have : 8^(h-8)≤8^(h-1) := O.pow_mono (by omega : h-8≤h-1)
    omega
  have g : 300*(h/2)+600<8^(h/2) := Reverse.growth O _ (by omega)
  have wide : 7*h+5≤8^(h/2) := by omega
  have right : 8^(h/2)≤5*8^(h-3)+8^(h-17) := by
    have : 8^(h/2)≤8^(h-17) := O.pow_mono (by omega : h/2≤h-17)
    have : 0<8^(h-3) := O.pow_pos _
    omega
  obtain ⟨r,w,p,top⟩ := hit
  rcases input with left|near
  · obtain ⟨i,early,rep⟩ := Front.large (by omega) s.setup left
    obtain ⟨k,x,y,_,small,big,tag,path⟩ := portion s rep (by omega : i<j) time p top
    have := hold (Nat.le_trans small (Nat.le_trans wide right)) tag path high
    omega
  obtain ⟨k,x,y,small,big,tag,path⟩ := initialPortion s near wide time p top
  have := hold (Nat.le_trans small right) tag path high
  omega

end Classification.Octal.GateBound
