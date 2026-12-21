import Classification.Six.Highest

namespace Classification.Six.Fast

/-- The reverse bound must fit the available suffix and leave enough
    gain for two steps after the clock boundary. -/
def Controlled := ∀ m : Nat, 2≤m → ∃ V S, R.Rev (-9) (5*m-6) V false ∧
  V<6^(m+1) ∧ (∀ x≤V, R.s x≤S) ∧ V+2*S<2*(5*m)+15

theorem twoSteps {m c C B V S r : Nat}
    (db : 6^(m+1) ∣ B) (pos : 0<B) (post : R.s C+5*m+8≤R.s (B-1)+c)
    (size : V<6^(m+1)) (dig : ∀ x≤V, R.s x≤S) (gain : V+2*S<2*(5*m)+15)
    (le : r≤V) : ∃ j y, C<j ∧ j≤C+2 ∧ B≤y ∧ Path c C (B-1-r) j y := by
  have room := Nat.le_of_dvd pos db
  have := dig r le
  have := leftDigits db pos (by omega : r<6^(m+1))
  let z := B-1-r+R.s (B-1-r)+c-R.s C
  have e : z+R.s C=B-1-r+R.s (B-1-r)+c := by unfold z;omega
  by_cases done : B≤z
  · exact ⟨C+1,z,by omega,by omega,done,.step e (.refl _ _)⟩
  have := dig (B-1-z) (by omega)
  have split := leftDigits db pos (by omega : B-1-z<6^(m+1))
  rw [show B-1-(B-1-z)=z by omega] at split
  have clock := R.subadd C 1
  rw [R.small 1 R.nontriv] at clock
  let y := z+R.s z+c-R.s (C+1)
  exact ⟨C+2,y,by omega,by omega,by unfold y;omega,
    .step e (.step (by unfold y;omega) (.refl _ _))⟩

/-- Until the clock reaches C the deficit from B is bounded by the
    reverse comparison. At C the two-step estimate takes over. -/
theorem recover {m c C B i x : Nat} (ctl : Controlled) (hm : 2≤m)
    (dc : 6^m ∣ C) (db : 6^(m+1) ∣ B) (pos : 0<B)
    (pre : R.s (C-1)+9≤R.s (B-1)+c) (post : R.s C+5*m+8≤R.s (B-1)+c)
    (lt : i<C) (near : C≤i+6^m) (high : B≤x) (digits : R.s (C-1)+5≤R.s x+c+5*m) :
    ∃ j y, i<j ∧ j≤C+2 ∧ B≤y ∧ Path c i x j y := by
  obtain ⟨V,S,rev,size,dig,gain⟩ := ctl m hm
  obtain ⟨f,cap⟩ := rev (-9) (by decide)
  have room := Nat.le_of_dvd pos db
  have cp : 0<C := by omega
  have run : ∀ j t r, t+j=C → j≤6^m → r≤f j →
      ∃ k y, t<k ∧ k≤C+2 ∧ B≤y ∧ Path c t (B-1-r) k y := by
    intro j
    induction j with
    | zero =>
      intro t r time _ bound
      rw [Nat.add_zero] at time
      subst t
      exact twoSteps db pos post size dig gain (Nat.le_trans bound (cap 0).2.1)
    | succ j ih =>
      intro t r time small bound
      have := (cap (j+1)).2.1
      have := (cap j).2.1
      have step := (cap j).2.2 r bound (by intro h;cases h)
      unfold ZeroCycle.Short.Radix.F at step
      have := leftDigits db pos (by omega : r<6^(m+1))
      have clk := leftDigits dc cp small
      rw [show C-1-j=t by omega] at clk
      let y := B-1-r+R.s (B-1-r)+c-R.s t
      have e : y+R.s t=B-1-r+R.s (B-1-r)+c := by unfold y;omega
      by_cases done : B≤y
      · exact ⟨t+1,y,by omega,by omega,done,.step e (.refl _ _)⟩
      obtain ⟨k,z,prog,lim,top,path⟩ := ih (t+1) (B-1-y) (by omega) (by omega) (by omega)
      rw [show B-1-(B-1-y)=y by omega] at path
      exact ⟨k,z,by omega,lim,top,.step e path⟩
  let j := C-(i+1)
  have time : i+1+j=C := by unfold j;omega
  have small : j<6^m := by omega
  have := (cap j).1
  have := (cap j).2.1
  have clk := leftDigits dc cp small
  rw [show C-1-j=i by omega] at clk
  let y := x+R.s x+c-R.s i
  have e : y+R.s i=x+R.s x+c := by unfold y;omega
  by_cases done : B≤y
  · exact ⟨i+1,y,by omega,by omega,done,.step e (.refl _ _)⟩
  obtain ⟨k,z,prog,lim,top,path⟩ := run j (i+1) (B-1-y) time (by omega) (by omega)
  rw [show B-1-(B-1-y)=y by omega] at path
  exact ⟨k,z,by omega,lim,top,.step e path⟩

end Classification.Six.Fast
