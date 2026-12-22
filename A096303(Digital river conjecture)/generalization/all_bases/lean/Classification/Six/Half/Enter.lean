import Classification.Six.Half.Turn
import Classification.Six.Half.Recover

namespace Classification.Six.Half

variable {n b c d q i x t w : Nat}

/-- If the level was reached early, keep it until the prescribed
    clock and repair the deficit. A hit at most six steps late needs
    no repair. -/
theorem Hit.enter (p : Hit c i x t (q*6^n)) (hn : 2≤n)
    (g : test b c d q=true) (time : t≤d*6^n+6)
    (gap : w≤q) :
    Turn c i x (d*6^n) (w*6^n) 6 ((q-w)*6^n) := by
  obtain ⟨j,v,lim,high,path⟩ := p
  have go : ∃ k y, k≤6 ∧ q*6^n≤y ∧ Path c i x (d*6^n+k) y := by
    by_cases early : j≤d*6^n
    · have level := row hn g
      obtain ⟨y,low,r⟩ := hold level early high
      obtain ⟨k,z,h,top,s⟩ := recover level.lower level.gain low
      exact ⟨k,z,h,top,path.trans (r.trans s)⟩
    exact ⟨j-d*6^n,v,by omega,high,by rw [Nat.add_sub_of_le (by omega : d*6^n≤j)];exact path⟩
  obtain ⟨k,y,clock,hit,r⟩ := go
  have sub := Nat.mul_le_mul_right (6^n) gap
  exact ⟨k,y-w*6^n,clock,by rw [Nat.sub_mul];omega,by
    rw [Nat.add_sub_of_le (by omega : w*6^n≤y)];exact r⟩

end Classification.Six.Half
