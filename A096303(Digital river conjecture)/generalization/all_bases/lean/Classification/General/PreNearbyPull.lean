import Classification.General.PreNearbyShift

/-! Negligibility on intervals longer than the logarithm of their
endpoint is preserved by the inverse image of x ↦ x+s(x)+a.
No bound on the largest individual fiber is needed. -/
namespace Classification.General.PreNearby
open HeightRows

variable {b k r A T p : Nat} {bad : Nat → Prop} {a : Int}

def extra (b p : Nat) (a : Int) := (b-1)*p+2*a.natAbs+1

theorem cover_time (hc : 0 < k) (a : Int) {M : Nat}
    (size : (2*M+4*k*((b-1)+2*a.natAbs+1))*(p+1) < T) :
    M*(p+1+1) < T ∧ 4*k*extra b p a < T ∧ extra b p a < T := by
  rw [Nat.add_mul,Nat.mul_assoc 2,Nat.mul_assoc (4*k)] at size
  have first : M*(p+1+1) < T := by
    rw [Nat.mul_succ]
    have := Nat.le_mul_of_pos_right M (by omega : 0 < p+1)
    omega
  have wide : extra b p a ≤ ((b-1)+2*a.natAbs+1)*(p+1) := by
    rw [Nat.mul_succ,Nat.add_mul,Nat.add_mul]
    unfold extra
    omega
  have second := Nat.mul_le_mul_left (4*k) wide
  have le := Nat.le_mul_of_pos_left (extra b p a) (by omega : 0 < 4*k)
  omega

theorem cover_size {n m : Nat} (hb : 2 ≤ b)
    (size : n ≤ radius b (4*k) a*m+T/b^(4*k)+(b-1)*p+1)
    (cost : 8*k*radius b (4*k) a*m ≤ T+extra b p a)
    (room : 4*k*extra b p a < T) (small : extra b p a < T) : k*n ≤ T := by
  have use := Nat.mul_le_mul_left k size
  rw [Nat.mul_add,Nat.mul_add,Nat.mul_add,Nat.mul_one] at use
  have enough := pow_grows hb (4*k)
  have block := Nat.le_trans (Nat.mul_le_mul_right (T/b^(4*k)) (Nat.le_of_lt enough))
    (Nat.mul_div_le _ _)
  rw [Nat.mul_assoc] at block
  rw [Nat.mul_assoc,Nat.mul_assoc] at cost
  rw [Nat.mul_assoc,extra,Nat.mul_add,Nat.mul_add k,Nat.mul_one] at room
  omega

theorem pullback (hb : 2 ≤ b) (a : Int) (small : Negligible b bad) :
    Negligible b (fun v => bad (move b a v)) := by
  intro k pos
  have fee : 0 < radius b (4*k) a := Nat.succ_pos _
  obtain ⟨M,thin⟩ := small (8*k*radius b (4*k) a) (Nat.mul_pos (by omega) fee)
  refine ⟨2*M+4*k*((b-1)+2*a.natAbs+1),?_⟩
  intro A T p top size
  obtain ⟨time,room,low⟩ := cover_time (b:=b) pos a size
  have stop : A-a.natAbs+(T+extra b p a) ≤ b^(p+1) := by
    have := Nat.mul_le_mul_right (b^p) hb
    rw [Nat.pow_succ']
    omega
  obtain ⟨ys,count,cover⟩ := thin (A-a.natAbs) (T+extra b p a) (p+1)
    stop (Nat.lt_of_lt_of_le time (Nat.le_add_right _ _))
  obtain ⟨xs,bound,use⟩ := price hb A T (4*k) a ys (by omega : A < b^p)
  refine ⟨xs,cover_size hb bound count room low,?_⟩
  intro v l u hit
  apply use _ l u
  have digit := digits_power_bound hb (by omega : v < b^p)
  have neg : -a ≤ ↑a.natAbs := by simpa using Int.le_natAbs (a:=-a)
  have plus := Int.le_natAbs (a:=a)
  have left : A-a.natAbs ≤ move b a v := by unfold move; omega
  have right : move b a v < A-a.natAbs+(T+extra b p a) := by unfold move extra; omega
  exact cover _ left right hit

end Classification.General.PreNearby
