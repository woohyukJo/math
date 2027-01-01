import Classification.General.RadixRingMinimum

/-! Two successive spacings after a very large low phase. For D at least 256 the exponential constraint rules out every possible spacing without a table of bases. -/
namespace Classification.General.Radix

variable {b D e m α i j k n p h l x y u v t R f z d w q r g J N M L i' s : Nat}

variable {c : Orbit b} {V : Nat → Nat}

variable {G : Nat → Nat}

theorem growth (d : Nat) (low : 10≤d) :
    (3+2*d)*(3+2*d+4)+3<2^d := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le low
  clear low
  induction k with
  | zero => decide
  | succ k ih =>
    let a := 3+2*(10+k)
    change a*(a+4)+3<2^(10+k) at ih
    have := Nat.mul_le_mul_left a (by unfold a;omega : 10≤a+4)
    rw [Nat.mul_comm a 10] at this
    rw [show 3+2*(10+k.succ)=a+2 by unfold a;omega,show a+2+4=a+4+2 by omega,
      Nat.add_mul,Nat.mul_add a (a+4),show 10+k.succ=10+k+1 by omega,Nat.pow_succ]
    have : 23≤a := by unfold a;omega
    omega

theorem short (d w z : Nat) (start : 1≤w) (low : w≤3)
    (big : 256<2^d*w) (upper : z≤w+2*d)
    (cap : 2^d*w≤z*(z+4)+3) : False := by
  have lim (k : Nat) (h : z≤k) : 2^d*w≤k*(k+4)+3 :=
    Nat.le_trans cap (Nat.add_le_add_right (Nat.mul_le_mul h (by omega)) _)
  have exp := Nat.le_mul_of_pos_right (2^d) start
  have small : d≤9 := by
    apply Nat.le_of_not_gt;intro larger
    have := growth d larger
    have := lim (3+2*d) (by omega);omega
  by_cases early : d≤6
  · have bound := Nat.mul_le_mul (Nat.pow_le_pow_right (by decide : 0<2) early) low
    have : 2^6*3=192 := by decide
    omega
  by_cases seven : d=7
  · have := lim 17 (by omega);subst d
    rw [show 2^7=128 by rfl] at big this
    omega
  by_cases eight : d=8
  · have := lim 19 (by omega);subst d
    rw [show 2^8=256 by rfl] at big this
    omega
  have := lim 21 (by omega)
  have pay := lim (w+18) (by omega)
  rw [show d=9 by omega,show 2^9=512 by rfl] at this pay
  have : w=1 := by omega
  subst w;omega

theorem next_small (D d s w z : Nat) (base : 256≤D)
    (width : 16*d<D) (start : 1≤w) (low : w≤3) (more : w<z) (cap : z≤w+2*d)
    (eq : 2^d*w=D+z) (left : D≤2^s*z+3) (right : 2^s*z<2*D)
    (change : 2^s*z≤D+z+2*s) (ne : 2^s*z≠D+z) : False := by
  have small : s≤d := by
    apply Nat.le_of_not_gt; intro high
    have := Nat.mul_le_mul (Nat.pow_le_pow_right (by decide : 0<2) high) (Nat.le_of_lt more)
    rw [Nat.pow_succ',Nat.mul_assoc] at this;omega
  have dv : 2^s∣D+z := by
    rw [← eq]
    exact Nat.dvd_mul_right_of_dvd (Nat.pow_dvd_pow _ small) _
  have lt : 2^s*z<D+z := by
    apply Nat.lt_of_not_ge;intro h
    have := Nat.le_of_dvd (by omega : 0<2^s*z-(D+z)) (Nat.dvd_sub (Nat.dvd_mul_right _ z) dv)
    have grow (n : Nat) (l : 3≤n) : 2*n<2^n := by
      obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le l
      clear l
      induction k with
      | zero => decide
      | succ k ih => rw [show 3+k.succ=3+k+1 by omega,Nat.pow_succ];omega
    have s2 : s≤2 := by
      apply Nat.le_of_not_gt
      intro bad
      have large := grow s bad;omega
    have bound := Nat.mul_le_mul_right z (Nat.pow_le_pow_right (by decide : 0<2) s2)
    rw [show 2^2=4 by rfl] at bound;omega
  have := Nat.le_of_dvd (by omega : 0<D+z-2^s*z) (Nat.dvd_sub dv (Nat.dvd_mul_right _ _))
  have le := Nat.mul_le_mul_right z (by omega : 2^s≤z+3)
  rw [Nat.mul_comm (z+3)] at le
  have plus : z*(z+4)=z*(z+3)+z := Nat.mul_succ _ _
  exact short d w z start low (by omega) cap (by omega)

end Classification.General.Radix
