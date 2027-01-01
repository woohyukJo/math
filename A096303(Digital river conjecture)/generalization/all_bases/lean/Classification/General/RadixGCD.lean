import Classification.General.Digits

/-! The b-supported part of an arbitrary positive integer stabilizes as soon as the power of two at the same exponent exceeds that integer. Equal residues modulo the stabilized divisor are in one forward rotation orbit. -/
namespace Classification.General.Radix

variable {b D e m α i j k n p h l x y u v t R s : Nat}

private theorem nextSize (e b k : Nat) :
    Nat.gcd e (b^(k+1)) = Nat.gcd e (b*Nat.gcd e (b^k)) := by
  rw [← Nat.gcd_mul_left,← Nat.gcd_assoc,Nat.gcd_mul_left_right,Nat.pow_succ']

private theorem stays (e b i : Nat)
    (eq : Nat.gcd e (b^(i+1)) = Nat.gcd e (b^i)) (le : i ≤ k) :
    Nat.gcd e (b^k) = Nat.gcd e (b^i) := by
  obtain ⟨n,rfl⟩ := Nat.le.dest le
  clear le
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [← Nat.add_assoc,nextSize,ih,← nextSize,eq]

theorem settles (pos : 0 < e) (size : e < 2^R) (large : R ≤ k) :
    Nat.gcd e (b^k) = Nat.gcd e (b^R) := by
  by_cases good : ∃ i < R, Nat.gcd e (b^(i+1)) = Nat.gcd e (b^i)
  · obtain ⟨j,low,eq⟩ := good
    exact (stays _ _ _ eq (by omega)).trans (stays _ _ _ eq (by omega : j ≤ R)).symm
  have growth (i : Nat) (small : i ≤ R) : 2^i ≤ Nat.gcd e (b^i) := by
    induction i with
    | zero => exact Nat.gcd_pos_of_pos_left _ pos
    | succ i ih =>
      have prev := ih (by omega)
      have gt := Nat.gcd_pos_of_pos_left (b^i) pos
      have more := Nat.gcd_dvd_gcd_of_dvd_right e
        (Nat.pow_dvd_pow b (show i ≤ i+1 by omega))
      obtain ⟨m,eq⟩ := more
      have high : 2 ≤ m := by
        by_cases zero : m=0
        · rw [zero,Nat.mul_zero] at eq
          have := Nat.gcd_pos_of_pos_left (b^(i+1)) pos
          omega
        by_cases one : m=1
        · rw [one,Nat.mul_one] at eq
          exact False.elim (good ⟨i,by omega,eq⟩)
        omega
      change 2^(i+1) ≤ Nat.gcd e (b^(i+1))
      rw [Nat.pow_succ,eq]
      exact Nat.mul_le_mul prev high
  have high := growth R (Nat.le_refl _)
  have low := Nat.gcd_le_left (b^R) pos
  omega

private def Reach (e s z : Nat) := ∃ n, n*s%e = z%e

private theorem Reach.add (a : Reach e s i) (b : Reach e s j) : Reach e s (i+j) := by
  obtain ⟨u,ua⟩ := a
  obtain ⟨v,vb⟩ := b
  exact ⟨u+v,by rw [Nat.add_mul,Nat.add_mod,ua,vb,← Nat.add_mod]⟩

private theorem Reach.mul (a : Reach e s i) (v : Nat) : Reach e s (v*i) := by
  obtain ⟨u,ua⟩ := a
  exact ⟨v*u,by rw [Nat.mul_assoc,← Nat.mul_mod_mod,ua,Nat.mul_mod_mod]⟩

private theorem Reach.sub (a : Reach e s i) (b : Reach e s j) (pos : 0 < e) (le : j ≤ i) :
    Reach e s (i-j) := by
  obtain ⟨u,eq⟩ := a.add (b.mul (e-1))
  have arr : i+(e-1)*j=(i-j)+e*j := by
    have := Nat.succ_mul (e-1) j
    rw [show (e-1).succ=e by omega] at this
    omega
  exact ⟨u,by rw [eq,arr,Nat.add_mul_mod_self_left]⟩

private theorem Reach.gcd (a : Reach e s i) (b : Reach e s j) (pos : 0 < e) :
    Reach e s (Nat.gcd i j) := by
  induction i,j using Nat.gcd.induction with
  | H0 n => rwa [Nat.gcd_zero_left]
  | H1 m n _ ih =>
    rw [Nat.gcd_rec]
    have eq := Nat.mod_add_div n m
    rw [Nat.mul_comm m] at eq
    apply ih _ a
    rw [show n%m=n-n/m*m by omega]
    exact b.sub (a.mul _) pos (by omega)

theorem multiple (pos : 0<e) (b : Nat) :
    ∃ j<e, j*b%e=Nat.gcd e b%e := by
  have zero : Reach e b e := ⟨0,by simp⟩
  have one : Reach e b b := ⟨1,by simp⟩
  obtain ⟨j,eq⟩ := zero.gcd one pos
  exact ⟨j%e,Nat.mod_lt _ pos,by rw [Nat.mod_mul_mod,eq]⟩

theorem rotate (pos : 0<e) (same : i%Nat.gcd e b=j%Nat.gcd e b) :
    ∃ n<e, (n*b+i)%e=j%e := by
  obtain ⟨k,_,eq⟩ := multiple pos b
  let z := j+e*i
  have top : i≤z := Nat.le_trans (Nat.le_mul_of_pos_left i pos) (Nat.le_add_left _ _)
  let d := Nat.gcd e b
  have key : z%d=i%d := by
    rw [show z=j+e*i by rfl,← Nat.add_mod_mod,
      Nat.mod_eq_zero_of_dvd (Nat.dvd_mul_right_of_dvd (Nat.gcd_dvd_left e b) i),
      Nat.add_zero,show j%d=i%d from same.symm]
  have dv : d∣z-i := by
    have hi := Nat.mod_add_div z d
    have low := Nat.mod_add_div i d
    rw [key] at hi
    exact ⟨z/d-i/d,by rw [Nat.mul_sub];omega⟩
  obtain ⟨t,ht⟩ := dv
  have hit : (t*k)*b%e=(z-i)%e := by
    rw [Nat.mul_assoc,← Nat.mul_mod_mod,eq,Nat.mul_mod_mod,ht,Nat.mul_comm t]
  refine ⟨(t*k)%e,Nat.mod_lt _ pos,?_⟩
  rw [← Nat.mod_add_mod,Nat.mod_mul_mod,hit,Nat.mod_add_mod,Nat.sub_add_cancel top]
  exact Nat.add_mul_mod_self_left _ _ _

theorem coprime (pos : 0<e) (size : e<2^R) :
    Nat.gcd (e/Nat.gcd e (b^R)) b=1 := by
  let D := Nat.gcd e (b^R)
  let C := Nat.gcd (e/D) b
  have l : D*C∣e := by
    have h := Nat.mul_dvd_mul_left D (Nat.gcd_dvd_left (e/D) b)
    rwa [Nat.mul_div_cancel' (show D∣e from Nat.gcd_dvd_left _ _)] at h
  have r : D*C∣b^(R+1) := by
    rw [Nat.pow_succ]
    exact Nat.mul_dvd_mul (Nat.gcd_dvd_right _ _) (Nat.gcd_dvd_right _ _)
  have dv := Nat.dvd_gcd l r
  rw [settles pos size (Nat.le_succ _)] at dv
  have dp : 0<D := Nat.gcd_pos_of_pos_left _ pos
  have high : C≤1 := Nat.le_of_mul_le_mul_left
    (by rw [Nat.mul_one];exact Nat.le_of_dvd dp dv) dp
  have value : D*(e/D)=e := Nat.mul_div_cancel' (Nat.gcd_dvd_left _ _)
  have nz : 0<e/D := Nat.pos_of_ne_zero (by intro e';rw [e',Nat.mul_zero] at value;omega)
  have : 0<C := Nat.gcd_pos_of_pos_left _ nz
  change C=1;omega

end Classification.General.Radix
