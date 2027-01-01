import Classification.General.PreTagEqual

/-! Scales for unequal leads. The fixed high field is a string
of maximal digits of mass 2R. The number q of trailing zeros may
vary without changing the formulas for the small offsets. -/
namespace Classification.General.PreTag

structure Scale (b a K m w E R U : Nat) : Prop where
  base : 3 ≤ b
  order : m < K
  delta : E=(b-1)*w
  room : b+a+K+8 ≤ E
  wide : 16*(K*E+2*E) ≤ R
  place : U=2*(m*R)+R
  fit : 4*(K*R)+30*R < b^w

structure Packed (b k w R U X : Nat) : Prop where
  height : H b k=X+U
  high : b^w ≤ X
  large : X+b^w < b^(k+1)
  split : ∀ r, r < b^w → F b (X+r)=X+2*R+F b r

variable {b a K m w E R U X k i j : Nat}

namespace Scale
variable (s : Scale b a K m w E R U)
include s

theorem hb : 2 ≤ b := Nat.le_trans (by decide) s.base

theorem digit {r : Nat} (small : r < b^w) : digits b r ≤ E := by
  rw [s.delta]
  exact digits_power_bound s.hb small

theorem limits : K ≤ E ∧ E < R ∧ R ≤ U ∧ U ≤ 2*(K*R)+R ∧ E < b^w := by
  have := s.room
  have := s.wide
  have := s.place
  have := s.fit
  have := Nat.mul_le_mul_right R (Nat.le_of_lt s.order)
  omega

theorem bounds {n : Nat} (hn : n ≤ K) :
    n*E ≤ K*E ∧ n*R ≤ K*R ∧ digits b n ≤ E := by
  have := s.limits
  exact ⟨Nat.mul_le_mul_right _ hn,Nat.mul_le_mul_right _ hn,s.digit (by omega)⟩

end Scale

/-- A suffix of maximal digits has the required increment on its
last digit, and its mass is a multiple of the digit modulus. -/
private theorem block (hb : 3 ≤ b) (n : Nat) (hn : 1 ≤ n) :
    ∃ J, 0 < J ∧ digits b J=digits b (J-1)+1 ∧ digits b J=(b-1)*n ∧ b-1 ∣ J := by
  have base : 2 ≤ b := by omega
  have pos := pow_grows base n
  let J := b^n-1
  have full : digits b J=(b-1)*n := by
    have hd := digits_complement base n 0 (by omega)
    simpa only [digits_zero,Nat.sub_zero,Nat.add_zero] using hd
  have next : digits b (J-1)+1=(b-1)*n := by
    have hd := digits_complement base n 1 (by omega)
    rw [digits_small base 1 (by omega)] at hd
    exact hd
  refine ⟨J,by unfold J; omega,full.trans next.symm,full,?_⟩
  apply Nat.dvd_of_mod_eq_zero
  rw [← digits_mod base,full,Nat.mul_mod_right]

/-- The same prefix works for every q ≥ w. The indices k may
be required to exceed an arbitrary prior stabilization threshold. -/
theorem scales (hb : 3 ≤ b) (order : m < K) (a N C : Nat) :
    ∃ w E R U J, Scale b a K m w E R U ∧ C ≤ E ∧
      0 < J ∧ digits b J=digits b (J-1)+1 ∧
      ∀ q ≥ w, ∃ k ≥ N, Packed b k w R U (J*b^q) := by
  let D := b-1
  let M := 16*(K+2)
  let A := (4*K+30)*(M*D)
  have base : 2 ≤ b := by omega
  obtain ⟨I,large⟩ := affine_pow base A 0
  let w := I+N+C+b+a+K+8
  let E := D*w
  let R := M*E
  let U := 2*(m*R)+R
  have big : w ≤ E := Nat.le_mul_of_pos_left _ (by unfold D; omega)
  have enough : b+a+K+8 ≤ E := by unfold w at *; omega
  have wide : 16*(K*E+2*E) ≤ R := by
    unfold R M
    rw [Nat.mul_assoc,Nat.add_mul]
    exact Nat.le_refl _
  have fit : 4*(K*R)+30*R < b^w := by
    have law := large w (by unfold w; omega)
    rw [Nat.add_zero] at law
    unfold A at law
    rw [Nat.mul_assoc,Nat.mul_assoc,Nat.add_mul,Nat.mul_assoc 4] at law
    exact law
  have s : Scale b a K m w E R U := ⟨hb,order,rfl,enough,wide,rfl,fit⟩
  have lim := s.limits
  have hn : 1 ≤ 2*(M*w) := by
    have := Nat.le_mul_of_pos_left w (show 0 < M by unfold M; omega)
    have pw : 0 < w := by unfold w; omega
    omega
  obtain ⟨J,top,trail,mass,dv⟩ := block hb _ hn
  have digitsJ : digits b J=2*R := by
    rw [mass,Nat.mul_left_comm (b-1) 2,Nat.mul_left_comm (b-1) M]
  refine ⟨w,E,R,U,J,s,by unfold w at *; omega,top,trail,?_⟩
  intro q hq
  have dr : b-1 ∣ R := Nat.dvd_mul_left_of_dvd (Nat.dvd_mul_right (b-1) w) M
  have du : b-1 ∣ U :=
    Nat.dvd_add (Nat.dvd_mul_left_of_dvd (Nat.dvd_mul_left_of_dvd dr m) 2) dr
  obtain ⟨k,eq⟩ := Nat.dvd_add (Nat.dvd_mul_right_of_dvd dv (b^q)) du
  have high : b^w ≤ J*b^q := Nat.le_trans (Nat.pow_le_pow_right (by omega) hq)
    (Nat.le_mul_of_pos_left _ top)
  have hw : N ≤ w := by unfold w; omega
  have late : N ≤ k := Nat.le_trans hw (Nat.le_of_mul_le_mul_left
    (by change E ≤ (b-1)*k; omega) (by omega : 0 < b-1))
  refine ⟨k,late,eq.symm,high,?_,?_⟩
  · have under := width_fit base k
    have := Nat.mul_le_mul_right (b^k) base
    rw [Nat.pow_succ' (n:=k)]
    omega
  intro v small
  have cap := Nat.lt_of_lt_of_le small (Nat.pow_le_pow_right (by omega : 0 < b) hq)
  rw [F,digits_prefix base J q v cap,digitsJ,F]
  omega

end Classification.General.PreTag
