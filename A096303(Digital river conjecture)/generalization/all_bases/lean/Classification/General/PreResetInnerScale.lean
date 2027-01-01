import Classification.General.PreResetInner

/-! The two heights h and H = b^l are comparable. This leaves room
both for the four prescribed clock blocks and for the h preceding
steps used to reduce a positive signed entry. -/
namespace Classification.General.PreResetInner

structure Ready (b l h L M : Nat) : Prop where
  scale : Scale b l h L
  base : 128 ≤ b
  long : 8 ≤ l
  huge : 4*(l+2*M+6) ≤ h
  lower : 2*((b-1)*l+(b-9)+h/1000) ≤ L
  upper : M*h < b^(l+2*M)
  fit : b^3*b^l+h ≤ h*h
  near : b^3*b^l+h ≤ b^(l+4)

variable {b l h L M d j t : Nat}

theorem heights (hb : 128 ≤ b) (small : (b-1)*l+(b-9) ≤ b^l)
    (scale : Scale b l h L) :
    b^l ≤ 2*h ∧ h ≤ b^l := by
  have limit := scale.1.2
  have eq := scale.2
  have p : PreShort.pivot b l + 8*b^l = (b-1)*b^l := by
    rw [PreShort.pivot,← Nat.add_mul,show b-9+8=b-1 by omega]
  have wide := Nat.mul_le_mul_right (b^l) (by omega : 120 ≤ b-1)
  constructor
  · apply Nat.le_of_mul_le_mul_left _ (by omega : 0 < b-1)
    rw [Nat.mul_left_comm (b-1) 2]
    omega
  apply Nat.le_of_mul_le_mul_left _ (by omega : 0 < b-1)
  omega

theorem ready (hb : 128 ≤ b) (M : Nat) :
    ∃ N, ∀ l ≥ N, ∀ h L, Scale b l h L → Ready b l h L M := by
  have hb' : 2 ≤ b := by omega
  obtain ⟨N,fee⟩ := affine_pow hb' (1000*(b-1)) (1000*(b-9))
  obtain ⟨J,large⟩ := affine_pow hb' 8 (8*(2*M+6)+4*b^3+2)
  refine ⟨N+J+8,?_⟩
  intro l hl h L scale
  have small := fee l (by omega)
  rw [Nat.mul_assoc 1000] at small
  obtain ⟨le,ge⟩ := heights hb (by omega : (b-1)*l+(b-9) ≤ b^l) scale
  have big := large l (by omega)
  have deep : 4*(l+2*M+6) ≤ h := by omega
  have low := scale.1.1
  refine ⟨scale,hb,by omega,deep,by omega,?_,?_,?_⟩
  · have price := pow_grows hb' (2*M)
    have := Nat.mul_lt_mul_of_pos_left (by omega : M < b^(2*M))
      (Nat.pow_pos (by omega : 0 < b) (n := l))
    rw [Nat.pow_add,Nat.mul_comm M]
    exact Nat.lt_of_le_of_lt (Nat.mul_le_mul_right _ ge) this
  · have fit := Nat.mul_le_mul_left (b^3) le
    rw [Nat.mul_left_comm] at fit
    have enough := Nat.mul_le_mul_right h (by omega : 2*b^3+1 ≤ h)
    rw [Nat.succ_mul,Nat.mul_assoc 2] at enough
    omega
  · have step : b^3+1 ≤ b^4 := Nat.pow_lt_pow_succ hb'
    have enough := Nat.mul_le_mul_right (b^l) step
    rw [Nat.succ_mul,← Nat.pow_add b 4,Nat.add_comm 4] at enough
    omega

theorem Ready.field (r : Ready b l h L M) : b^3 < b^(h-1-l) := by
  have hb := r.base
  have large := r.huge
  have fit := Nat.pow_le_pow_right (by omega : 0 < b) (by omega : 4 ≤ h-1-l)
  exact Nat.lt_of_lt_of_le (Nat.pow_lt_pow_succ (by omega)) fit

theorem Ready.width (r : Ready b l h L M) :
    b^(h-1-l)*b^l = b^(h-1) := by
  have := r.huge
  rw [← Nat.pow_add,Nat.sub_add_cancel (by omega)]

theorem Ready.location (r : Ready b l h L M) (hd : d+4 ≤ 3*b/5) (hj : j ≤ 3) :
    clock b l h d j + (v b d-j+1)*b^l = b^(h-1) := by
  have size := (v_size r.base hd).2
  have := r.field
  rw [clock,head,← Nat.add_mul,show b^(h-1-l)-1-(v b d-j)+(v b d-j+1)=b^(h-1-l) by omega]
  exact r.width

theorem Ready.shift (r : Ready b l h L M) (hd : d+4 ≤ 3*b/5) (hj : j ≤ 3) :
    clock b l h d 0+j*b^l = clock b l h d j := by
  have size := v_size r.base hd
  have := r.field
  rw [clock,clock,head,head,← Nat.add_mul]
  congr 1
  omega

theorem Ready.next (r : Ready b l h L M) (hd : d+4 ≤ 3*b/5) (hj : j < 3) :
    clock b l h d j+b^l = clock b l h d (j+1) := by
  rw [← r.shift hd (by omega : j ≤ 3),← r.shift hd hj,Nat.succ_mul,Nat.add_assoc]

theorem Ready.inside (r : Ready b l h L M) (hd : d+4 ≤ 3*b/5) (hj : j ≤ 3)
    (ht : t ≤ b^l) :
    b^(h-1)-h*h ≤ clock b l h d j+t ∧ clock b l h d j+t < b^(h-1) := by
  have eq := r.location hd hj
  have size := v_size r.base hd
  have low := Nat.mul_le_mul_right (b^l) (by omega : 2 ≤ v b d-j+1)
  have high := Nat.mul_le_mul_right (b^l) (by omega : v b d-j+1 ≤ b^3)
  have fit := r.fit
  have pos := Nat.pow_pos (n := l) (by have := r.base; omega : 0 < b)
  omega

theorem Ready.preceding (r : Ready b l h L M) (hd : d+4 ≤ 3*b/5) :
    b^(h-1)-h*h+h ≤ clock b l h d 0 ∧
    b^(h-1) ≤ clock b l h d 0-h+b^(l+4) := by
  have eq := r.location hd (Nat.zero_le 3)
  have size := v_size r.base hd
  have high := Nat.mul_le_mul_right (b^l) (by omega : v b d-0+1 ≤ b^3)
  have fit := r.fit
  have near := r.near
  have huge := r.huge
  have hb := r.base
  have large := Nat.pow_le_pow_right (by omega : 0 < b) (by omega : l+4 ≤ h-1)
  omega

end Classification.General.PreResetInner
