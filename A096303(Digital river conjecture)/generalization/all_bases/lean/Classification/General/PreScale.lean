import Classification.General.PreBounds

/-!
The two nested scales from LastReset (3) and VariableHeights (7).
All estimates use integer endpoints. The free choice of a comparison
order is made before the inner rectangle is chosen.
-/
namespace Classification.General.Physical.Pre.Scale
open HeightRows

variable {b h l t n X Z r K : Nat}

def inner (b l : Nat) := (b-1)*l+(b-9)+(b-9)*b^l

def Good (b l h : Nat) :=
  100*((b-1)*h)+b^l ≤ 100*inner b l ∧ 100*inner b l ≤ 100*((b-1)*h)+2*b^l

theorem cofinal (hb : 128 ≤ b) (H : Nat) : ∃ l ≥ H, ∃ h ≥ H, Good b l h := by
  let l := 100*(b-1)+H
  have hl : H ≤ l := Nat.le_add_left _ _
  have full := pow_grows (by omega : 2 ≤ b) l
  have size : 100*(b-1) < b^l := by unfold l at *; omega
  have high : b^l ≤ (b-9)*b^l := Nat.le_mul_of_pos_left _ (by omega)
  have room : (b-1)*H+b^l ≤ inner b l := by
    have := Nat.mul_le_mul_left (b-1) hl
    unfold inner; omega
  let q := 100*(b-1)
  let x := 100*inner b l-b^l
  let h := x/q
  have pos : 0 < q := by unfold q; omega
  have scale : q*H ≤ x := by
    unfold q x
    rw [Nat.mul_assoc]
    omega
  have bound : H ≤ h := (Nat.le_div_iff_mul_le pos).mpr (by rw [Nat.mul_comm]; exact scale)
  have split : q*h+x%q=x := Nat.div_add_mod _ _
  have rem := Nat.mod_lt x pos
  rw [show q*h=100*((b-1)*h) by unfold q; rw [Nat.mul_assoc]] at split
  refine ⟨l,hl,h,bound,?_⟩
  unfold Good
  have := Nat.lt_trans rem (show q < b^l from size)
  have defining : x+b^l=100*inner b l := by unfold x; omega
  omega

def center (b : Nat) := (b-5)*b^2+b/2

def level (b h : Nat) := (b-1)*h+(b-4)+(b-4)*b^h

def L (b h r : Nat) := level b h-(b-1)*r

structure Strip (b h r : Nat) : Prop where
  after : h ≤ r
  balance : L b h r+(b-1)*r = level b h
  lower : 10*b^h ≤ 10*L b h r+8*b^(h-1)
  upper : 10*L b h r+3*b^(h-1) ≤ 10*b^h

theorem small (hb : 128 ≤ b) :
    ∃ H, ∀ h ≥ H, 2 ≤ h ∧ h*h+(b-1)*h+(b-4) < b^(h-2) := by
  obtain ⟨H,room⟩ := SiteTiming.cubic_small (by omega : 2 ≤ b) (b^2*(b+1))
  refine ⟨H+b+2,?_⟩
  intro h hh
  have high : b^2*(b+1)*(h^3+1) ≤ b^h := room _ (by omega)
  have growth : h ≤ h^3 := by
    simpa using Nat.pow_le_pow_right (show 0 < h by omega) (by decide : 1 ≤ 3)
  have sq : h*h ≤ h^3 := by
    rw [← Nat.pow_two]
    exact Nat.pow_le_pow_right (by omega) (by decide)
  have gain : (b-1)*h ≤ b*h^3 := Nat.mul_le_mul (Nat.sub_le _ _) growth
  have fit : h*h+(b-1)*h+(b-4) < (b+1)*(h^3+1) := by
    rw [Nat.succ_mul,Nat.mul_succ]
    omega
  rw [Nat.mul_assoc,show b^h = b^2*b^(h-2) by rw [← Nat.pow_add,show 2+(h-2)=h by omega]] at high
  exact ⟨by omega,Nat.lt_of_lt_of_le fit (Nat.le_of_mul_le_mul_left high (Nat.pow_pos (by omega)))⟩

/-- The rectangle is centered at (b-5+1/(2b)) b^h, rounded
to a two-digit multiple. Both sides of the interval are kept. -/
theorem strip (hb : 128 ≤ b) (hh : 2 ≤ h)
    (room : h*h+(b-1)*h+(b-4) < b^(h-2))
    (bound : b^t ≤ h) (ord : n < t)
    (first : center b*b^(h-2) < X)
    (last : X-center b*b^(h-2) < b^(h-2))
    (cell : X=Z+b^(n-1)*b^n) (mem : r ∈ interval (b-1) (b^n) (b^n/K) Z) :
    Strip b h r := by
  have base : 2 ≤ b := by omega
  have hr := (mem_interval (by omega : 0 < b-1)).mp mem
  have nle : b^n ≤ h := Nat.le_trans (Nat.pow_le_pow_right (by omega) (by omega)) bound
  have qle : b^(n-1) ≤ h := Nat.le_trans (Nat.pow_le_pow_right (by omega) (by omega)) nle
  have tend := Nat.mul_le_mul qle nle
  have small := Nat.mul_le_mul nle nle
  have cut := Nat.mul_le_mul_right (b^n) (Nat.div_le_self (b^n) K)
  have wide : (b^n/K)*b^n ≤ h*h := Nat.le_trans cut small
  have xlow : X ≤ (b-1)*r + h*h := by omega
  have xhigh : (b-1)*r < X+3*(h*h) := by rw [Nat.mul_assoc 3] at hr; omega
  let P := b^(h-2)
  have near : center b*P = (b-5)*b^h+(b/2)*P := by
    rw [center,Nat.add_mul,Nat.mul_assoc,← Nat.pow_add,show 2+(h-2)=h by omega]
  have mult : b*P = b^(h-1) := by
    unfold P
    rw [← Nat.pow_succ',show (h-2).succ=h-1 by omega]
  have lo := Nat.mul_le_mul_right P (show b ≤ 2*(b/2)+1 by omega)
  have hi := Nat.mul_le_mul_right P (show 2*(b/2) ≤ b by omega)
  rw [Nat.add_mul,Nat.one_mul,Nat.mul_assoc,mult] at lo
  rw [Nat.mul_assoc,mult] at hi
  have ample := Nat.mul_le_mul_right P hb
  rw [mult] at ample
  have whole : (b-4)*b^h = (b-5)*b^h+b^h := by
    rw [← Nat.succ_mul,show (b-5).succ=b-4 by omega]
  have psmall : b^(h-1) ≤ b^h := Nat.pow_le_pow_right (by omega) (Nat.sub_le _ _)
  have floor : (b-1)*h ≤ (b-1)*r := by
    change center b*P < X at first
    change h*h+(b-1)*h+(b-4) < P at room
    omega
  change center b*P < X at first
  change X-center b*P < P at last
  change h*h+(b-1)*h+(b-4) < P at room
  have sufficient : (b-1)*r ≤ level b h := by unfold level; omega
  refine ⟨Nat.le_of_mul_le_mul_left floor (by omega),Nat.sub_add_cancel sufficient,?_,?_⟩
  · unfold L level
    omega
  unfold L level
  omega

end Classification.General.Physical.Pre.Scale
