import ZeroCycle.Short.Prefix

namespace ZeroCycle.Short
namespace Radix
variable (R : Radix)

theorem doublePhase (e x i : Nat) :
    R.EqD ((iter (R.T e) i x:Int)+e) ((2^i*(x+e):Nat):Int) := by
  induction i with
  | zero => simp only [iter,Nat.pow_zero,Nat.one_mul,Int.natCast_add];exact .refl _
  | succ i ih =>
    rw [iter_add _ i 1,Nat.pow_succ,Nat.mul_comm (2^i),Nat.mul_assoc]
    let y := iter (R.T e) i x
    obtain ⟨m,f⟩ := ih
    obtain ⟨n,g⟩ := R.sDiff y
    change (y:Int)+e=_ at f
    change R.EqD ((R.T e y:Int)+e) _
    unfold T F
    exact ⟨m+m+n,by rw [Int.mul_add,Int.mul_add];omega⟩

theorem eventual (e x i : Nat) (p : R.D ∣ 2^i*(x+e)) :
    R.EqD ((iter (R.T e) i x:Int)+e) 0 := by
  apply (R.doublePhase e x i).trans
  obtain ⟨m,f⟩ := p
  exact ⟨m,by rw [f,Int.natCast_mul,Int.zero_add]⟩

theorem basin (e x y : Nat) (hx : 0<e ∨ 0<x) (hy : 0<e ∨ 0<y)
    (px : ∃ i : Nat, R.D ∣ 2^i*(x+e)) (py : ∃ j : Nat, R.D ∣ 2^j*(y+e)) :
    R.Meet e x y := by
  obtain ⟨i,p⟩ := px
  obtain ⟨j,q⟩ := py
  have l := R.iterLower e x i
  have u := R.iterLower e y j
  obtain ⟨r,t,z⟩ := R.claim e _ _ (by omega) (by omega) (R.eventual e x i p) (R.eventual e y j q)
  exact ⟨i+r,j+t,by rw [iter_add,iter_add _ j,z]⟩

end Radix

def radix (b : Nat) (hb : 6≤b) (ub : b≤16) : Radix := ⟨b,b-1,by omega,by omega,by omega⟩

theorem aligned (b : Nat) (hb : 6≤b) (ub : b≤16) (d x y : Nat) (hx : 0<d ∨ 0<x) (hy : 0<d ∨ 0<y)
    (px : b-1 ∣ x+d) (py : b-1 ∣ y+d) :
    (radix b hb ub).Meet d x y :=
  (radix b hb ub).basin d x y hx hy ⟨0,by simpa using px⟩ ⟨0,by simpa using py⟩

/-- In particular one may take m to be the odd part of b−1. -/
theorem statement (b : Nat) (hb : 6≤b) (ub : b≤16) (d a m x y : Nat) (factor : b-1=2^a*m)
    (hx : 0<d ∨ 0<x) (hy : 0<d ∨ 0<y) (px : m ∣ x+d) (py : m ∣ y+d) :
    (radix b hb ub).Meet d x y := by
  have f (z : Nat) (p : m ∣ z) : (radix b hb ub).D ∣ 2^a*z := by
    change b-1∣_
    rw [factor]
    exact Nat.mul_dvd_mul_left _ p
  exact (radix b hb ub).basin d x y hx hy ⟨a,f _ px⟩ ⟨a,f _ py⟩

end ZeroCycle.Short
