import PowerFamily.SmallLevel
namespace PowerFamily.Radix
variable (R : Radix)
local notation "D" => R.D
local notation "b" => R.b

theorem jump17 (rd : D=16) {v : Nat → Int} (h : R.Rising v) (m j i : Nat)
    (u : j≤19652) (l : i≤j) (enter : (4913:Int)*m-39 ≤ v j) : (4913:Int)*m-39 ≤ v i := by
  obtain ⟨_,_,s,r⟩ := R.digits17 rd
  have eq : R.levelAt m=(4913:Int)*m-39 := by
    unfold levelAt;rw [s,r, Nat.mul_comm];omega
  rw [← eq] at enter ⊢
  exact R.persistent h m l (by omega) enter

theorem move17 (rd : D=16) {v : Nat → Int} (h : R.Rising v) (q e m a : Nat) (z : Int)
    (hq : q≤3) (he : e≤16) (hm : m≤9) (ha : a≤16) (lo : -39≤z)
    (height : a=0 ∨ (289:Int)*a≤z) (d : q+e ≤ m+a+6)
    (enter : (4913:Int)*m+z ≤ v (4913*q+289*(e+1))) :
    (4913:Int)*m+min 4874 (z+143+288*(6-(q:Int)-e+m+a)) ≤ v (4913*q+289*e) := by
  obtain ⟨r,g,c,s⟩ := R.digits17 rd
  by_cases finish : (4913:Int)*(m+1:Nat)-39 ≤ v (4913*q+289*e)
  · omega
  have small (j : Nat) (hj : j≤289) :
      v (4913*q+289*e+j) < ((4913*(m+1):Nat):Int)-39 := by
    by_cases l : (4913:Int)*(m+1:Nat)-39 ≤ v (4913*q+289*e+j)
    · exact (finish (R.jump17 rd h (m+1) _ _ (by omega) (by omega) l)).elim
    omega
  have w := R.gainGroup h q e (m+a) hq (by omega) (by omega) (by
    intro j hj
    rw [c,g,Nat.mul_comm q,Nat.mul_comm e]
    have u := small (j+1) (by omega)
    rw [← Nat.add_assoc] at u
    by_cases zero : a=0
    · rw [zero,Nat.add_zero]
      have x := R.jump17 rd h m (4913*q+289*(e+1)) (4913*q+289*e+j+1)
        (by omega) (by omega) (by omega)
      apply R.levelWeight
      · unfold levelAt
        rw [c,s,Nat.mul_comm]
        omega
      unfold levelAt
      rw [c,s,r]
      omega
    have bound := R.nearGroup rd h m a q e hm (by omega) ha hq he d
      (by omega) (fun j l => by have := small j l;omega) (j+1) (by omega)
    rw [← Nat.add_assoc] at bound
    exact ⟨Or.inr (by omega), R.weight17 rd m a hm (by omega) ha _ (by omega) (by omega)⟩)
  rw [c,g,rd,Nat.mul_comm q,Nat.mul_comm (e+1),Nat.mul_comm e] at w
  omega
end PowerFamily.Radix
