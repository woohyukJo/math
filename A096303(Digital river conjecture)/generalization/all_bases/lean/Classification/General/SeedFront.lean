import Classification.General.SeedEval
import Classification.General.UnitCover

/-! Only the top three admissible restart heights can matter at one
clock. All lower heights return to the restart region on the next step.
Previously active heights above the restart region are tracked exactly. -/
namespace Classification.General.SeedEval
open PeakWord

variable {b t x y pick plus minus : Nat} {J : UnitEval.Job} {p : Int}
  {xs ys : List Nat}

theorem restart (hb : 43 ≤ J.b) (cost : J.a+1 ≤ 1)
    (tag : label J pick t % ↑(J.b-1) = ((2:Int)^t*p) % ↑(J.b-1))
    (normal : Chart.Normal J.b (J.a+1) ⟨t,↑x⟩ p)
    (input : x ≤ UnitEval.floor J.b) (high : UnitEval.floor J.b < y)
    (step : (y : Int) = Chart.positive J.b (J.a+1) t x) : x ∈ fresh J pick t := by
  let D := J.b-1
  let H := UnitEval.floor J.b
  have small : x < J.b^2 := by
    have := Nat.mul_le_mul_right J.b hb
    unfold UnitEval.floor at input
    rw [Nat.pow_two]
    omega
  have := digits_power_bound (by omega) small
  unfold Chart.positive at step
  have near : H < x+3*D := by unfold H D; omega
  have eq : ((H:Int)-t+(J.a+1)-1-label J pick t) % ↑D = ((H:Int)-x) % ↑D := by
    simp only [Chart.Normal,Chart.phase] at normal
    unfold D
    rw [Int.sub_emod,tag,← normal,← Int.sub_emod]
    congr 1
    omega
  have rem : resumeHeight J.b H t (J.a+1) (label J pick t) = H-(H-x)%D := by
    rw [resumeHeight,eq,← Int.ofNat_sub input,← Int.ofNat_emod,Int.toNat_ofNat]
  have div := Nat.mod_add_div (H-x) D
  have count : (H-x)/D < 3 := by
    apply (Nat.div_lt_iff_lt_mul (by unfold D; omega : 0 < D)).mpr
    omega
  change x ≤ H at input
  change x ∈ [resumeHeight J.b H t (J.a+1) (label J pick t),
     resumeHeight J.b H t (J.a+1) (label J pick t)-D,
     resumeHeight J.b H t (J.a+1) (label J pick t)-2*D]
  rw [rem]
  simp only [List.mem_cons,List.not_mem_nil,or_false]
  generalize (H-x)/D = k at count div
  rcases (by omega : k=0 ∨ k=1 ∨ k=2) with h|h|h <;>
    rw [h,Nat.mul_comm D] at div <;> omega

theorem retain (h : y ∈ xs) : y ∈ push b plus minus xs x := by
  simp only [push]
  split
  · exact h
  exact List.mem_cons_of_mem _ h

theorem produce (eq : y = x+sum4 b x+plus-minus) (high : UnitEval.floor b < y) :
    y ∈ push b plus minus xs x := by
  simp only [push,← eq]
  split
  · rename_i test
    simp only [Bool.or_eq_true,decide_eq_true_eq,List.contains_iff_mem] at test
    exact test.resolve_left (by omega)
  exact List.mem_cons_self

theorem fold (eq : y = x+sum4 b x+plus-minus) (high : UnitEval.floor b < y)
    (h : y ∈ ys ∨ x ∈ xs) : y ∈ xs.foldl (push b plus minus) ys := by
  induction xs generalizing ys with
  | nil => simpa using h
  | cons z zs ih =>
    rw [List.foldl_cons]
    apply ih
    rcases h with h|h
    · exact .inl (retain h)
    rcases List.mem_cons.mp h with h|h
    · subst z; exact .inl (produce eq high)
    exact .inr h

theorem forward_mem (hb : 43 ≤ J.b) (cost : J.a+1 ≤ 1) (clock : t < J.b^3)
    (tag : label J pick t % ↑(J.b-1) = ((2:Int)^t*p) % ↑(J.b-1))
    (normal : Chart.Normal J.b (J.a+1) ⟨t,↑x⟩ p)
    (input : x ∈ xs ∨ (t < startCell J*J.b^2 ∧ x ≤ UnitEval.floor J.b))
    (bound : x < J.b^4) (high : UnitEval.floor J.b < y)
    (step : (y : Int) = Chart.positive J.b (J.a+1) t x) :
    y ∈ forward J pick t xs := by
  have base : 2 ≤ J.b := by omega
  have len := Nat.pow_le_pow_right (by omega : 0 < J.b) (by decide : 3 ≤ 4)
  unfold forward
  apply fold _ high
  · right
    rcases input with h|⟨early,l⟩
    · split
      · exact List.mem_append_right _ h
      exact h
    rw [if_pos early]
    exact List.mem_append_left _ (restart hb cost tag normal l high step)
  rw [sum4_eq base bound,sum4_eq base (by omega : t < J.b^4)]
  unfold Chart.positive at step
  omega

end Classification.General.SeedEval
