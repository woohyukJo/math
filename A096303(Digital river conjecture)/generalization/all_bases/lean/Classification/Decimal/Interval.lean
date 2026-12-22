import Classification.Decimal.Blocks
import Classification.Decimal.Window

namespace Classification.Decimal
open Window

/-- Meet at a single integer in the next prefix, for any prescribed
    drift and arbitrarily distant intervals of length 370. -/
theorem interval (e n : Nat) :
    ∃ a z, n<a ∧ ∀ x, a≤x → x<a+370 → ¬3 ∣ x+e → ∃ k, term 10 e x k=z := by
  obtain ⟨s,le,big,τ,place⟩ := scales e (n+e+5) (by omega) (by omega)
  obtain ⟨M,high,_,post,coeff⟩ := Gate.place D (by omega : n≤s.h) place
  let B := D.b^(s.h+s.h)
  let J := (10^s.h-10000)*10^s.h
  let a := M*B+J+9955
  have size : s.h+s.h<B := D.grows _
  have bound : B≤M*B := Nat.le_mul_of_pos_left _ (by omega)
  refine ⟨a,(M+1)*B+s.target,by unfold a;omega,?_⟩
  intro x lo hi unit
  let u := 10044-(x-a)
  have left : 9675≤u := by unfold u;omega
  have right : u≤10044 := Nat.sub_le _ _
  have pointX : x=M*B+point s.h 0 u := by
    rw [pointEq s right]
    change x=M*B+(J+(19999-u))
    unfold u a at *;omega
  have drift : e+D.s M=Clock.drift D s.h 2 := by
    have h := coeff 0 (by decide)
    rw [Nat.sub_zero] at h
    unfold Clock.drift;omega
  have g := Gate.labelPrefix D (by decide : 3 ∣ D.b-1) e M (s.h+s.h) (point s.h 0 u)
  rw [drift,← pointX] at g
  have ok : ¬3 ∣ point s.h 0 u+Clock.drift D s.h 2 := by
    rw [Nat.dvd_iff_mod_eq_zero,← g];exact fun t => unit (Nat.dvd_of_mod_eq_zero t)
  have marks := checkedMarks left right (eligibleAt s right ok)
    (D.reachRefl (Clock.drift D s.h 2) (point s.h 0 u))
  have full := Gate.chainLift D high post coeff (by decide : 1≤4) (merge s marks)
  rw [Nat.add_sub_cancel] at full
  obtain ⟨k,r⟩ := full
  refine ⟨k,?_⟩
  rw [pointX]
  change term D.b e _ k=_
  rw [Gate.termIter]
  exact r

end Classification.Decimal
