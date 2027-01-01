import Classification.General.PreNetDescent
import Classification.General.OuterTransfer

/-! All displacements, including the terminal subtraction, grow at most linearly with the number of input digits. -/
namespace Classification.General.PreNearby.Spread

variable {b B n m e D i j k H L M N R x y w u t l : Nat} {f g : Nat → Int}
  {X Y : Nat → Nat → Int}

namespace Model
variable (P : Model b n)

private theorem digit_bound (hb : 2≤b) {p : Nat} (lim : x≤M*b^p) :
    digits b x ≤ M+b*p := by
  have pos := Nat.pow_pos (n:=p) (by omega : 0<b)
  have le : x/b^p≤M := Nat.le_of_mul_le_mul_right
    (Nat.le_trans (Nat.div_mul_le_self _ _) lim) pos
  have small := Nat.mod_lt x pos
  have eq := digits_prefix hb (x/b^p) _ _ small
  rw [Nat.mul_comm,Nat.div_add_mod] at eq
  have := digits_power_bound hb small
  have := Nat.mul_le_mul_right p (Nat.sub_le b 1)
  have := digits_le_value hb (x/b^p)
  omega

theorem extent (hb : 2≤b) (hi : i≤n+1) :
    ∃ J, ∀ p x, P.lower≤x → x≤3*b^p → ∀ j≤i,
      ((P.V j x:Int)-x).natAbs ≤ J*(p+1) := by
  induction i with
  | zero =>
    exact ⟨0,fun p x _ _ j hj => by rw [show j=0 by omega,P.base];simp⟩
  | succ i ih =>
    obtain ⟨J,z⟩ := ih (by omega)
    refine ⟨J+(3+J+b)+(P.shift i).natAbs,?_⟩
    intro p x l r j hj
    rw [Nat.add_mul,Nat.add_mul]
    by_cases e : j=i+1
    · subst j
      have g := z p x l r i (Nat.le_refl _)
      have grow : J*(p+1)≤J*b^p := Nat.mul_le_mul_left J (pow_grows hb p)
      have d := digit_bound hb (x:=P.V i x) (M:=3+J) (p:=p) (by rw [Nat.add_mul];omega)
      rw [P.step i (by omega) x l,Nat.mul_succ (3+J+b),Nat.add_mul,Nat.mul_succ (P.shift i).natAbs]
      omega
    have := z p x l r j (by omega)
    omega

def Bound (p M : Nat) := ∀ x, P.lower≤x → x≤3*b^p →
  (∀ i≤n, ((P.V i x:Int)-x).natAbs ≤ M) ∧
  (P.R x).toNat≤M ∧ (P.Y x-x).natAbs≤M

theorem bound (hb : 2≤b) :
    ∃ J, ∀ p, P.Bound p (J*(p+1)) := by
  obtain ⟨J,z⟩ := P.extent hb (Nat.le_refl _)
  refine ⟨2*J+2*P.a.natAbs+P.c.natAbs,?_⟩
  intro p x l r
  have main := z p x l r (n+1) (Nat.le_refl _)
  rw [Nat.add_mul,Nat.add_mul,Nat.mul_assoc 2 J,Nat.mul_succ (2*P.a.natAbs),
    Nat.mul_succ P.c.natAbs]
  refine ⟨fun i hi => ?_,?_⟩
  · have := z p x l r i (by omega);omega
  have := digits_le_value hb (P.R x).toNat
  unfold Y
  unfold R at *
  omega
end Model

end Classification.General.PreNearby.Spread
