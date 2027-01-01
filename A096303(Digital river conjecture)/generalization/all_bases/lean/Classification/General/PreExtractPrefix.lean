import Classification.General.PreInsideJoint

/-! A single five-digit pattern supplies all the clock prefixes. Moving one unit between the tens and hundreds digits changes the prefix by b(b-1) while keeping its digit sum fixed. -/
namespace Classification.General.PreFast.Extract
open Matched
open PreResetInner (Trace)
open Sync Prices
variable {b l h g d e M v j m J L i n t u q k V : Nat}
  {A π p : Int} {z y : Nat → Int} {allow : Int → Prop}

structure Pattern (b d e v : Nat) : Prop where
  pos : 6≤v
  top : v+1≤b^5
  change : ∀ j≤5, digits b (v-j)+j=(b-d)+e+4

theorem pack (hb : 2≤b) (pos : 1≤n) (cap : n≤2*(b-1)) :
    ∃ i, 0<i ∧ i<b^2 ∧ digits b i=n := by
  let a := min (b-1) n
  let c := n-a
  have l : 0<a ∧ a<b ∧ c<b ∧ c+a=n := by unfold c a;omega
  have high := Nat.mul_le_mul_left b (show c+1≤b by omega)
  rw [Nat.mul_succ,← Nat.pow_two] at high
  refine ⟨b*c+a,by omega,by omega,?_⟩
  rw [digits_digit hb _ _ l.2.1,digits_small hb c (by omega)];omega

theorem patterns (hb : 128≤b) (fit : d<b/3) (pos : 0<u) (cap : u≤(b-1)/2)
    (digit : 1≤d) (top : e≤b-1) :
    ∃ v, ∀ j<u, Pattern b d e (v+j*stride b) := by
  have base : 2≤b := by omega
  obtain ⟨A,yes,low,price⟩ := pack base (n:=b-d+e-u) (by omega) (by omega)
  let v := b*(b*(b*A)+(u-1))+5
  refine ⟨v,?_⟩
  intro j hj
  have eq : v+j*stride b=b*(b*(b*A+j)+(u-1-j))+5 := by
    have pay : j*stride b+b*j=b*(b*j) := by
      unfold stride
      rw [← Nat.mul_assoc,Nat.mul_comm (j*(b-1)) b,← Nat.mul_add,
        ← Nat.mul_succ,show (b-1).succ=b by omega,Nat.mul_comm j b]
    unfold v
    rw [Nat.mul_add b (b*A),Nat.add_assoc (b*(b*A)),Nat.mul_add b (b*(b*A)),
      Nat.mul_add b (b*(b*A)),Nat.mul_add b (b*j),Nat.mul_sub b (u-1)]
    have := Nat.mul_le_mul_left b (by omega : j≤u-1)
    omega
  rw [eq]
  have digit3 : b*A+j<b^3 := by
    have bound := Nat.mul_le_mul_left b (show A+1≤b^2 from low)
    rw [Nat.mul_succ,← Nat.pow_succ',show Nat.succ 2=3 by rfl] at bound
    omega
  have digit4 : b*(b*A+j)+(u-1-j)<b^4 := by
    have bound := Nat.mul_le_mul_left b (show b*A+j+1≤b^3 from digit3)
    rw [Nat.mul_succ,← Nat.pow_succ',show Nat.succ 3=4 by rfl] at bound
    omega
  have bound := Nat.mul_le_mul_left b (show b*(b*A+j)+(u-1-j)+1≤b^4 from digit4)
  rw [Nat.mul_succ,← Nat.pow_succ',show Nat.succ 4=5 by rfl] at bound
  have := Nat.mul_pos (by omega : 0<b) yes
  have := Nat.mul_pos (by omega : 0<b) (by omega : 0<b*A+j)
  have := Nat.mul_pos (by omega : 0<b) (by omega : 0<b*(b*A+j)+(u-1-j))
  refine ⟨by omega,by omega,?_⟩
  intro i hi
  rw [show b*(b*(b*A+j)+(u-1-j))+5-i=b*(b*(b*A+j)+(u-1-j))+(5-i) by omega,
    digits_digit base _ (5-i) (by omega),digits_digit base _ (u-1-j) (by omega),
    digits_digit base A j (by omega)]
  omega

end Classification.General.PreFast.Extract
