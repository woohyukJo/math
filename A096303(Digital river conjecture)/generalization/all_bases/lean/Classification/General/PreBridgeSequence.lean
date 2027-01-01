import Classification.General.PreBridgeMiss

/-! Any prescribed finite list of signed shifts defines a model above a fixed threshold. All later interval estimates are uniform in the input. -/
namespace Classification.General.PreBridge
open PreUnitRecord PreUnitLift PreTerminal PreTag Matched

variable {b k L U N M w j n t s u lo hi z : Nat} {allow : Int → Prop} {a p : Int}
  {P : Mark → Prop} {c d : Mark} {x : Nat → Nat}

open PreNearby
variable {m v : Nat}

open Spread
variable {r e H D i : Nat} {T : Model b n} {f : Nat → Int}

def drive (b : Nat) (f : Nat → Int) : Nat → Nat → Nat
  | 0,v => v
  | i+1,v => (↑(inc b (drive b f i v))+f i).toNat

theorem onset (b n : Nat) (f : Nat → Int) :
    ∃ A, ∀ v≥A, ∀ j≤n, (drive b f (j+1) v:Int)=↑(inc b (drive b f j v))+f j := by
  have aux (i : Nat) : ∃ C, ∀ v : Nat, v ≤ drive b f i v+C := by
    induction i with
    | zero => exact ⟨0,fun v => Nat.le_refl _⟩
    | succ i ih =>
      obtain ⟨C,h⟩ := ih
      refine ⟨C+(f i).natAbs,fun v => ?_⟩
      have := h v
      rw [drive];unfold inc;omega
  induction n with
  | zero =>
    refine ⟨(f 0).natAbs,?_⟩
    intro v h j hj
    rw [show j=0 by omega]
    change (↑(↑(inc b v)+f 0).toNat:Int)=↑(inc b v)+f 0
    exact Int.toNat_of_nonneg (by unfold inc;omega)
  | succ n ih =>
    obtain ⟨A,prior⟩ := ih
    obtain ⟨C,g⟩ := aux (n+1)
    refine ⟨A+C+(f (n+1)).natAbs,?_⟩
    intro v h j hj
    by_cases e : j=n+1
    · subst j
      have := g v
      rw [drive,Int.toNat_of_nonneg (by unfold inc;omega)]
    exact prior v (by omega) j (by omega)

def offset (b n gain : Nat) (a : Int) :=
  2+a+↑(inc b gain)+↑(digits b n)
def shifts (b n m : Nat) (a : Int) (j : Nat) : Int :=
  if j<n then ↑m-a-↑(digits b (n-1-j)) else ↑m

structure Fits (T : Model b n) (m gain : Nat) (a : Int) : Prop where
  step : T.shift=shifts b n m a
  diff : T.a=1-a-offset b n gain a
  base : T.c=offset b n gain a+a-3

theorem model (b n m gain : Nat) (a : Int) : ∃ T : Model b n, Fits T m gain a := by
  obtain ⟨A,h⟩ := onset b n (shifts b n m a)
  refine ⟨⟨drive b (shifts b n m a),shifts b n m a,A,fun _ => rfl,?_,
    1-a-offset b n gain a,offset b n gain a+a-3⟩,rfl,rfl,rfl⟩
  intro j hj v hv
  rw [h v hv j hj,inc,Int.ofNat_add]

theorem growth (hb : 2≤b) (T : Model b n) :
    ∃ H, ∀ v≥H, T.lower≤v ∧ (↑v:Int)≤2*T.Y v ∧ ∀ i≤n, T.V i v≤2*v := by
  obtain ⟨J,bound⟩ := T.bound hb
  obtain ⟨A,large⟩ := affine_pow hb (2*J) (4*J)
  refine ⟨b^A+T.lower,?_⟩
  intro v h
  obtain ⟨j,hj,l,u⟩ := Model.bracket hb (by omega : b^A≤v)
  have small : 2*(J*(j+1+1))<b^j := by
    have := large j hj
    rw [Nat.mul_assoc] at this
    rw [Nat.mul_succ,Nat.mul_succ J j];omega
  have top := bound (j+1) v (by omega) (by omega)
  have := top.2.2
  refine ⟨by omega,by omega,fun i hi => ?_⟩
  have := top.1 i hi
  omega

end Classification.General.PreBridge
