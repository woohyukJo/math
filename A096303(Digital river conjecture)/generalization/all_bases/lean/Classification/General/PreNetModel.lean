import Classification.General.PreNetTally

/-! A fixed finite sequence of digit additions. The final digit sum is evaluated on the difference from the original input. -/
namespace Classification.General.PreNearby.Spread

variable {b B n m e D i j k H L M N x y : Nat} {f g : Nat → Int}
  {X : Nat → Nat → Int}

structure Model (b n : Nat) where
  V : Nat → Nat → Nat
  shift : Nat → Int
  lower : Nat
  base : ∀ x, V 0 x=x
  step : ∀ j ≤ n, ∀ x ≥ lower,
    (V (j+1) x:Int)=V j x+(digits b (V j x):Int)+shift j
  a : Int
  c : Int

namespace Model
variable (P : Model b n)

def R (x : Nat) := (P.V (n+1) x:Int)-x+P.a
def Y (x : Nat) := (x:Int)+P.c-P.R x-↑(digits b (P.R x).toNat)
def coeff (b n : Nat) := 4*(n+2)*b
def stable (x s : Nat) :=
  ∀ i ≤ n, ∀ t < b^s, P.V i (x+t)/b^(2*s) = P.V i x/b^(2*s)
def clean (x s : Nat) :=
  P.lower ≤ x ∧ b^s ∣ x ∧ P.stable x s ∧
  ∀ t < b^s, (P.R (x+t)).toNat/b^(2*s)=(P.R x).toNat/b^(2*s)

theorem local_digits (hb : 2 ≤ b) (same : x/b^(2*s)=y/b^(2*s)) :
    ((digits b x:Int)-digits b y).natAbs ≤ 2*(b*s) := by
  have split (w : Nat) :
      digits b (w/b^(2*s)) ≤ digits b w ∧
      digits b w ≤ digits b (w/b^(2*s))+2*(b*s) := by
    have small := Nat.mod_lt w (Nat.pow_pos (n:=2*s) (by omega : 0 < b))
    have eq := digits_prefix hb (w/b^(2*s)) _ _ small
    rw [Nat.mul_comm, Nat.div_add_mod] at eq
    have bound := digits_power_bound hb small
    have le := Nat.mul_le_mul_right (2*s) (Nat.sub_le b 1)
    rw [Nat.mul_left_comm b] at le
    omega
  have a := split x
  have d := split y
  rw [same] at a
  omega

theorem change (hb : 2 ≤ b) (hi : i ≤ n+1) (l : P.lower ≤ x) (r : P.lower ≤ y)
    (digitsClose : ∀ k < i, P.V k x/b^(2*s)=P.V k y/b^(2*s)) :
    ((P.V i x:Int)-x-((P.V i y:Int)-y)).natAbs ≤ i*(2*(b*s)) := by
  induction i with
  | zero => rw [P.base,P.base];simp
  | succ i ih =>
    have last := ih (by omega) (fun _ h => digitsClose _ (by omega))
    have step := local_digits hb (digitsClose i (Nat.le_refl _))
    rw [P.step i (by omega) x l,P.step i (by omega) y r,Nat.succ_mul]
    omega

theorem cost (le : i ≤ n+2) : i*(2*(b*s)) ≤ coeff b n*s := by
  rw [coeff,Nat.mul_assoc,Nat.mul_assoc,Nat.mul_left_comm i]
  have := Nat.mul_le_mul_right (b*s) le
  omega

theorem varying (hb : 2 ≤ b) (low : P.lower ≤ x)
    (ok : P.stable x s) (ht : i < b^s) :
    (P.R (x+i)-P.R x).natAbs ≤ (n+1)*(2*(b*s)) := by
  have val := P.change hb (Nat.le_refl _) (by omega : P.lower ≤ x+i) low
    (s:=s) (fun k hk => ok k (by omega) i ht)
  unfold R;omega

theorem motion (hb : 2 ≤ b) (ok : P.clean x s) (ht : i < b^s) :
    (P.Y (x+i)-(P.Y x+i)).natAbs ≤ coeff b n*s := by
  have := P.varying hb ok.1 ok.2.2.1 ht
  have := local_digits hb (ok.2.2.2 i ht)
  have fee := cost (s:=s) (b:=b) (n:=n) (Nat.le_refl _)
  rw [Nat.succ_mul] at fee
  unfold Y;omega

theorem identity (l : P.lower ≤ x) :
    P.R x = P.a+total P.shift (n+1)+digits b x+
      total (fun i => (digits b (P.V (i+1) x):Int)) n := by
  have main (k : Nat) (small : k ≤ n) :
      (P.V (k+1) x:Int)-x=total P.shift (k+1)+digits b x+
        total (fun i => (digits b (P.V (i+1) x):Int)) k := by
    induction k with
    | zero => rw [P.step 0 (by omega) _ l,P.base];simp [total];omega
    | succ k ih =>
      have := ih (by omega)
      rw [P.step (k+1) small _ l,total]
      simp only [total] at *
      omega
  have := main n (Nat.le_refl _)
  unfold R;omega
end Model

end Classification.General.PreNearby.Spread
