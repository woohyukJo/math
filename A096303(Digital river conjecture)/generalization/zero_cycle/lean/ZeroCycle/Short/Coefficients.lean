import ZeroCycle.Short.ReverseWords
import ZeroCycle.Short.FwdBounds
namespace ZeroCycle.Short.Radix
variable (R : Radix)
local notation "D" => R.D
local notation "b" => R.b

theorem pivotRev {C : Int} {flag : Bool} {P H L U : Nat} (start : H≤P+L)
    (bound : ∀ x<P, (R.F x:Int)+C ≤ (P:Int)+L)
    (r : R.Rev (C+R.s P) L U flag) : R.Rev C H (P+U) flag := by
  intro c hc
  obtain ⟨f,h⟩ := r (c+R.s P) (by omega)
  refine ⟨fun i => P+f i,?_⟩
  intro i
  have a := h i
  dsimp only
  refine ⟨by omega,by omega,?_⟩
  intro x hx ph
  by_cases low : x<P
  · have := bound x low;omega
  let z := x-P
  have eq : P+z=x := by unfold z;omega
  have t := R.subadd P z
  rw [eq] at t
  have ready : flag=true → R.EqD z ((i:Int)-(c+R.s P)-1) := by
    intro fl
    obtain ⟨m,hx⟩ := ph fl
    obtain ⟨n,w⟩ := R.digitPhase P
    exact ⟨m-n,by rw [Int.mul_sub];omega⟩
  have w := a.2.2 z (by omega) ready
  unfold F at *
  omega

theorem powPivot {C : Int} {flag : Bool} {H L U : Nat} (a : Nat)
    (start : H ≤ b^a+L) (cap : ((D*a:Nat):Int)+C ≤ L)
    (r : R.Rev (C+1) L U flag) : R.Rev C H (b^a+U) flag := by
  apply R.pivotRev start _ (by rw [R.powSum];exact r)
  intro x hx
  have := R.lowDigits a x hx
  unfold F
  omega

theorem scaledGrowth {n j : Nat} (hj : 0<j) (h : n < b^j) :
    D*n+D+4 < b^(j+1) := by
  have t := Nat.mul_le_mul_left D h
  rw [Nat.mul_succ] at t
  have hp : 4 < b^j := by
    have := R.pow_mono hj
    rw [Nat.pow_one] at this
    have := R.large;omega
  have eq : b^j*b=D*b^j+b^j := by
    conv => lhs;rw [Nat.mul_comm];arg 1;rw [R.base]
    rw [Nat.succ_mul]
  rw [Nat.pow_succ]
  omega

def level : Nat → Nat
  | 0 => 6
  | n+1 => 2*level n+n+9

theorem levelEq (n : Nat) : level n+n+10 = 16*2^n := by
  induction n with
  | zero => decide
  | succ n ih => rw [level,Nat.pow_succ];omega

theorem alignedLarge (n : Nat) (hn : n ≤ D+1) :
    R.Rev ((n:Int)+1) R.M (b^(level n)) true := by
  induction n with
  | zero =>
    have a := R.double (by decide : 3<6)
    change 2*R.B < b^6 at a
    have := R.Blarge
    have := R.squareLarge
    exact R.revMono R.revOne.1 (by omega) (by omega) (by rw [level];omega)
  | succ n ih =>
    have l : 1 ≤ level n := by
      cases n with
      | zero => decide
      | succ n => rw [level];omega
    have d := R.low
    let j := 2*level n+2
    have size : level (n+1) < b^(n+2) := by
      have t := Nat.mul_le_mul_left 32 (Nat.pow_le_pow_left (show 2 ≤ b by have := R.large;omega) n)
      have w := Nat.mul_le_mul_left (b^n) (show 32 ≤ b^2 by change _ ≤ R.M;have := R.squareLarge;omega)
      have q := levelEq (n+1)
      rw [Nat.pow_succ] at q
      rw [Nat.pow_add]
      omega
    apply R.boost (u:=level n) (j:=j) l (by unfold j;omega) (by unfold j;rw [level];omega)
    · unfold j
      rw [Nat.mul_add D,Nat.mul_left_comm D 2]
      omega
    · have t := R.scaledGrowth (by omega : 0<n+2) size
      have q := R.pow_mono (by unfold j;rw [level];omega : n+2+1≤level (n+1)-j)
      omega
    · rw [show (n.succ:Int)+1-1=(n:Int)+1 by omega]
      exact ih (by omega)

theorem bigAligned : R.Rev ((D:Int)+2) R.M (b^(2^(D+5))) true := by
  have h := R.alignedLarge (D+1) (by omega)
  apply R.revMono h (by omega) (by omega)
  apply R.pow_mono
  have e := levelEq (D+1)
  rw [show D+5=D+1+4 by omega,Nat.pow_add]
  omega

end ZeroCycle.Short.Radix
