import Classification.General.PreChainDensity
import Classification.General.PreWrapAgreement

/-! Select an outer height and a digit simultaneously for one prescribed phase. The inner count can be supplied for that phase alone. -/
namespace Classification.General.PreFast.Chain

variable {α β : Type} {P Q : α → Prop} {S : β → Prop} {R : α → β → Prop}
  {k m n t K H B N i j l u : Nat}

open PreNearby.Spread
variable {b A D E g M C J : Nat} {V z : Nat → Nat}

open Sync
variable {allow : Int → Prop} {Digs : Nat → Prop}

def Inner (b g M : Nat) (allow : Int → Prop) (π : Int) (Digs : Nat → Prop) (h : Nat) :=
  ∀ d, Digs d → Unison b h d g M allow π

def Usable (b g M : Nat) (allow : Int → Prop) (π : Int)
    (Digs : Nat → Prop) (l h : Nat) :=
  b^(l+1)≤2*h ∧ Inner b g M allow π Digs h

structure Cover (b g M : Nat) (allow : Int → Prop) (Digs : Nat → Prop)
    (z : Nat → Nat) (u A D E C H : Nat) : Prop where
  digits : ∀ d, Digs d → 1≤d ∧ delay b d<b
  margin : D*u<A*E
  outer : ∀ h≥H, z h<A → ∀ π, allow π → ∃ d, Digs d ∧ EndsLate b h d g allow π
  inner : ∀ l≥H, z l≤u → ∀ π, allow π →
    E*b^(l+1)≤D*count (Usable b g M allow π Digs l) (b^(l+1))+C

theorem select (hb : 2≤b) (bill : Budget V z u H)
    (cover : Cover b g M allow Digs z u A D E C H) : Select b g M allow := by
  intro B
  let cost := A*C+D*(A*H+V H)
  obtain ⟨N,choose⟩ := bill.order hb (H+B+cost)
  refine ⟨N+H,?_⟩
  intro n hn π ok
  obtain ⟨l,large,low,high,sparse⟩ := choose n (by omega)
  have := pow_grows hb (l+1)
  have tall : A*C+D*(A*H+V H)<b^(l+1) := by unfold cost at large;omega
  obtain ⟨h,cap,⟨space,inner⟩,hit⟩ := bill.overlap cover.margin tall
    (cover.inner l (by omega) sparse π ok)
  obtain ⟨d,digit,last⟩ := cover.outer h (by omega) (by omega) π ok
  have enough := Nat.mul_le_mul (by omega : B≤b^(l+1)) (by omega : h+1≤b^(l+1))
  rw [← Nat.pow_add,← Nat.two_mul] at enough
  have bound := Nat.le_trans enough (Nat.pow_le_pow_right (by omega) high)
  obtain ⟨lo,hi⟩ := cover.digits d digit
  exact ⟨h,d,by omega,bound,lo,hi,last,inner d digit⟩

theorem select_graph {G : Nat → Graph α} (hb : 2≤b)
    (edges : ∀ i≥H, Link (G i) (G (i+1)) K u)
    (cover : Cover b g M allow Digs (fun i => (G i).loss K) u A D E C H) :
    Select b g M allow :=
  select hb (budget edges) cover

end Classification.General.PreFast.Chain
