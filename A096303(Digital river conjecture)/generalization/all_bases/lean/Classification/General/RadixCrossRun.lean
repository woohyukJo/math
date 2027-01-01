import Classification.General.RadixCrossRecurrence

/-! Replace the last-time argument by a relation on two nonnegative integers. A group of m equal first digits gives m-1 child transitions. -/
namespace Classification.General.Radix
namespace Crossing
open Matched

variable {b k h j i m n t r u z w y F K H E L M R Q U W V N d s p q l lo hi : Nat}
  {D A π : Int} {allow : Int → Prop} {x : Nat → Nat}

def Steps (b : Nat) (D : Int) (allow : Int → Prop) : Nat → Nat → Prop
  | 0, _ => True
  | n+1, d => ∃ v y, Reaches b 0 v (D+↑d) allow ∧ y+v=d+1 ∧ Steps b D allow n y

def lead (b : Nat) (f : Nat → Nat) (i : Nat) := f i/b
def charge (b : Nat) (f : Nat → Nat) (s i : Nat) :=
  s+i-lead b f i-f i%b
def argument (b : Nat) (f : Nat → Nat) (s i : Nat) := s+i-lead b f i

namespace Profile
variable {f : Nat → Nat} (a : Profile b W M A D allow f)
include a

theorem mono (left : W≤i) (ord : i≤j) (hi : j<b) : f i≤f j := by
  induction j with
  | zero => rw [show i=0 by omega];exact Nat.le_refl _
  | succ j ih =>
    by_cases eq : i=j+1
    · rw [eq];exact Nat.le_refl _
    exact Nat.le_trans (ih (by omega) (by omega)) (a.order j (by omega) hi)

theorem sorted (left : W≤i) (ord : i≤j) (hi : j<b) :
    lead b f i≤lead b f j :=
  (Nat.le_div_iff_mul_le (by omega : 0<b)).mpr
    (Nat.le_trans (Nat.div_mul_le_self _ _) (a.mono left ord hi))

theorem nonneg (base : D≤A) (left : W≤i) (hi : i<b) :
    lead b f i+f i%b≤(A-D).toNat+i := by
  have := a.price i left hi
  unfold lead
  unfold cellPrice at this;omega

theorem constant (base : D≤A) (left : W≤i) (hi : i+n<b)
    (same : lead b f i=lead b f (i+n)) :
    Steps b D allow n (charge b f (A-D).toNat i) := by
  induction n generalizing i with
  | zero => trivial
  | succ n ih =>
    rw [show i+n.succ=i+1+n by omega] at hi same
    have first := a.sorted left (by omega : i≤i+1) (by omega)
    have last := a.sorted (by omega : W≤i+1) (by omega : i+1≤i+1+n) hi
    have rise := a.order i left (by omega)
    have pair : lead b f i=lead b f (i+1) := by omega
    have old := a.nonneg base left (by omega)
    have new := a.nonneg base (by omega : W≤i+1) (by omega)
    have cost : cellPrice b i (f i) A=D+↑(charge b f (A-D).toNat i) := by
      unfold charge cellPrice
      unfold lead at *;omega
    have next := a.child i left (by omega) pair
    rw [cost] at next
    refine ⟨_,_,next,?_,ih (i:=i+1) (by omega) hi (by omega)⟩
    have eq := Nat.div_add_mod (f i) b
    have := Nat.div_add_mod (f (i+1)) b
    unfold lead at pair
    rw [pair] at eq
    unfold charge at *
    unfold lead at *;omega

theorem end_of_group (left : W≤i) (right : i<b) :
    ∃ n, i+n<b ∧ lead b f i=lead b f (i+n) ∧
      (i+n+1=b ∨ lead b f i<lead b f (i+n+1)) := by
  have go (k : Nat) (fit : i+k<b) (same : lead b f i=lead b f (i+k)) :
      ∃ n, i+n<b ∧ lead b f i=lead b f (i+n) ∧
        (i+n+1=b ∨ lead b f i<lead b f (i+n+1)) := by
    generalize eq : b-(i+k)=m
    induction m using Nat.strongRecOn generalizing k with
    | ind m ih =>
      by_cases last : i+k+1=b
      · exact ⟨k,fit,same,.inl last⟩
      have order := a.sorted left (by omega : i≤i+k+1) (by omega)
      by_cases less : lead b f i<lead b f (i+k+1)
      · exact ⟨k,fit,same,.inr less⟩
      exact ih (b-(i+k+1)) (by omega) (k+1) (by omega)
        (by rw [← Nat.add_assoc];omega) (by omega)
  exact go 0 right rfl
end Profile
end Crossing

end Classification.General.Radix
