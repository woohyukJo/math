import Classification.General.PreUnitRecord
import Classification.General.PreRestart

/-!
The prefix argument needs only finite exact portions reaching half
height at arbitrarily high powers. The successful order need not be
comparable to the order of the prefix used in the input.
-/
namespace Classification.General.PreUnitLift
open Physical.Pre Matched

def SuccessAt (b : Nat) (a : Int) (s v : Nat) : Prop :=
  ∀ N : Nat, ∃ k ≥ N, ∃ x : Nat → Nat,
    x s=v ∧ ExactPortion b a s (b^k) x ∧ b^k ≤ 2*x (b^k)

abbrev Success (b : Nat) (a : Int) (v : Nat) := SuccessAt b a 0 v

def Ready (r : Obstruction.Row) (D : Requests.Data) (i m C v : Nat) : Prop :=
  Launch.Admissible r.b (unitAt r D i+m) (Group r i) 0 v →
    ∀ n, C*(v+1) ≤ r.b^n → Success r.b (unitAt r D i) (m*r.b^n+v)

def Prefixed (r : Obstruction.Row) (D : Requests.Data) (C v : Nat) : Prop :=
  ∀ i < r.groups, ∀ m : Nat, unitAt r D i+m < D.C → Ready r D i m C v

variable {b lo mid : Nat} {a : Int} {x : Nat → Nat}

/-- Pull a successful launch back through any prescribed ordinary prefix. -/
theorem pull (hb : 2 ≤ b) (ord : lo ≤ mid) (seg : ExactPortion b a lo mid x)
    (good : SuccessAt b a mid (x mid)) : SuccessAt b a lo (x lo) := by
  intro n
  obtain ⟨j,large,y,init,run,high⟩ := good (n+mid)
  have inside : mid ≤ b^j := by have := pow_grows hb j; omega
  let z (i : Nat) := if i ≤ mid then x i else y i
  have same (i) (l : mid ≤ i) : z i = y i := by
    by_cases eq : i=mid
    · subst i
      rw [show z mid=x mid from if_pos (Nat.le_refl _),init]
    exact if_neg (by omega)
  refine ⟨j,by omega,z,if_pos ord,?_,by rwa [same _ inside]⟩
  intro i l u
  by_cases early : i < mid
  · rw [show z i=x i from if_pos (Nat.le_of_lt early),
      show z (i+1)=x (i+1) from if_pos early]
    exact seg _ l early
  rw [same i (by omega),same (i+1) (by omega)]
  exact run i (by omega) u

end Classification.General.PreUnitLift
