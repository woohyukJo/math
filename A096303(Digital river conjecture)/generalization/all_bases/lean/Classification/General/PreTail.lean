import Classification.General.PrePrices

/-!
The pre-hold label at group i is tested on the phases in the
preceding group. A zero lead is read backwards from the last input,
with one coefficient used throughout each orbit of phases.
-/
namespace Classification.General.PreTail

/-- All failures on one row can use the same lower price. When
there are no later labels, the default is never used in a proof
of failure. -/
def fee (r : Obstruction.Row) := r.table.later.flatten.head?.getD r.b

def phase (r : Obstruction.Row) (p j : Nat) :=
  2^((p+r.ell*(j+1)-j)%r.ell)*r.x%(r.b-1)

def prev (r : Obstruction.Row) (i p : Nat) : Prop :=
  p < r.ell ∧ (p+1)%r.groups=i

def low (r : Obstruction.Row) :=
  ((List.range r.ell).map (fun p => phase r p 0)).foldl
    (fun m d => if 2*d < r.b-1 then max m d else m) 0

def Inverse (r : Obstruction.Row) (a p L : Nat) : Prop :=
  ∃ v : Nat → Nat,
    (∀ j ≤ L, (v j + phase r p j)%(r.b-1) = (a-1+j)%(r.b-1)) ∧
    v 0 + digits r.b (v 0) + 1 ≤ r.b-1 + a ∧
    ∀ j < L, v (j+1) + digits r.b (v (j+1)) = v j + (r.b-1) + a + digits r.b (j+1)

def Supported (r : Obstruction.Row) (i a : Nat) : Prop :=
  ∀ p, prev r i p → Inverse r a p (80*r.b)

def Candidate (r : Obstruction.Row) (D : Requests.Data) (i a : Nat) : Prop :=
  6 ≤ a ∧ D.speed[i]?.getD 0 ≤ a ∧ a ≤ low r + 2 ∧
    (∀ p, prev r i p → phase r p 0 ≤ a ∨ r.b-1 + a ≤ 2*phase r p 0 + 1) ∧
    (Supported r i a ∨ Supported r i (a+1))

end Classification.General.PreTail
