import Classification.General.GroupData

/-! Reverse-time estimate used by the recovery of a high carry.
The signed lift can decrease an exact output by a multiple of b-1.
There is no phase assumption on a clock past the final output. -/
namespace Classification.General.RevBlock

def Portion (r : Obstruction.Row) (A : Int) (lo hi : Nat) (f : Nat → Nat) : Prop :=
  ∃ i : Nat,
    (∀ t, lo ≤ t → t < hi →
      (f (t+1) : Int) ≤ Chart.positive r.b (-A) (hi-1-t) (f t)) ∧
    (∀ t, lo ≤ t → t < hi →
      (f (t+1) : Int) % ↑(r.b-1) =
      Chart.positive r.b (-A) (hi-1-t) (f t) % ↑(r.b-1)) ∧
    (∀ t, lo ≤ t → t < hi →
      ((f t : Int) - ↑(hi-1-t : Nat) - A + 1) % ↑(r.b-1) =
      (-(↑(2^(i+t)*r.x : Nat) : Int)) % ↑(r.b-1))

def beta (b : Nat) := if b < 32 then 975 else 990

def Estimate (r : Obstruction.Row) (A : Int) (E K : Nat) : Prop :=
  ∀ {lo hi : Nat} {f : Nat → Nat},
    f lo ≤ K+r.b → lo ≤ hi → hi-lo ≤ K+E → Portion r A lo hi f →
      1000*f hi < beta r.b*r.b*K

end Classification.General.RevBlock
