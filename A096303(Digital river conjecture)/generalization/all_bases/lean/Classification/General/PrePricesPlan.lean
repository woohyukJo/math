import Classification.General.PrePricesTerms

/-! Separate the finite comparison tests from the use of the graph. The total length counts both ends of each interval of reset heights. -/
namespace Classification.General.PreFast.Prices
open Sync FastGraph
variable {b g h L n u K W B J i d m j e k r : Nat}

structure Plan (b u : Nat) (R : Row) (x : Choice) : Prop where
  pos : 0<u
  top : u≤(b-1)/2
  outer : Outer b u x.outerCount x.depth x.bins x.weight
  inner : ∀ i<x.innerCount, let c := get R.inside i
    InnerDigit b (i+5) c.clock c.cap c.extra ∧ 10*(x.paid+(i+5+2)+4)+3*b≤10*(b-5)
  depth : x.paid≤FastGraph.depth b
  split : u<x.paid ∨ (u<2*x.paid ∧ 60+3*b≤10*(u-Nat.gcd u (b-1)))
  margin : b*(b-1)*u<x.depth*x.weight*length R x.innerCount

theorem plan {R : Row} {x : Choice} (valid : R.valid=true) (check : x.valid R=true) :
    Plan R.base x.period R x := by
  unfold Row.valid at valid
  simp only [Bool.and_eq_true] at valid
  unfold Choice.valid at check
  simp only [Bool.and_eq_true,decide_eq_true_eq] at check
  obtain ⟨⟨⟨pos,top,large,depth,fee,small,paid,split,gap⟩,slots⟩,digits⟩ := check
  refine ⟨pos,top,⟨depth,fee,?_⟩,?_,paid,split,gap⟩
  · intro i hi
    have ok := List.all_eq_true.mp valid.1 i (List.mem_range.mpr (Nat.lt_of_lt_of_le hi large))
    have enough := List.all_eq_true.mp slots i (List.mem_range.mpr hi)
    have := of_decide_eq_true enough
    exact ⟨_,_,_,outer_ok ok,this.1,this.2⟩
  intro i hi
  have ok := List.all_eq_true.mp valid.2 i (List.mem_range.mpr (Nat.lt_of_lt_of_le hi small))
  have enough := List.all_eq_true.mp digits i (List.mem_range.mpr hi)
  exact ⟨inner_ok ok,of_decide_eq_true enough⟩

end Classification.General.PreFast.Prices
