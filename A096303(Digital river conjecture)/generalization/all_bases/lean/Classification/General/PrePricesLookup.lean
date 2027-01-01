import Classification.General.PrePricesChecked
import Classification.General.PrePricesPlan

/-! Every broad row has a pair of digit lists with all the required integer inequalities, at its actual rotation period. -/
namespace Classification.General.PreFast.Prices
open Sync FastGraph
variable {b g h L n u K W B J i d m j e k r : Nat}

theorem lookup {s : Obstruction.Row} {D : Requests.Data}
    (mem : (s,D) ∈ Requests.records) (hb : 128≤s.b) :
    ∃ R x, Plan s.b (period s) R x := by
  have row : (s,D) ∈ WideWitness.broad := List.mem_filter.mpr ⟨mem,decide_eq_true hb⟩
  have test : listed s=true := List.all_eq_true.mp coverage _ row
  unfold listed at test
  obtain ⟨t,m,tag⟩ := List.any_eq_true.mp test
  obtain ⟨same,found⟩ := (Bool.and_eq_true _ _).mp tag
  obtain ⟨x,inList,key⟩ := List.any_eq_true.mp found
  have valid : check t=true := List.all_eq_true.mp checked t m
  unfold check at valid
  obtain ⟨inputs,prices⟩ := (Bool.and_eq_true _ _).mp valid
  refine ⟨t.1,x,?_⟩
  have eq : x.period=period s := beq_iff_eq.mp key
  have base : t.1.base=s.b := beq_iff_eq.mp same
  rw [← eq,← base]
  exact plan inputs (List.all_eq_true.mp prices x inList)

end Classification.General.PreFast.Prices
