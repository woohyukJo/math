import Classification.General.OrderedCheck
import Classification.General.RequestsInputs

/-!
An exact two-phase instance. The bound five is the speed input of the
listed b=31, representative 10 row. The kernel checks the witness without
any assumption on the rounding or convergence of the search.
-/

namespace Classification.General.OrderedCharge.Example31

def row : Obstruction.Row := ⟨31, 10, 2, 3, ⟨[[31]], [[]]⟩⟩

def input : Requests.Data :=
  ⟨31, 10, -1, none, [-1], [5], [1], [[111], [112], [113]], 0⟩

private def ten : List Nat :=
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 154456, 318906, 445793,
   565685, 611953, 656729, 700060, 741993, 782574, 821846, 859851, 896630, 932223]

private def twenty : List Nat :=
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 32259, 63476, 93687, 122922, 151215,
   178595, 205092, 230735, 255550, 279564, 302804, 325294, 347059, 368122, 388505,
   562686, 746226, 891586]

def table : Data :=
  ⟨9, 1, 4, 1000000, fun d w => (if d = 10 then ten else twenty)[w]?.getD 0⟩

theorem checked : check row table 5 = true := by decide +kernel

theorem listed : row ∈ Obstruction.rows :=
  List.mem_of_getElem? (i := 36) (by rfl)

theorem listed_input : input ∈ Requests.estimates :=
  List.mem_of_getElem? (i := 36) (by rfl)

theorem lower {g : Nat} {c : Int} (line : LinePortion.Realizes 31 c 1 (Matched.Group row g)) :
    5 ≤ c :=
  checked_lower listed checked line

theorem requested {g : Nat} {c : Int} (hg : g < row.groups)
    (line : LinePortion.Realizes row.b c 1 (Matched.Group row g)) :
    (input.speed[g]?.getD 0 : Int) ≤ c := by
  have eq : g = 0 := Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ (show g < 0+1 from hg))
  subst g
  exact lower line

end Classification.General.OrderedCharge.Example31
