import Classification.General.PreWindow

/-! A sharper row-specific price difference. The first price on a failing group is at most the largest low representative plus two. -/
namespace Classification.General.PreFast.Sync
open Matched
variable {b g k h n l m i j J V K L d w t lo hi u v R M H s q a T W C e B N U P Y X : Nat}
  {allow : Int → Prop} {p π A : Int} {x y : Nat → Nat} {f : Nat → Nat → Nat}

open Physical.Pre

def margin (r : Obstruction.Row) (D : Requests.Data) : Bool :=
  decide (25*((↑(PreTail.low r+2:Nat):Int)-D.floorMin)≤14*r.b)

set_option maxRecDepth 9000 in
theorem margins : WideWitness.broad.all (fun u => margin u.1 u.2) = true := by
  decide +kernel

theorem price_bound {r : Obstruction.Row} {D : Requests.Data}
    (mem : (r,D) ∈ Requests.records) (hb : 128≤r.b)
    (high : g≤PreTail.low r+2) : 25*((g:Int)-D.floorMin)≤14*(r.b:Int) := by
  have row : (r,D) ∈ WideWitness.broad := List.mem_filter.mpr ⟨mem,decide_eq_true hb⟩
  have test := List.all_eq_true.mp margins _ row
  change margin r D=true at test
  unfold margin at test
  have := of_decide_eq_true test
  omega

end Classification.General.PreFast.Sync
