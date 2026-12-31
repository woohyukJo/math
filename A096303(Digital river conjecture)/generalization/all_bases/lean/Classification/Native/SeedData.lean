import Classification.General.SeedCover
import Classification.Native.UnitData
import Classification.Native.SeedPart0
import Classification.Native.SeedPart1
import Classification.Native.SeedPart2
import Classification.Native.SeedLongCheck

/-! The seed and its propagation are checked on all marked rows.
The groupwise early-exit comparisons still enter the endpoint proof. -/
namespace Classification.Native
open General General.Physical.Post

theorem Seed.checked : SeedEval.roster.all SeedEval.begins = true := by
  rw [SeedEval.roster,List.all_append,List.all_append,Seed.ok0,Seed.ok1,Seed.ok2]
  rfl

namespace Post

variable {b m α e x y : Nat} {r : Obstruction.Row} {D : Requests.Data}

theorem seeds (mem : (r,D) ∈ rows) : WideSeeds r D :=
  fun _ hi use width => SeedEval.seed UnitWord.checked Seed.checked Seed.suffixes Seed.long127
    mem hi use width

theorem wide_units (mem : (r,D) ∈ rows) : WideUnits r D := by
  have loss := (seeds mem).losses mem Peak.checked OrderedCharge.largeJobs_verified UnitWord.checked
  exact loss.units mem (peaks r.b _ _ mem rfl) (Block.all_speeds (List.mem_filter.mp mem).1)

theorem via_starts (hb : 11 ≤ b) (upper : b ≤ 127)
    (factor : b-1=2^α*m) (odd : m%2=1) (S : ForBase b Starts)
    (hx : Permitted e x) (hy : Permitted e y) :
    Meet b e x y ↔ ∃ n, (x+e)%m = 2^n*(y+e)%m :=
  via_seeds hb upper factor odd S (fun _ _ mem _ => seeds mem) hx hy

end Post
end Classification.Native
