import Classification.General.PreReduce
import Classification.Native.Through127
import Classification.Native.WideWitnessData

/-!
The common launch condition holds on all 1,142 rows. The conditional
statement below isolates the comparison and placement data still
needed in the pre-hold range. It has no new conclusion about the
larger radices unless those data are supplied.
-/
namespace Classification.Native
open General General.Physical

variable {r : Obstruction.Row} {D : Requests.Data} {b m α e : Nat}

theorem early_on_all_rows (mem : (r,D) ∈ Requests.records) :
    Launch.Early r.b D.C (AllPhases r) := by
  by_cases hb : 128 ≤ r.b
  · exact Pre.common WideWitness.tested mem hb
  have small : (r,D) ∈ Post.rows :=
    List.mem_filter.mpr ⟨mem,decide_eq_true (by change r.b ≤ 127; omega)⟩
  exact (Small.starts small).common

theorem all_launches (mem : (r,D) ∈ Requests.records) (hb : 128 ≤ r.b)
    (unit : Nat → Int) (tag : Nat → Option Nat) : Launches (Pre.choice r D unit tag) :=
  Pre.launches WideWitness.tested mem hb unit _ _

theorem from_pre_hold (hb : 128 ≤ b) (top : b ≤ 256)
    (factor : b-1=2^α*m) (odd : m%2=1) (src : Pre.Inputs b e m) :
    ExactCycles b m e :=
  Pre.classify hb top factor odd src WideWitness.tested
    (fun _ _ mem => Peak.all_peaks mem) (fun _ _ mem => Block.all_speeds mem)

end Classification.Native
