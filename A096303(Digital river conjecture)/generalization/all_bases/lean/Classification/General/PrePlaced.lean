import Classification.General.PreArrival
import Classification.General.PreWindow
import Classification.General.PreHigh

/-!
The final hold is handled on the same placement on both paths. The
selected height must satisfy the release condition only when the
remaining price is strictly greater than the unit price. The other
case uses the uniform narrow estimate, even in the last block.
-/
namespace Classification.General.Physical.Pre

open FiniteEntrance SiteTiming OrderedCharge.Batch

variable {r : Obstruction.Row} {D : Requests.Data}
  {d e h x k Y m N : Nat}

abbrev Selected (r : Obstruction.Row) (D : Requests.Data) (e : Nat) : PathTest :=
  fun x k _ h Y => Observed r D e h Y x k ∧ Release r D h

theorem to_hold (hr : r ∈ Obstruction.rows) (cov : Requests.Covered r D)
    (edge : BridgeBoundary r.b e d h Y D.C) (hh : 10 ≤ h)
    (hx : Permitted e x) (cut : entryCutoff r.b d x D.C < h)
    (phase : (2^k*r.x+(x+e))%(r.b-1) = 0)
    (rev : Reverse.Bounded r.b (-D.C) ((r.b-1)*h+D.C.natAbs) (smallWidth r.b h))
    (space : smallWidth r.b h ≤ r.b^h) (thin : ∀ g < r.groups, Thin r D g N h)
    (placed : Selected r D e x k N h Y) : HoldTest (fixed r D) e h Y x k N := by
  rintro (_|j) s i lo hi missed last tag after ontime
  · omega
  by_cases two : j+1=2
  · exact Or.inl two
  have hj : 3 ≤ j+1 := by omega
  apply Classical.byContradiction
  intro bad
  have pass := (unmarked hj).mp bad
  obtain ⟨t,u,E⟩ := tag.entry
  obtain ⟨q,start,fit,inside⟩ := placed.1 (j+1) s i t u hj hi pass last tag after ontime E
  have hb := (Obstruction.row_radix hr).1
  have plan := row_preceding hr
  obtain ⟨t',u',Z⟩ := edge.first_entry (by omega) hx cut (show j+2 ≤ r.b by omega)
  have tr := edge.block_trace (by omega) (by omega) E Z rev space
  have hg : Obstruction.nextGroup r.table i < r.groups := Nat.mod_lt _ (Obstruction.row_groups hr).1
  exact missed (arrival hr cov edge hh phase E Z tr space last tag pass
    (by omega) hi start fit inside (thin _ hg) placed.2)

theorem placed (mem : (r,D) ∈ Requests.records) (hb : 128 ≤ r.b)
    (peaks : PeakBatch.Peaks r D) (speed : Speeds r D)
    (plans : Places r D e m (Selected r D e)) :
    PlacementTests (fixed r D) e m := by
  have hr := (List.of_mem_zip mem).1
  have cov := Requests.record_covered mem
  obtain ⟨n,tests⟩ := all_narrow mem hb peaks speed
  obtain ⟨R,rev⟩ := eventual_reverse_bounds (show 3 ≤ r.b by omega) D.C (k:=1) (by decide)
  apply Places.transfer (target := hold (fixed r D) e) plans (by omega)
  refine ⟨n,?_⟩
  intro N hn x k d hx phase _
  refine ⟨n+10+R+entryCutoff r.b d x D.C,?_⟩
  intro h Y hh edge ok
  have both := rev h (by omega)
  rw [Nat.div_one] at both
  exact to_hold hr cov edge (by omega) hx (by omega) phase both.1 both.2
    (tests N hn h (by omega)) ok

theorem high_pass (hr : r ∈ Obstruction.rows) (hb : 128 ≤ r.b) : High r :=
  fun i _ => PreHigh.fast_of_ge hr hb (Nat.le_refl _) i

structure Needed (r : Obstruction.Row) (D : Requests.Data) (e m : Nat) : Prop where
  windows : Windows r D
  plans : Places r D e m (Selected r D e)

theorem Needed.remaining (src : Needed r D e m) (mem : (r,D) ∈ Requests.records)
    (hb : 128 ≤ r.b) (peaks : PeakBatch.Peaks r D) (speed : Speeds r D)
    (tests : PreInv.checked = true) : Remaining r D e m :=
  src.windows.remaining mem hb speed peaks (high_pass (List.of_mem_zip mem).1 hb)
    tests (placed mem hb peaks speed src.plans)

end Classification.General.Physical.Pre
