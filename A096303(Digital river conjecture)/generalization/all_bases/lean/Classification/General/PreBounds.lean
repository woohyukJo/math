import Classification.General.PreCuts
import Classification.General.PrePlaced

/-!
Normalize the three required estimates at one group and locate
the clock in its leading cell. The coefficient immediately after
dropping that cell prefix is still between the common floor and C.
-/
namespace Classification.General.Physical.Pre
open SiteTiming GroupTiming OrderedCharge.Batch Matched LinePortion

variable {r : Obstruction.Row} {D : Requests.Data} {i h j T q K : Nat}

/-- No existence of a first line at the high barrier is assumed. -/
structure Estimates (r : Obstruction.Row) (D : Requests.Data) (i K : Nat) : Prop where
  peak : LinearPeak r.b D.floorMin K (Group r i)
  price : ∀ c, Realizes r.b c 1 (Group r i) → (fastAt r D i:Int) ≤ c
  span : 5*((fastAt r D i:Int)-D.floorMin) ≤ 3*r.b
  high : fastAt r D i ≤ r.b
  low : 6 ≤ fastAt r D i
  gap : D.C+6 ≤ (fastAt r D i:Int)
  band : D.floorMin ≤ D.C

theorem estimates (mem : (r,D) ∈ Requests.records) (hb : 128 ≤ r.b)
    (peaks : PeakBatch.Peaks r D) (prices : Speeds r D) (hi : i < r.groups) :
    ∃ K, Estimates r D i K := by
  have hr := (List.of_mem_zip mem).1
  have cov := Requests.record_covered mem
  obtain ⟨K,top⟩ := peaks i hi
  have linear : LinearPeak r.b (localFloor D i) K (Group r i) := linear_of_top hr top
  have floor := min_le_floor cov hi
  obtain ⟨barrier,span⟩ := speed_ceiling mem hb hi
  have half := PreTail.low_bound (by omega : 3 ≤ r.b)
  have speed := fast_spec prices hi
  have raw := local_speed mem hb hi
  have pos := (room mem hb).1
  obtain ⟨a,eq⟩ := Option.isSome_iff_exists.mp (has_cap mem hb)
  have wide := (cov.broad _ eq).1
  unfold Requests.Broad at wide
  refine ⟨K,?_,speed.2.1,span,by omega,by omega,by omega,by omega⟩
  intro c p lo hi x cheap
  exact linear (by omega : c ≤ localFloor D i-1)

theorem leading (hr : r ∈ Obstruction.rows) (cov : Requests.Covered r D)
    (size : h^3 < r.b^(h-1))
    (lo : j*r.b^(h-1) < T) (hi : T ≤ time r D j i*r.b^(h-1)+h^3)
    (bound : T < r.b^h) (hh : 1 ≤ h) :
    ∃ q, j ≤ q ∧ q < r.b ∧ q*r.b^(h-1) ≤ T ∧ T < (q+1)*r.b^(h-1) ∧
      D.floorMin ≤ D.C+j-q ∧ D.C+j-q ≤ D.C := by
  let Q := r.b^(h-1)
  have pos : 0 < Q := Nat.lt_of_le_of_lt (Nat.zero_le _) size
  let q := T/Q
  have left : q*Q ≤ T := by rw [Nat.mul_comm]; exact Nat.mul_div_le T Q
  have right : T < (q+1)*Q := by
    rw [Nat.succ_mul]
    have high := Nat.mod_lt T pos
    have split := Nat.div_add_mod T Q
    rw [Nat.mul_comm Q] at split
    unfold q; omega
  have first : j ≤ q := Nat.le_div_iff_mul_le pos |>.mpr (Nat.le_of_lt lo)
  have full : r.b^h = r.b*Q := by
    rw [← Nat.pow_succ',show (h-1).succ=h by omega]
  have less : q < r.b := Nat.lt_of_mul_lt_mul_right (Nat.lt_of_le_of_lt left (by rwa [← full]))
  have last : q ≤ time r D j i := by
    have lt : q*Q < (time r D j i+1)*Q := by rw [Nat.succ_mul]; unfold Q at *; omega
    exact Nat.le_of_lt_succ (Nat.lt_of_mul_lt_mul_right lt)
  have prev : D.floorMin ≤ post r D j i := by
    rw [post]
    split
    · exact Int.le_refl _
    exact min_le_floor cov (Nat.mod_lt _ (Obstruction.row_groups hr).1)
  have := time_sub (j:=j) (i:=i) hr cov
  exact ⟨q,first,less,left,right,by omega,by omega⟩

end Classification.General.Physical.Pre
