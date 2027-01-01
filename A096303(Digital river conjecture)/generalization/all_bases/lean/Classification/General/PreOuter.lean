import Classification.General.PreOuterRun
import Classification.General.PreOuterImage
import Classification.General.PreSecond

/-! Combine the possible terminal heights on each passing group before choosing the physical height. -/
namespace Classification.General.Physical.Pre.Outer
open PreLong Launch Matched GroupTiming SiteTiming

variable {r : Obstruction.Row} {D : Requests.Data}
  {b H h L v j q i t T K N g m k n w s u d C : Nat} {A p : Int}
  {X : Nat → Int} {x : Nat → Nat} {allow : Int → Prop}
variable {a : Int} {wds : Nat → Nat → Nat}

def Images (r : Obstruction.Row) (D : Requests.Data) (n : Nat) :=
  ∃ B N, ∀ l H, N ≤ l → N ≤ H → Scale.Good r.b l H →
    ∃ xs : List Nat, xs.length ≤ B ∧ (∀ w ∈ xs, w < pivotHeight r.b H) ∧
    ∀ i < n, Pass r D i → ∀ h, Scale.Strip r.b H h → ∀ k x,
      Run r.b H (fastAt r D i) (Scale.L r.b H h) k D.floorMin (Group r i) x →
      x k (r.b^H) ∈ xs ∧ Scale.L r.b H h + r.b ≤ x k (r.b^H)

theorem images_all (mem : (r,D) ∈ Requests.records) (hb : 128 ≤ r.b)
    (peaks : PeakBatch.Peaks r D) (prices : OrderedCharge.Batch.Speeds r D)
    (hn : n ≤ r.groups) : Images r D n := by
  induction n with
  | zero => exact ⟨0,0,fun _ _ _ _ _ => ⟨[],by simp,by simp,by intro i hi;omega⟩⟩
  | succ n ih =>
    obtain ⟨B,N,earlier⟩ := ih (by omega)
    by_cases active : Pass r D n
    · obtain ⟨K,src⟩ := estimates_short mem hb peaks prices hn active
      obtain ⟨B',N',new⟩ := uniform_image src
      refine ⟨B+B',N+N',?_⟩
      intro l H hl hH good
      obtain ⟨xs,nx,tx,old⟩ := earlier l H (by omega) (by omega) good
      obtain ⟨ys,ny,ty,cur⟩ := new l H (by omega) (by omega) good
      refine ⟨xs++ys,by rw [List.length_append];omega,?_,?_⟩
      · intro w hw
        exact (List.mem_append.mp hw).elim (tx w) (ty w)
      intro i hi pass h strip k x run
      by_cases last : i=n
      · subst i
        obtain ⟨inside,low⟩ := cur _ k x run
        exact ⟨List.mem_append_right _ inside,low⟩
      obtain ⟨inside,low⟩ := old i (by omega) pass h strip k x run
      exact ⟨List.mem_append_left _ inside,low⟩
    refine ⟨B,N,?_⟩
    intro l H hl hH good
    obtain ⟨xs,nx,tx,old⟩ := earlier l H hl hH good
    refine ⟨xs,nx,tx,?_⟩
    intro i hi pass
    have ne : i ≠ n := by rintro rfl; contradiction
    exact old i (by omega) pass

theorem finite_end (mem : (r,D) ∈ Requests.records) (hb : 128 ≤ r.b)
    (peaks : PeakBatch.Peaks r D) (prices : OrderedCharge.Batch.Speeds r D) :
    FiniteEnd r D := by
  have hr := (List.of_mem_zip mem).1
  obtain ⟨B,N,all⟩ := images_all mem hb peaks prices (Nat.le_refl _)
  obtain ⟨F,levels⟩ := floor_ready hb
  have each (i : Fin r.groups) : ∃ K, LinearPeak r.b D.floorMin K
      (Group r (Obstruction.nextGroup r.table i.val)) := by
    have next : Obstruction.nextGroup r.table i.val < r.groups :=
      Nat.mod_lt _ (Obstruction.row_groups hr).1
    obtain ⟨K,info⟩ := estimates mem hb peaks prices next
    exact ⟨K,info.peak⟩
  obtain ⟨M,cap⟩ := fin_bound (fun i => Classical.choose (each i)*(r.b+1))
  refine ⟨B,N+F+M+10+D.C.natAbs+r.b,?_⟩
  intro l H hl hH scale
  obtain ⟨xs,count,under,images⟩ := all l H (by omega) (by omega) scale
  refine ⟨xs,count,under,?_⟩
  intro h strip i hi pass j q T _ top start fit inside early X path init bound
  obtain ⟨_,large,budget⟩ := levels H (by omega) h strip
  let idx : Fin r.groups := ⟨i,hi⟩
  let K := Classical.choose (each idx)
  have width : K*(r.b+1) ≤ M := cap idx
  have R := prepare (K:=K*(r.b+1)) hb strip (by omega) large
  have := strip.after
  obtain ⟨_,est⟩ := estimates mem hb peaks prices hi
  obtain ⟨n,x,run,eq⟩ := build mem hi est (Classical.choose_spec (each idx)) R strip
    (by omega) budget top start fit inside early path init bound
  obtain ⟨yes,low⟩ := images i hi pass h strip n x run
  exact ⟨_,yes,low,eq⟩

end Classification.General.Physical.Pre.Outer
