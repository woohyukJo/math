import Classification.General.PreMeshRotation
import Classification.General.PreFloor
import Classification.General.PreLocal

/-!
A hit on the stabilized first-price list supplies a short witness at
every phase. Only the existing peak and ordered-price certificates are
used. The fixed mesh is 24, and the bound on the initial word height
is independent of the stabilization threshold.
-/
namespace Classification.General.PreMesh
open Matched OrderedCharge.Batch

variable {r : Obstruction.Row} {D : Requests.Data} {i g h lo hi N L U : Nat}
    {p : Int} {x : Nat → Nat} {P : PreTerminal.Mark → Prop}

theorem Ready.stage (src : Ready r D)
    (checked : PeakBatch.parts.all PeakBatch.Part.test = true)
    (mem : (r,D) ∈ Requests.records) (hb : 128 ≤ r.b) (idx : i < r.groups)
    (price : g ≤ PreTail.low r+2) (hh : 17 ≤ h) :
    PreFloor.Stage r (PreFloor.whole r) i 17 h g := by
  have hr := row_mem mem
  have first := src.early hr i price
  obtain ⟨_,_,_,fit,_⟩ := src
  have upper := PreTail.low_bound (by omega : 3 ≤ r.b)
  exact ⟨PreFloor.from_checked checked mem hb idx fit (by omega) (cheap r D price) first,hh⟩

theorem Ready.launch (src : Ready r D) (hr : r ∈ Obstruction.rows)
    (stage : PreFloor.Stage r (PreFloor.whole r) i 17 24 g)
    (event : PreFloor.Hit r (PreFloor.whole r) i 24 g p lo hi x) : Words r.b g (Group r i) := by
  intro y ok
  obtain ⟨l,low,small,matchTag⟩ := src.rotate hr event.ok ok
  obtain ⟨u,v,f,order,after,stop,init,run,_,phase,under,hit⟩ :=
    stage.suffix event low (by omega)
  unfold Word
  rw [mesh_fixed (Obstruction.row_radix hr).2.1]
  exact ⟨l,u,v,f,low,small,order,after,stop,init,run,retag phase matchTag,under,hit⟩

theorem Ready.project (src : Ready r D)
    (checked : PeakBatch.parts.all PeakBatch.Part.test = true)
    (mem : (r,D) ∈ Requests.records) (hb : 128 ≤ r.b) (idx : i < r.groups)
    (price : g ≤ PreTail.low r+2) (hh : 24 ≤ h)
    (event : PreFloor.Hit r (PreFloor.whole r) i h g p lo hi x) : Words r.b g (Group r i) := by
  have stage := src.stage checked mem hb idx price (by omega : 17 ≤ h)
  obtain ⟨_,_,_,short,_,_⟩ := stage.down (by decide : 17 ≤ 24) hh event
  exact src.launch (row_mem mem) (src.stage checked mem hb idx price (by decide)) short

theorem fits {b : Nat} (hb : 2 ≤ b) (L : Nat) :
    ∃ H, ∀ k ≥ H, PreTerminal.entry b L k+9*b ≤ b^(k-1) := by
  obtain ⟨N,large⟩ := affine_pow hb ((L+1)*b) ((L+1)*(b*3+1)+9*b)
  refine ⟨N+1,?_⟩
  intro k hk
  obtain ⟨v,rfl⟩ := Nat.exists_eq_add_of_le' (show 1 ≤ k by omega)
  have bound := large v (by omega)
  unfold PreTerminal.entry
  rw [Nat.add_sub_cancel,show v+1+2=v+3 by omega,Nat.mul_add b v,Nat.add_assoc (b*v),
    Nat.mul_add (L+1),← Nat.mul_assoc,Nat.add_assoc]
  exact Nat.le_of_lt bound

theorem of_hit (verified : Verified largeJobs)
    (checked : PeakBatch.parts.all PeakBatch.Part.test = true)
    (mem : (r,D) ∈ Requests.records) (hb : 128 ≤ r.b) (idx : i < r.groups)
    (price : g ≤ PreTail.low r+2)
    (fixed : PreTag.Fixed r.b g (Group r i) L U N P)
    (hit : ∃ c, P c ∧ c.miss=0) : Words r.b g (Group r i) := by
  obtain ⟨H,space⟩ := fits (by omega : 2 ≤ r.b) L
  let k := H+N+24
  obtain ⟨c,listed,zero⟩ := hit
  obtain ⟨_,lo,hi,x,p,init,path,allowed,tag,mark⟩ :=
    (fixed.same k (by unfold k;omega) c).mp listed
  have clock := mark.clock
  have high := mark.value
  have small := space k (by unfold k;omega)
  exact (ready verified mem hb).project (h:=k) (lo:=lo) (hi:=hi) (x:=x) (p:=p)
    checked mem hb idx price (by unfold k;omega)
    ⟨mark.ord,by omega,path,allowed,tag,by omega,by unfold PreFloor.whole;omega,mark.below,by omega⟩

theorem from_failure (verified : Verified largeJobs)
    (checked : PeakBatch.parts.all PeakBatch.Part.test = true)
    (mem : (r,D) ∈ Requests.records) (hb : 128 ≤ r.b)
    (speed : Speeds r D) (idx : i < r.groups) (fail : ¬Physical.Pre.Pass r D i)
    (records : Physical.Pre.FastRecords r D i (Physical.Pre.fastAt r D i) L U N P) :
    Words r.b (Physical.Pre.fastAt r D i) (Group r i) := by
  have high := Physical.Pre.high_pass (row_mem mem) hb
  have price := (Physical.Pre.first_of_failure mem hb speed high idx fail).1
  exact of_hit verified checked mem hb idx price records.fixed records.hit

end Classification.General.PreMesh
