import Classification.General.PreMeshBudget
import Classification.General.PreTail
import Classification.General.PreFloorUpper
import Classification.General.WideStep

/-!
One finite inequality per row, using the price already chosen for
OrderedCharge. Every coefficient up to L+2 uses the same digit cut.
The clock bound is independent of height, so there is no gap between
a short-word argument and a limiting estimate.
-/
namespace Classification.General.PreMesh
open OrderedCharge OrderedCharge.Batch

def cells (r : Obstruction.Row) (D : Requests.Data) :=
  ((PreTail.low r : Int)+4-D.floorMin).toNat

def surcharge (r : Obstruction.Row) (a : Job) := PreTail.low r + 2 + a.j - a.p

def numerics (r : Obstruction.Row) (D : Requests.Data) (a : Job) : Prop :=
  cells r D < r.b ∧ 2*(r.ell/r.groups)+2 ≤ r.b ∧
    saving r.b (cells r D) a.j (surcharge r a)

instance (r : Obstruction.Row) (D : Requests.Data) (a : Job) : Decidable (numerics r D a) := by
  unfold numerics saving
  infer_instance

def checkRow (v : Batch.Record × Job) :=
  if 128 ≤ v.1.1.b then decide (numerics v.1.1 v.1.2 v.2) else true

theorem direct : (directRecords.zip directJobs).all checkRow = true := by decide +kernel

set_option maxRecDepth 10000 in
theorem large : (largeRecords.zip largeJobs).all checkRow = true := by decide +kernel

variable {r : Obstruction.Row} {D : Requests.Data} {a : Job} {i g : Nat}

def Ready (r : Obstruction.Row) (D : Requests.Data) :=
  ∃ a : Job, Certified a ∧ fits (r,D) a = true ∧ numerics r D a

theorem matched {rs : List Batch.Record} {jobs : List Job}
    (align : Batch.aligned rs jobs = true) (done : Verified jobs)
    (all : (rs.zip jobs).all checkRow = true) (mem : (r,D) ∈ rs) (hb : 128 ≤ r.b) :
    Ready r D := by
  simp only [Batch.aligned,Bool.and_eq_true,beq_iff_eq] at align
  have hit : (r,D) ∈ (rs.zip jobs).map Prod.fst := by
    rwa [List.map_fst_zip (Nat.le_of_eq align.1)]
  obtain ⟨⟨row,a⟩,pair,eq⟩ := List.mem_map.mp hit
  change row=(r,D) at eq
  subst row
  refine ⟨a,done _ (List.of_mem_zip pair).2,List.all_eq_true.mp align.2 _ pair,?_⟩
  have valid := List.all_eq_true.mp all _ pair
  simpa only [checkRow,if_pos hb,decide_eq_true_eq] using valid

theorem ready (verified : Verified largeJobs) (mem : (r,D) ∈ Requests.records) (hb : 128 ≤ r.b) :
    Ready r D := by
  rcases partition mem with first|later|miss
  · exact matched direct_aligned directJobs_verified direct first hb
  · exact matched large_aligned verified large later hb
  exact False.elim (not_missing (by omega : 67 ≤ r.b) (other_iff.mp (List.mem_filter.mp miss).2))

theorem Ready.early (src : Ready r D) (hr : r ∈ Obstruction.rows) (i : Nat)
    (price : g ≤ PreTail.low r+2) : PreFloor.Early r i (cells r D) g := by
  obtain ⟨a,⟨H,score⟩,fit,width,_,room⟩ := src
  simp only [fits,Bool.and_eq_true,beq_iff_eq] at fit
  obtain ⟨⟨⟨⟨⟨⟨hb,hx⟩,he⟩,_⟩,_⟩,_⟩,_⟩ := fit
  have test : check r (a.table H) a.j = true := by
    simpa only [check,Job.row,hb,hx,he] using score
  have cost : (g:Int)+a.j ≤ ((a.table H).p:Int)+surcharge r a := by
    change (g:Int)+a.j ≤ (a.p:Int)+↑(PreTail.low r+2+a.j-a.p:Nat)
    omega
  obtain ⟨cert,threshold⟩ := check_sound test
  intro h depth lo hi x p _ _ init path ok tag t l u byCut
  apply Nat.lt_of_not_ge
  intro hit
  have base : 0 < r.b := Nat.lt_of_lt_of_le (by decide) cert.base
  have small : x lo < r.b^(h+1) := by
    have := Nat.pow_le_pow_right base (show h ≤ h+1 by omega)
    omega
  obtain ⟨v,left,right,big,first⟩ := WidePrice.crossing l small hit
  have step := budget cert hr threshold room cost (by omega : 1 ≤ h) (Nat.le_of_lt width)
    (Nat.le_of_lt left) (Nat.le_trans right byCut) init (path.restrict (Nat.le_refl _) (Nat.le_trans right u))
    ok (tag.restrict (Nat.le_refl _) (Nat.le_trans right u)) first
  exact Nat.not_lt.mpr big step

theorem cheap (r : Obstruction.Row) (D : Requests.Data) (price : g ≤ PreTail.low r+2) :
    (g:Int)+1-↑(cells r D) ≤ D.floorMin-1 := by
  unfold cells
  omega

end Classification.General.PreMesh
