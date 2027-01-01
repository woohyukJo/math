import Classification.General.PreImage
import Classification.General.PrePlenty
import Classification.General.PreInnerFinite

/-!
Use the cofinal inner orders before selecting the outer height.
The three conditions on a row are independent of the physical drift
and of the two starts.
-/
namespace Classification.General.Physical.Pre
open OrderedCharge.Batch

variable {r : Obstruction.Row} {D : Requests.Data} {b m e α K : Nat}

theorem select (mem : (r,D) ∈ Requests.records) (hb : 128 ≤ r.b)
    (typical : Typical r D) (ends : FiniteEnd r D) (K e : Nat) :
    ShiftControl r.b e K D.C (fun h _ => Release r D h ∧ Release r D h) := by
  obtain ⟨bad,N,c,thin,orders⟩ := plenty mem hb typical (ends.offsets mem hb) K
  refine ⟨2,3,3,Scale.center r.b,2,by decide,by decide,by decide,by decide,?_⟩
  intro d _ _
  refine ⟨1,bad,N,c,0,0,thin,?_⟩
  intro B
  obtain ⟨H,large,build⟩ := orders B
  refine ⟨H,large,?_⟩
  intro t n X Z ht _ _ _ upper _ first last cell
  rw [Nat.pow_zero,Nat.mul_one] at last
  obtain ⟨moves,amount,limit,pass⟩ := build t n X Z ht (by omega) first last cell
  exact ⟨moves,amount,limit,fun h inside safe _ _ =>
    ⟨pass h inside safe,pass h inside safe⟩⟩

structure ComparisonRow (r : Obstruction.Row) (D : Requests.Data) : Prop where
  fast : Windows r D
  typical : Typical r D
  ends : FiniteEnd r D

def Comparisons (b : Nat) :=
  ∀ r D, (r,D) ∈ Requests.records → r.b=b → ComparisonRow r D

theorem ComparisonRow.selected (row : ComparisonRow r D) (mem : (r,D) ∈ Requests.records)
    (hb : 128 ≤ r.b) (large : 6*r.b ≤ K)
    (law : ∃ T W, LocalExitLaw r.b m T W K (PreInner.price r.b)) : OpenRow r D e m := by
  obtain ⟨T,W,ok⟩ := law
  refine ⟨row.fast,Or.inr ⟨_,T,W,K,large,ok,?_⟩⟩
  intro x y _ k _ _ N
  exact ⟨N,Nat.le_refl _,select mem hb row.typical row.ends K e⟩

theorem Comparisons.source (src : Comparisons b)
    (hb : 128 ≤ b) (top : b ≤ 256) (fac : b-1=2^α*m) (odd : m%2=1)
    (peaks : ∀ r D, (r,D) ∈ Requests.records → r.b = b → PeakBatch.Peaks r D)
    (speeds : ∀ r D, (r,D) ∈ Requests.records → r.b = b → Speeds r D) : OpenBase b e m := by
  have law := PreInner.finite hb top fac odd (Nat.le_refl _) peaks speeds
  intro r D mem key
  have one := src r D mem key
  subst b
  exact one.selected mem hb (PreInner.denominator_large (by omega)) law

end Classification.General.Physical.Pre
