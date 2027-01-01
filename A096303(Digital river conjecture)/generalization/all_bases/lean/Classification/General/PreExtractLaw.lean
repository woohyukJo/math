import Classification.General.PreExtractPair

/-! The inner comparison at every selected reset interval. This discharges the last row hypothesis for the four-word argument. -/
namespace Classification.General.PreFast.Extract
open Matched
open PreResetInner (Trace)
open Sync Prices
variable {b l h g d e M v j m J L i n t u q k V : Nat}
  {A π p : Int} {z y : Nat → Int} {allow : Int → Prop}

open FastGraph Physical.Pre
variable {r : Obstruction.Row} {D : Requests.Data}
  {F Y : PreTerminal.Mark → Prop} {x : Choice} {R : Row}
  {B T W N U H K : Nat}

theorem inner (hr : r ∈ Obstruction.rows) (hb : 128≤r.b)
    (cfg : PreTrack.Price r.b g (g+1)) (span : 25*((g:Int)-D.floorMin)≤14*(r.b:Int))
    (step : Jump r.b (period r))
    (records : FastRecords r D i g U K H F) (first : First r i g)
    (table : PreNext.Table r i (g+1) T W N Y)
    (merge : ∃ n, ∀ h≥n, Merges r.b (g+1) (Group r i) h)
    (mesh : PreMesh.Words r.b g (Group r i))
    (plan : Plan r.b (period r) R x) (M : Nat) :
    InnerLaw r.b g U (period r) M (Group r i) R x := by
  have gap : 5*((g:Int)-D.floorMin)≤3*(r.b:Int) := by omega
  have high := cfg.high
  have layers := setups hr gap cfg mesh records first table
  obtain ⟨A,ready⟩ := bounds hb (records.stage H (Nat.le_refl _)).peak span layers merge
  obtain ⟨B,live⟩ := rules hr hb gap (by omega) records first
  obtain ⟨C,wide⟩ := long hb M
  refine ⟨A+B+C+N+8,?_⟩
  intro l big loss k idx h limit chosen π ok outer _
  have interval := (plan.inner k idx).1
  have ht := interval.high hb chosen
  obtain ⟨L,eq,pos⟩ := chosen
  have scale : Scale r.b l h (k+5) g M L :=
    ⟨hb,cfg.top,wide l (by omega),interval.min,interval.top,cfg.high,
      ht,limit,eq,interval.span hb pos⟩
  have fit := scale.wide
  have norm := ready l (by omega)
  have rot : Rotates (r.b^(l+1)) (Group r i) := rotates_group hr (by omega) i
  obtain ⟨v,all⟩ := patterns hb interval.top plan.pos plan.top (by omega)
    (Nat.sub_le (r.b-1) outer)
  intro z y one two firstTag secondTag
  obtain ⟨p,pok,left,right⟩ := both hr (by omega) one two firstTag secondTag
  have key : PreTag.roll r.b (r.b^(h-1)) p=π%↑(r.b-1) :=
    (left _ (Nat.sub_le _ _) (Nat.le_refl _)).symm.trans firstTag
  apply Classical.byContradiction
  intro fail
  apply combined hr ok step interval pos norm (live _ (by omega)) table (by omega)
    (plan.inner k idx).2 plan.depth plan.split loss v
  intro j u
  have w := all j u
  exact ⟨_,_,scale.pair w one two norm.setup rot pok left right key,
    fun hit => fail (scale.follow w one two hit)⟩

theorem intervals (mem : (r,D) ∈ Requests.records) (hb : 128≤r.b)
    (speed : OrderedCharge.Batch.Speeds r D) : Intervals r D := by
  intro i hi _ first top U K H F records T W N Y table merge words M R x a
  have hr := (List.of_mem_zip mem).1
  have := PreTail.low_bound (by omega : 3≤r.b)
  have := (fast_spec speed hi).1
  have := local_speed mem hb hi
  have := (room mem hb).1
  have price : PreTrack.Price r.b (fastAt r D i) (fastAt r D i+1) :=
    ⟨hb,(Obstruction.row_radix hr).2.1,by omega,by omega,by omega,by omega⟩
  exact inner hr hb price (price_bound mem hb top) (jump mem hb)
    records first table merge words a M

theorem windows (mem : (r,D) ∈ Requests.records) (hb : 128≤r.b)
    (speed : OrderedCharge.Batch.Speeds r D) : PreFast.Windows r D :=
  Prices.windows mem hb speed (intervals mem hb speed)

end Classification.General.PreFast.Extract
