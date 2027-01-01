import Classification.General.PreBridgeProtect

/-! A stable mark supplies a successful ordinary launch whenever the local height at clock one or two is at least the order. -/
namespace Classification.General.PreBridge
open PreUnitRecord PreUnitLift PreTerminal PreTag Matched

variable {b k L U N M w j n t s u lo hi z : Nat} {allow : Int → Prop} {a p : Int}
  {P : Mark → Prop} {c d : Mark} {x : Nat → Nat}

def Launch (b : Nat) (a p : Int) (c : Mark) :=
  ∃ H, ∀ k≥H, ∃ d x t, Cell b k a p c d x t ∧ 2≤t ∧
    ∀ s≤2, (k:Int)≤Cell.rel b k x s → SuccessAt b a s (Cell.rel b k x s).toNat

theorem launch (fixed : PreUnitRecord.Fixed b a allow L U N P)
    (stages : ∀ j≥N, Stage b a allow L U j)
    (delay : PreUnitDelay.Delayed b a allow w M) (width : w≤16)
    (pc : P c) (tag : stamp b a c=p%↑(b-1)) (ok : allow p) : Launch b a p c := by
  obtain ⟨J,guard⟩ := protect (stages N (Nat.le_refl _)).hb a M
  refine ⟨N+J+3,?_⟩
  intro k hk
  obtain ⟨d,x,t,pd,h⟩ := cell fixed stages pc tag (by omega : N<k)
  have order : 2≤t := by
    have := pow_grows (by have := h.hb;omega : 2≤b) (k-1)
    have := h.times
    omega
  refine ⟨d,x,t,h,order,?_⟩
  intro s hs high
  have live := h.live (guard k (by omega)) delay width ok (by omega) high
  exact of_record fixed stages (by omega : N≤k) (Nat.le_refl 1) (by have := h.hb;omega)
    pd (by omega : s≤t) (h.portion live).1 h.final_value.2.1

open Physical.Pre GroupTiming OrderedCharge.Batch LinePortion

theorem alternative {r : Obstruction.Row} {D : Requests.Data} {i : Nat}
    (mem : (r,D) ∈ Requests.records) (hb : 128≤r.b) (hi : i<r.groups)
    (present : PreUnitRecord.Record r.b (unitAt r D i) (Group r i) L U k c)
    (h : Stage r.b (unitAt r D i) (Group r i) L U k) :
    (c.lead=0 ∧ c.gain=0 ∧ 0<c.miss) ∨ (1≤c.lead ∧ c.miss=0) := by
  obtain ⟨_,lo,last,x,p,small,path,ok,phase,event⟩ := present
  by_cases pos : 0<c.miss
  · have := event.kind
    exact .inl (by omega)
  have zero : c.miss=0 := by omega
  have far : x lo+r.b < r.b^k := by
    have := h.short
    have := h.part
    have := h.large
    have := pow_grows h.hb (k-1)
    omega
  have hit : PortionHit r.b (unitAt r D i) (r.b^k) lo last x c.lead c.gain := by
    have v := event.value
    have order := event.ord
    refine ⟨?_,path,event.below,event.clock,by omega⟩
    by_cases eq : lo=last
    · subst last;omega
    omega
  have cov := Requests.record_covered mem
  have high := Int.le_trans (unit_spec cov hi).2.1 (SiteTiming.cap_le cov hi)
  have top : D.C ≤ ↑((r.b+2)/3 : Nat) := cov.shape.2.2.2.2.2.2.1
  refine .inr ⟨hit.positive_of_nonzero h.hb (Int.le_trans high top) far ?_,zero⟩
  have norm := phase last event.ord (Nat.le_refl _)
  unfold Chart.Normal at norm
  rw [norm]
  exact (Projection.RowLabel.stable_nonzero ok (List.of_mem_zip mem).1).ne last

theorem obtain_launch {r : Obstruction.Row} {D : Requests.Data} {i : Nat}
    (mem : (r,D) ∈ Requests.records) (hb : 128≤r.b)
    (peaks : PeakBatch.Peaks r D) (prices : Speeds r D) (hi : i<r.groups)
    (line : Realizes r.b (unitAt r D i) 0 (Group r i)) (ok : Group r i p) :
    ∃ c, Launch r.b (unitAt r D i) p c ∧
      ((c.lead=0 ∧ c.gain=0 ∧ 0<c.miss) ∨ (1≤c.lead ∧ c.miss=0)) := by
  obtain ⟨L,U,N,P,stages,fixed,_,tags⟩ := settle mem hb peaks prices hi line
  obtain ⟨M,delay⟩ := PreUnitDelay.delayed mem hb peaks prices hi
  obtain ⟨w,v⟩ := PreUnitDelay.bounds mem hb hi
  obtain ⟨j,idx,rfl⟩ := ok
  obtain ⟨c,pc,tag⟩ := tags j idx
  have eq : stamp r.b (unitAt r D i) c=↑(2^j*r.x:Nat)%↑(r.b-1) := by
    rw [← Int.ofNat_emod];exact tag
  exact ⟨c,launch fixed stages delay (Nat.le_trans w v) pc eq ⟨j,idx,rfl⟩,
    alternative mem hb hi ((fixed.same N (Nat.le_refl _) c).mp pc) (stages N (Nat.le_refl _))⟩

end Classification.General.PreBridge
