import Classification.General.PreBridgeSecond

/-! One bounded-gap subsequence of inputs works for every allowed prefix length. In the positive-lead case a factor of four in the prefix scale is sufficient. -/
namespace Classification.General.PreBridge
open PreUnitRecord PreUnitLift PreTerminal PreTag Matched

variable {b k L U N M w j n t s u lo hi z : Nat} {allow : Int → Prop} {a p : Int}
  {P : Mark → Prop} {c d : Mark} {x : Nat → Nat}

open PreNearby
variable {m v : Nat}

open Spread
variable {r e H D i : Nat} {T : Model b n} {f : Nat → Int}

theorem seed (hb : 5≤b) (hm : m<b)
    (off : ∀ k≥H, ∃ d x t, Cell b k a p c d x t ∧ 2≤t ∧
      ∀ s≤2, (k:Int)≤Cell.rel b k x s → SuccessAt b a s (Cell.rel b k x s).toNat)
    (lead : c.lead=n+1) (hit : c.miss=0) (shape : Fits T m c.gain a)
    (large : (b-1)*H+(offset b n c.gain a).natAbs ≤ v)
    (low : T.lower≤v) (cost : (↑v:Int)≤2*T.Y v)
    (bounds : ∀ i≤n, T.V i v≤2*v) (sign : 0≤T.R v)
    (grid' : (↑v+(offset b n c.gain a+↑m))%↑(b-1)=0) :
    Target b a p m 2 4 (T.Y v) := by
  let y := (T.Y v).toNat
  have ey : T.Y v=↑y := (Int.toNat_of_nonneg (by omega : 0≤T.Y v)).symm
  have go (r : Nat) (room : 4*(y+1)≤b^r) :
      Chart.Normal b (a+m) ⟨2,y⟩ p ∧ SuccessAt b a 2 (m*b^r+y) := by
    obtain ⟨k,hk,eq⟩ := choose_order hb _ (by omega : (↑v:Int)≥
      ↑((b-1)*H:Nat)+(offset b n c.gain a).natAbs) grid' r
    obtain ⟨d,x,t,h,ht,launch'⟩ := off k hk
    have small : ∀ i≤n, T.V i v<b^r := fun i hi => by have := bounds i hi;omega
    have rel := h.second ht lead hit hm shape low small sign eq
    rw [ey,← Int.ofNat_add] at rel
    have prod := Nat.mul_le_mul_right k (by omega : 4≤b-1)
    have high : (k:Int)≤Cell.rel b k x 2 := by omega
    have norm := h.norm ht
    have ok := launch' 2 (Nat.le_refl _) high
    rw [rel,Int.toNat_ofNat] at ok
    rw [rel] at norm
    exact ⟨(prefix_phase (by omega) hm).mp norm,ok⟩
  have := pow_grows (by omega : 2≤b) (4*(y+1))
  exact ⟨y,ey,(go _ (Nat.le_of_lt this)).1,fun _ r room => (go r room).2⟩

theorem hit_net (hb : 5≤b) (hm : m<b) (off : Launch b a p c)
    (pos : 1≤c.lead) (hit : c.miss=0) : Net b a p m 2 4 := by
  obtain ⟨H,go⟩ := off
  obtain ⟨n,lead⟩ := Nat.exists_eq_add_of_le' pos
  obtain ⟨T,shape⟩ := model b n m c.gain a
  obtain ⟨R,grow⟩ := growth (by omega : 2≤b) T
  obtain ⟨A,good⟩ := sparse_grid (by omega : 2≤b) T (offset b n c.gain a+↑m)
    (R+((b-1)*H+(offset b n c.gain a).natAbs))
  apply of_seeds (P:=T) (N:=A) (by omega)
  intro v _
  obtain ⟨j,hj,r,l,sign,mod⟩ := good v
  obtain ⟨_,e,w⟩ := grow (v+j) (by omega)
  exact ⟨j,hj,seed hb hm go lead hit shape (by omega) l e w sign mod⟩

open Physical.Pre GroupTiming OrderedCharge.Batch LinePortion

theorem images {r : Obstruction.Row} {D : Requests.Data}
    (mem : (r,D) ∈ Requests.records) (hb : 128≤r.b)
    (peaks : PeakBatch.Peaks r D) (prices : Speeds r D) : Images r D := by
  intro i hi line m cheap p ok
  have cov := Requests.record_covered mem
  have := min_le_floor cov hi
  have := (unit_spec cov hi).1
  have := (room mem hb).2
  obtain ⟨c,launch',miss|hit⟩ := obtain_launch mem hb peaks prices hi line ok
  · exact ⟨1,1,miss_net (by omega) (by omega) launch' miss.1 miss.2.1 miss.2.2⟩
  exact ⟨2,4,hit_net (by omega) (by omega) launch' hit.1 hit.2⟩

theorem starts {r : Obstruction.Row} {D : Requests.Data}
    (mem : (r,D) ∈ Requests.records) (hb : 128≤r.b)
    (peaks : PeakBatch.Peaks r D) (prices : Speeds r D) : SparseStarts r D :=
  sparse mem hb (images mem hb peaks prices)

end Classification.General.PreBridge
