import Classification.General.PrePricesPacking
import Classification.General.PrePricesLookup
import Classification.General.PreFamilyWindows

/-! At every row the finite bound on losses and the count of candidate heights reduce the entire selection problem to signed agreement on the retained inner intervals. -/
namespace Classification.General.PreFast.Prices
open Sync FastGraph
variable {b g h L n q t u K W B J i d m j e k l C H M V A N T U : Nat}
open PreNearby.Spread
variable {R : Row} {x : Choice} {P Q : Nat → Prop}

open Matched Physical.Pre
variable {s : Obstruction.Row} {D : Requests.Data}
  {allow : Int → Prop} {F Y : PreTerminal.Mark → Prop}

def InnerLaw (b g L u M : Nat) (allow : Int → Prop) (R : Row) (x : Choice) :=
  ∃ H, ∀ l≥H, lost b g L allow l≤u → ∀ i<x.innerCount,
    ∀ h<b^(l+1), choiceAt b l (i+5) (get R.inside i).extra h →
    ∀ π, allow π → ∀ d, FastGraph.digits x.outerCount d →
      Unison b h d g M allow π

theorem Plan.select (a : Plan s.b (period s) R x)
    (hr : s ∈ Obstruction.rows) (hb : 128≤s.b)
    (span : 5*((g:Int)-D.floorMin)≤3*(s.b:Int))
    (price : PreTrack.Price s.b g (g+1))
    (data : FastRecords s D i g L U N F)
    (first : First s i g) (table : PreNext.Table s i (g+1) T W B Y)
    (mesh : PreMesh.Words s.b g (Group s i))
    (law : InnerLaw s.b g L (period s) M (Group s i) R x) :
    Select s.b g M (Group s i) := by
  have high : g+1≤s.b := by have := price.high;omega
  obtain ⟨E,rules'⟩ := rules hr hb span high data first
  obtain ⟨J,setup⟩ := setups hr span price mesh data first table
  obtain ⟨H,join⟩ := law
  obtain ⟨I,large⟩ := affine_pow price.hb s.b (s.b*2)
  let startN := E+J+H+I
  have bill : Chain.Budget (FastGraph.size s.b g L (Group s i)) (lost s.b g L (Group s i))
      (period s) startN :=
    Chain.budget (G:=fun t => FastGraph.transfer s.b t g L (Group s i)) (K:=FastGraph.depth s.b)
      (fun _ h => (rules' _ (by unfold startN at h;omega)).link (first_size hr data))
  apply Chain.select (Digs:=FastGraph.digits x.outerCount)
    (C:=s.b*(x.innerCount*(2*(s.b-1)))) price.hb bill
    (D:=s.b*(s.b-1)) (E:=length R x.innerCount) (A:=x.depth*x.weight)
  refine ⟨fun _ h => a.outer.valid h hb,a.margin,?_,?_⟩
  · intro h high small π ok
    unfold startN at high
    exact FastGraph.outer hr (setup h (by omega)) (rules' h (by omega)) a.outer small ok
  intro l high small π ok
  unfold startN at high
  have wide : s.b*(l+2)≤s.b^l := by
    rw [Nat.mul_add]
    exact Nat.le_of_lt (large l (by omega))
  apply Nat.le_trans (a.supply hb wide)
  apply Nat.add_le_add_right
  apply Nat.mul_le_mul_left
  apply mono
  rintro h fit ⟨j,idx,test⟩
  exact ⟨(a.inner j idx).1.high hb test,join l (by omega) small j idx h fit test π ok⟩

def Intervals (s : Obstruction.Row) (D : Requests.Data) :=
  ∀ i<s.groups, ¬Pass s D i → First s i (fastAt s D i) →
  fastAt s D i≤PreTail.low s+2 →
  ∀ L U N F, FastRecords s D i (fastAt s D i) L U N F →
  ∀ T W B Y, PreNext.Table s i (fastAt s D i+1) T W B Y →
  (∃ H, ∀ k≥H, Merges s.b (fastAt s D i+1) (Group s i) k) →
  PreMesh.Words s.b (fastAt s D i) (Group s i) →
  ∀ M R x, Plan s.b (period s) R x →
    InnerLaw s.b (fastAt s D i) L (period s) M (Group s i) R x

theorem windows (mem : (s,D) ∈ Requests.records) (hb : 128≤s.b)
    (speed : OrderedCharge.Batch.Speeds s D) (inner : Intervals s D) : PreFast.Windows s D := by
  intro i hi fail first top L U N F P T W B Y table merge words M
  have hr := (List.of_mem_zip mem).1
  have := PreTail.low_bound (by omega : 3≤s.b)
  have := (fast_spec speed hi).1
  have := local_speed mem hb hi
  have := (room mem hb).1
  have high := price_bound mem hb top
  have price : PreTrack.Price s.b (fastAt s D i) (fastAt s D i+1) :=
    ⟨hb,(Obstruction.row_radix hr).2.1,by omega,by omega,by omega,by omega⟩
  obtain ⟨R,x,a⟩ := lookup mem hb
  exact a.select hr hb (by omega) price P first table words
    (inner i hi fail first top L U N F P T W B Y table merge words M R x a)

end Classification.General.PreFast.Prices
