import Classification.General.PreFloorDescend

/-!
From the scalar timing tests to a short simple-target witness.
No enumeration of an exact comparison word is needed here.
-/
namespace Classification.General.PreFloor
open Matched

variable {r : Obstruction.Row} {D : Requests.Data} {width : Nat → Nat} {i q h j l lo hi : Nat}
  {A p : Int} {x : Nat → Nat}

theorem project (checked : PeakBatch.parts.all PeakBatch.Part.test = true)
    (mem : (r,D) ∈ Requests.records) (hb : 128 ≤ r.b) (idx : i < r.groups)
    (hh : 17 ≤ h) (hq : q < r.b) (price : A ≤ ↑r.b)
    (cheap : A+1-↑q ≤ D.floorMin-1) (early : Early r i q A)
    (pos : 1 ≤ j) (hj : j < r.b) (order : lo ≤ hi) (stop : hi ≤ r.b^h)
    (path : ExactPortion r.b A lo hi x) (ok : Group r i p) (tag : PortionPhase r.b A lo hi x p)
    (init : x lo+9*r.b ≤ r.b^(h-1))
    (under : ∀ t, lo ≤ t → t < hi → x t < r.b^(h+1)) (hit : r.b^(h+1) ≤ x hi) :
    (r.b-1)*r.b^(h-1) < hi ∧ ∃ s, Projected r.b h j A lo hi x p s := by
  have S : Stage r (whole r) i 17 h A :=
    ⟨from_checked checked mem hb idx hq price cheap early,hh⟩
  have paid : x lo ≤ whole r h := by unfold whole;omega
  exact ⟨S.late order ⟨path,under⟩ ok tag init paid hit,
    S.project pos hj order stop ⟨path,under⟩ ok tag init paid hit⟩

/-- Keep exactly the last l children of the parent. The phase in
this formula still refers to the original parent input. -/
theorem Stage.suffix (S : Stage r width i q h A) (event : Hit r width i h A p lo hi x)
    (pos : 1 ≤ l) (short : l < r.b) :
    ∃ u v y, u < v ∧ (l-1)*r.b^(h-1) < v ∧ v ≤ l*r.b^(h-1) ∧ y u ≤ (r.b-1)*h+A.toNat ∧
      ExactPortion r.b A u v y ∧
      Group r i ((2:Int)^((r.b-l)*r.b^(h-1))*p) ∧
      PortionPhase r.b A u v y ((2:Int)^((r.b-l)*r.b^(h-1))*p) ∧
      (∀ t, u ≤ t → t < v → y t < l*r.b^h) ∧ l*r.b^h ≤ y v := by
  obtain ⟨s,e⟩ := S.project (by omega : 1 ≤ r.b-l) (by omega)
    event.order event.stop ⟨event.path,event.under⟩ event.ok event.tag event.init event.small event.hit
  have clock := e.clock
  have state := e.state
  have below := e.below
  rw [Nat.sub_sub_self (Nat.le_of_lt short)] at clock state below
  have late := S.late event.order ⟨event.path,event.under⟩ event.ok event.tag event.init event.small event.hit
  have sep : (r.b-l)*r.b^(h-1)+(l-1)*r.b^(h-1) = (r.b-1)*r.b^(h-1) := by
    rw [← Nat.add_mul,show r.b-l+(l-1)=r.b-1 by omega]
  have live := e.live
  have pivot := e.pivot
  refine ⟨_,_,_,?_,?_,?_,?_,e.path,S.phase event.ok _,e.tag,below,?_⟩
  · omega
  · omega
  · omega
  · rw [drop_eval _ _ pivot]
    exact e.entry
  rw [state]
  exact Nat.le_add_right _ _

end Classification.General.PreFloor
