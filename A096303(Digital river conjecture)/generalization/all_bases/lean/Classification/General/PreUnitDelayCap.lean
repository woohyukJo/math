import Classification.General.PreUnitDelayLocal

/-! A single unit cell can also be entered at any clock up to its
own deadline, with an arbitrary affine error in the entry height. -/
namespace Classification.General.PreUnitDelay
open Matched GroupTiming Physical.Pre OrderedCharge.Batch

variable {r : Obstruction.Row} {D : Requests.Data} {i : Nat} {A : Int}

theorem cap (mem : (r,D) ∈ Requests.records) (hb : 128 ≤ r.b)
    (peaks : PeakBatch.Peaks r D) (prices : Speeds r D) (hi : i < r.groups)
    (cheap : A ≤ unitAt r D i) (E : Nat) :
    ∃ L N, ∀ k ≥ N, ∀ {lo hi : Nat} {x : Nat → Nat} {p : Int},
      lo ≤ hi → hi ≤ r.b^(k+1) → x lo ≤ width D*r.b^k+E*(k+1) →
      ExactPortion r.b A lo hi x → Group r i p → PortionPhase r.b A lo hi x p →
      x hi ≤ r.b^(k+1)+L*(k+2) := by
  have hr := (List.of_mem_zip mem).1
  have cov := Requests.record_covered mem
  have high := Int.le_trans (unit_spec cov hi).2.1 (SiteTiming.cap_le cov hi)
  have floor := min_le_floor cov hi
  have short : width D < r.b := by have := (bounds mem hb hi).2; omega
  have cost : A+1-width D ≤ localFloor D i-1 := by unfold width; omega
  obtain ⟨L,peak⟩ := peaks i hi
  have linear : LinearPeak r.b (localFloor D i) L (Group r i) := linear_of_top hr peak
  obtain ⟨H,test⟩ := guard mem hb peaks prices hi (by omega : A ≤ unitAt r D i+2) E
  obtain ⟨I,input⟩ := affine_pow (by omega : 2 ≤ r.b) E E
  let B := budget r.b L
  obtain ⟨J,output⟩ := affine_pow (by omega : 2 ≤ r.b) B B
  refine ⟨B,H+I+J+8+A.toNat,?_⟩
  intro k hk lo last x p order stop init seg ok phase
  have small : x lo < r.b^(k+1) := by
    have room := input k (by omega)
    rw [Nat.mul_succ] at init
    have fit := Nat.mul_le_mul_right (r.b^k) short
    rw [Nat.succ_mul,← Nat.pow_succ',Nat.succ_eq_add_one] at fit
    omega
  have extra : B*(k+2) < r.b^(k+1) := by rw [Nat.mul_succ]; exact output _ (by omega)
  have room : 2*r.b^(k+1) < r.b^(k+2) := WidePrice.double_lt (by omega : 3 ≤ r.b) (k+1)
  apply Nat.le_of_not_gt
  intro bad
  obtain ⟨s,l,u,above,under⟩ := WidePrice.crossing order
    (by omega : x lo < r.b^(k+1)+B*(k+2)+1) bad
  have path : BeforeTop r.b A (r.b^(k+2)) lo s x :=
    ⟨seg.restrict (Nat.le_refl _) u,fun t lt ut => by have := under t lt ut; omega⟩
  have res := cell (by omega) short cost (by omega) (test k (by omega))
    (rotates_group hr (by omega) _) linear path ok (phase.restrict (Nat.le_refl _) u)
    (Nat.le_of_lt l) (by omega) init small
  have le : L*(r.b*(k+2)+1) ≤ B*(k+2) := (allowance _ _ _).2
  omega

end Classification.General.PreUnitDelay
