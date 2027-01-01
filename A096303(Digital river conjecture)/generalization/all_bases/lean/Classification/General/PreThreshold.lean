import Classification.General.PreTail
import Classification.General.PreReduce

/-!
A canonical price is the first realized line up to a specified cap.
If the cap is reached, nothing about realization there is assumed.
The two prices are defined on all groups, including when the true
line is absent. Only the price inequalities are used for timing.
-/
namespace Classification.General.Physical.Pre

open GroupTiming SiteTiming LinePortion Matched OrderedCharge.Batch

private theorem threshold (P : Int → Prop) (d : Int) (n : Nat) :
    ∃ a, d ≤ a ∧ a ≤ d+n ∧ (∀ c, d ≤ c → P c → a ≤ c) ∧ (a = d+n ∨ P a) := by
  induction n with
  | zero => exact ⟨d,by omega,by omega,fun _ h _ => h,.inl (by omega)⟩
  | succ n ih =>
    obtain ⟨a,left,right,price,edge⟩ := ih
    by_cases present : P a
    · exact ⟨a,left,by omega,price,.inr present⟩
    have eq := edge.resolve_right present
    refine ⟨a+1,by omega,by omega,?_,.inl (by omega)⟩
    intro c hc h
    have := price c hc h
    have ne : c ≠ a := by rintro rfl; contradiction
    omega

noncomputable def cutPrice (P : Int → Prop) (d t : Int) :=
  Classical.choose (threshold P d (t-d).toNat)

theorem cutPrice_spec (P : Int → Prop) (d t : Int) :
    let a := cutPrice P d t
    d ≤ a ∧ a ≤ max d t ∧ (∀ c, d ≤ c → P c → a ≤ c) ∧ (a = max d t ∨ P a) := by
  have h := Classical.choose_spec (threshold P d (t-d).toNat)
  change d ≤ cutPrice P d t ∧ cutPrice P d t ≤ d+↑(t-d).toNat ∧
    (∀ c, d ≤ c → P c → cutPrice P d t ≤ c) ∧
    (cutPrice P d t = d+↑(t-d).toNat ∨ P (cutPrice P d t)) at h
  rw [show d+↑(t-d).toNat = max d t by omega] at h
  exact h

noncomputable def unitAt (r : Obstruction.Row) (D : Requests.Data) (i : Nat) :=
  cutPrice (fun c => Realizes r.b c 0 (Group r i)) (localFloor D i) (cap D i)

noncomputable def fastAt (r : Obstruction.Row) (D : Requests.Data) (i : Nat) :=
  (cutPrice (fun c => Realizes r.b c 1 (Group r i)) (baseSpeed D i) (↑(PreTail.low r+3 : Nat) : Int)).toNat

variable {r : Obstruction.Row} {D : Requests.Data} {i : Nat} {c : Int}

theorem floor_cap (cov : Requests.Covered r D) (hi : i < r.groups) :
    localFloor D i ≤ cap D i := by
  have idx : i < D.floor.length := by rw [cov.shape.2.2.1]; exact hi
  unfold localFloor cap
  cases eq : D.cap with
  | none => exact Int.le_refl _
  | some a =>
    rw [List.getElem?_eq_getElem idx]
    exact (cov.broad _ eq).2.1 _ (List.getElem_mem idx)

theorem unit_spec (cov : Requests.Covered r D) (hi : i < r.groups) :
    localFloor D i ≤ unitAt r D i ∧ unitAt r D i ≤ cap D i ∧
    (∀ c, localFloor D i ≤ c → Realizes r.b c 0 (Group r i) → unitAt r D i ≤ c) ∧
    (unitAt r D i = cap D i ∨ Realizes r.b (unitAt r D i) 0 (Group r i)) := by
  have h := cutPrice_spec (fun c => Realizes r.b c 0 (Group r i)) (localFloor D i) (cap D i)
  rw [Int.max_eq_right (floor_cap cov hi)] at h
  exact h

theorem canonical (mem : (r,D) ∈ Requests.records) (peaks : PeakBatch.Peaks r D) :
    UnitPrices r D (unitAt r D) := by
  have cov := Requests.record_covered mem
  have hr := (List.of_mem_zip mem).1
  constructor
  · intro i hi
    have h := unit_spec cov hi
    exact ⟨h.1,h.2.1⟩
  intro i hi c line
  obtain ⟨K,peak⟩ := peaks i hi
  have base := (Obstruction.row_radix hr).1
  exact (unit_spec cov hi).2.2.1 _ (line.coefficient_lower (by omega) (linear_of_top hr peak)) line

theorem unit_max {u : Nat → Int} (cov : Requests.Covered r D) (hi : i < r.groups)
    (price : UnitPrices r D u) : u i ≤ unitAt r D i := by
  rcases (unit_spec cov hi).2.2.2 with h | h
  · exact h.symm ▸ (price.range i hi).2
  exact price.valid _ hi _ h

theorem fast_spec (speed : Speeds r D) (hi : i < r.groups) :
    D.speed[i]?.getD 0 ≤ fastAt r D i ∧
    (∀ c, Realizes r.b c 1 (Group r i) → (fastAt r D i : Int) ≤ c) ∧
    (PreTail.low r+3 ≤ fastAt r D i ∨ Realizes r.b (fastAt r D i) 1 (Group r i)) := by
  let P := fun c => Realizes r.b c 1 (Group r i)
  have h := cutPrice_spec P (baseSpeed D i) (↑(PreTail.low r+3 : Nat) : Int)
  have lo : baseSpeed D i ≤ cutPrice P (baseSpeed D i) (↑(PreTail.low r+3 : Nat) : Int) := h.1
  have base : 0 ≤ baseSpeed D i := Int.ofNat_nonneg _
  have eq : (↑(fastAt r D i) : Int) = cutPrice P (baseSpeed D i) (↑(PreTail.low r+3 : Nat) : Int) :=
    Int.toNat_of_nonneg (Int.le_trans base lo)
  refine ⟨?_,?_,?_⟩
  · apply Int.ofNat_le.mp
    rw [eq]
    exact lo
  · intro c line
    rw [eq]
    exact h.2.2.1 _ (speed _ hi _ line) line
  rcases h.2.2.2 with edge|line
  · left
    omega
  · right
    rw [eq]
    exact line

end Classification.General.Physical.Pre
