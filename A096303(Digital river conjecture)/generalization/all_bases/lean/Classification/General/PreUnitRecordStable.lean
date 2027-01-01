import Classification.General.PreUnitRecordTags

/-! Existence of a fixed, finitely covered set carrying a permutation
at every sufficiently high order. Every tag of the group occurs. -/
namespace Classification.General.PreUnitRecord

open PreTerminal Matched Physical.Pre OrderedCharge.Batch LinePortion

theorem settle {r : Obstruction.Row} {D : Requests.Data} {i : Nat}
    (mem : (r,D) ∈ Requests.records) (hb : 128 ≤ r.b)
    (peaks : PeakBatch.Peaks r D) (prices : Speeds r D) (hi : i < r.groups)
    (line : Realizes r.b (unitAt r D i) 0 (Group r i)) :
    ∃ L U N, ∃ P : Mark → Prop,
      (∀ k ≥ N, Stage r.b (unitAt r D i) (Group r i) L U k) ∧
      Fixed r.b (unitAt r D i) (Group r i) L U N P ∧
      (∃ xs : List Mark, ∀ c, P c → c ∈ xs) ∧
      (∀ j, j%r.groups=i → ∃ c, PreTag.Fiber r (unitAt r D i) P j c) := by
  have hr := (List.of_mem_zip mem).1
  obtain ⟨L,U,H,all⟩ := stages mem hb peaks prices hi
  obtain ⟨N,large,P,h⟩ := freeze all
  obtain ⟨xs,finite⟩ := (all N large).finite
  obtain ⟨c,present⟩ := records_from_line line all N large
  exact ⟨L,U,N,P,fun k hk => all k (Nat.le_trans large hk),h,
    ⟨xs,fun c pc => finite c ((h.same N (Nat.le_refl _) c).mp pc)⟩,
    h.allTags hr ⟨c,(h.same N (Nat.le_refl _) c).mpr present⟩⟩

end Classification.General.PreUnitRecord
