import Classification.General.MassSlack

/-!
The same witnesses as MassData have room for two normalized errors of
10^(-14). These checks use only the existing exact weights and cuts.
-/

namespace Classification.General.Mass.Slack

theorem scalar_margins : scalarCases.all scalarRoomCheck = true := by decide +kernel

theorem support_margins : supportCases.all scalarRoomCheck = true := by decide +kernel

theorem interval_margins : intervalCases.all intervalRoomCheck = true := by decide +kernel

structure StrongScalar (r : Request) (z : Weight) : Prop where
  valid : Scalar r z
  margin : ∀ j ≤ r.h, ScalarRoom r z j

structure StrongSubdivision (r : Request) (cs : List Cut) : Prop where
  valid : Subdivision r cs
  margin : traceRoom r 0 (initial r) cs = true

def Certified (r : Request) :=
  (∃ z, StrongScalar r z) ∨ (∃ cs, StrongSubdivision r cs)

theorem strong_scalar {s : ScalarCase} (hs : s ∈ scalarCases) : StrongScalar s.req s.z := by
  have valid := scalarCases_sound hs
  have gap := List.all_eq_true.mp scalar_margins s hs
  exact ⟨valid, fun _ hj => scalar_all valid.shape valid.weight (of_decide_eq_true gap) hj⟩

theorem strong_support {s : ScalarCase} (hs : s ∈ supportCases) :
    StrongScalar s.req s.z := by
  have valid := supportCases_sound hs
  have gap := List.all_eq_true.mp support_margins s hs
  exact ⟨valid, fun _ hj => scalar_all valid.shape valid.weight (of_decide_eq_true gap) hj⟩

theorem strong_subdivision {c : IntervalCase} (hc : c ∈ intervalCases) :
    StrongSubdivision c.req c.cuts :=
  ⟨intervalCases_sound hc, List.all_eq_true.mp interval_margins c hc⟩

theorem timing_margins {r : Request} (hr : r ∈ timingRequests) : Certified r := by
  rcases List.mem_append.mp hr with one | many
  · obtain ⟨s, hs, rfl⟩ := List.mem_map.mp one
    exact Or.inl ⟨s.z, strong_scalar hs⟩
  · obtain ⟨c, hc, rfl⟩ := List.mem_map.mp many
    exact Or.inr ⟨c.cuts, strong_subdivision hc⟩

end Classification.General.Mass.Slack
