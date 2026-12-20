import Quaternary.Stride.Drift

namespace Quaternary

/-- At least two and at most three equivalence classes. -/
theorem bounds : (¬ Meet 1 3) ∧ ThreeCover := ⟨lower,threeCover⟩

end Quaternary
