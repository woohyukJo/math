import Classification.General.PreZeroInverse

/-!
One certificate for each required last phase. A stable initial phase
is supplied only once and may be normalized to the beginning of the
clock, or read as a residue at the start of the ordinary suffix.
-/
namespace Classification.General.PreTail

variable {r : Obstruction.Row} {a p h lo i L : Nat}
  {x : Nat → Int} {y : Nat → Nat}

/-- The minimal finite data needed to support the inverse test at one
last phase. Different phases may use different powers and portions. -/
def Suffix (r : Obstruction.Row) (a p L : Nat) : Prop :=
  ∃ h lo x, Zero r a p h lo x ∧ lo+L+1 ≤ r.b^h

theorem supported_of_zeroes (hr : r ∈ Obstruction.rows) (pos : 1 ≤ a)
    (all : ∀ p, prev r i p → Suffix r a p (80*r.b)) : Supported r i a := by
  intro p hp
  obtain ⟨h,lo,x,path,size⟩ := all p hp
  exact path.inverse hr pos size

/-- A natural-valued final portion can be used directly. No comparison
before its entry, and no phase compatibility at the output, are needed. -/
theorem of_portion
    (path : ExactPortion r.b a lo (r.b^h) y)
    (miss : ∀ t, lo ≤ t → t < r.b^h → y t < r.b*r.b^h)
    (hit : r.b*r.b^h ≤ y (r.b^h))
    (normal : Chart.Normal r.b a ⟨lo,↑(y lo)⟩ ↑(2^i*r.x : Nat))
    (last : residue r.b a (r.b^h-1) ↑(y (r.b^h-1)) = ↑(phase r p 0)) :
    Zero r a p h lo (fun t => ↑(y t)) := by
  refine ⟨fun t l u => ⟨by omega,Int.ofNat_lt.mpr (miss t l u)⟩,?_,
    Int.ofNat_le.mpr hit,stable_of_normal normal,last⟩
  intro t l u
  simpa only [Int.toNat_ofNat] using path t l u

/-- If the normalized index at the beginning of the suffix is known,
the required last-phase test is a clock-index congruence. -/
theorem last_of_index (hr : r ∈ Obstruction.rows)
    (tag : Chart.Normal r.b a ⟨r.b^h-1,x (r.b^h-1)⟩ ↑(2^i*r.x : Nat))
    (index : (r.b^h-1+i)%r.ell=p%r.ell) :
    residue r.b a (r.b^h-1) (x (r.b^h-1)) = ↑(phase r p 0) := by
  have period := Obstruction.row_period hr
  rw [normal_iff.mp tag,phase_zero hr,← return_mod period.hit (r.b^h-1+i),
    index,return_mod period.hit p]

theorem inverse_of_portion (hr : r ∈ Obstruction.rows) (pos : 1 ≤ a)
    (room : lo+L+1 ≤ r.b^h)
    (path : ExactPortion r.b a lo (r.b^h) y)
    (miss : ∀ t, lo ≤ t → t < r.b^h → y t < r.b*r.b^h)
    (hit : r.b*r.b^h ≤ y (r.b^h))
    (normal : Chart.Normal r.b a ⟨lo,↑(y lo)⟩ ↑(2^i*r.x : Nat))
    (index : (r.b^h-1+i)%r.ell=p%r.ell) : Inverse r a p L := by
  have hb := (Obstruction.row_radix hr).1
  have tag := path.phase (by omega) normal (r.b^h-1) (by omega) (by omega)
  have last := last_of_index (x:=fun t => ↑(y t)) hr tag index
  exact (of_portion path miss hit normal last).inverse hr pos room

end Classification.General.PreTail
