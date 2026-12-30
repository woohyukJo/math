import Classification.General.CellBound
import Classification.General.CoarseExtremal

/-! The uniform estimate and concentration of BernoulliLines §2.
The integer constant is chosen before the resolution. At each resolution
the inequalities hold above a cutoff independent of the path. -/

namespace Classification.General.CellPrice

open Mass AlignedCover AlignedPrice
variable {b i h res H a w m l C G M P Q : Nat} {A cut : Int} {z : Weight}

/-- A segment inside an aligned time cell crossing the prescribed range.
This includes increases of a truncated running maximum with arbitrary
constant extensions before or after the actual portion. -/
def Crosses (b i h H a w : Nat) (A : Int) :=
  ∃ (lo hi : Nat) (x : Nat → Nat), CellSegment b i h H lo hi A x ∧
    x lo ≤ a ∧ w ≤ x hi

def Capped (b : Nat) (A : Int) (z : Weight) (M : Nat) : Prop :=
  ∀ res : Nat, ∃ h₀ : Nat, ∀ h ≥ h₀, ∀ i a w : Nat, i*b^h+b^h ≤ b^(res+h) →
    a < w → w ≤ b^(res+h) → Crosses b i h (res+h) a w A →
    cumulative z b (res+h) w - cumulative z b (res+h) a ≤
      M * increment z b (res+h) (i*b^h) h

/-- A single cap at every fixed coarse depth for all sufficiently fine
records. The cap does not depend on the starting or ending clocks. -/
theorem capped (hb : 3 ≤ b) (hz : z.Valid) (A : Int) : ∃ M, Capped b A z M := by
  have hb2 : 2 ≤ b := by omega
  obtain ⟨m,l,scale⟩ := units hb2 hz
  obtain ⟨cut,C,G,L⟩ := level_bounds hb scale.md
  refine ⟨2*countCap b l G A*priceCap z A cut,?_⟩
  intro res
  obtain ⟨h₀,room⟩ := crossing_room hb2 A C res (l*z.q^((b-1)*res))
  refine ⟨h₀,?_⟩
  rintro h hh i a w top lt last ⟨lo,hi,x,s,low,high⟩
  have p := cover_spec hb2 (by omega : h ≤ res+h) (Nat.le_of_lt lt) last
  have sum := (budget hz scale L s top low high p (room h hh).2).total
  rw [p.mass (fun le le' => cumulative_mono hz (by omega) le le')] at sum
  exact sum

/-- A full spatial subcell, with bounded relative depth and coefficient.
A fixed fraction of the time-cell mass is already present in this subcell. -/
structure Core (b i h H a w D V : Nat) (A : Int) (z : Weight) (y k : Nat) : Prop where
  fits : Fits b h a w ⟨y,k⟩
  depth : h ≤ k+D
  coeff : (cellCoefficient b i y A).natAbs ≤ D
  body : increment z b H (i*b^h) h ≤ V * increment z b H y k

def Concentrated (b : Nat) (A : Int) (z : Weight) (P Q D V : Nat) : Prop :=
  ∀ res : Nat, ∃ h₀ : Nat, ∀ h ≥ h₀, ∀ i a w : Nat, i*b^h+b^h ≤ b^(res+h) →
    a < w → w ≤ b^(res+h) → Crosses b i h (res+h) a w A →
    P * increment z b (res+h) (i*b^h) h <
      Q * (cumulative z b (res+h) w - cumulative z b (res+h) a) →
    ∃ y k, Core b i h (res+h) a w D V A z y k

/-- The two constants are chosen before any coarse resolution. On that
resolution only the cutoff on the remaining height changes. -/
theorem concentrated (hb : 3 ≤ b) (hz : z.Valid) (A : Int) (hp : 0 < P) (Q : Nat) :
    ∃ D V, 0 < D ∧ 0 < V ∧ Concentrated b A z P Q D V := by
  have hb2 : 2 ≤ b := by omega
  obtain ⟨m,l,scale⟩ := units hb2 hz
  obtain ⟨cut,C,G,L⟩ := level_bounds hb scale.md
  obtain ⟨p,V,hp',hv,extract⟩ := GradeSum.uniform_extract.{0}
    b (countCap b l G A) (priceCap z A cut) P Q hp
  let D := p*l+p*m+A.natAbs+cut.natAbs+1
  refine ⟨D,V,by unfold D; omega,hv,?_⟩
  intro res
  obtain ⟨r₀,room⟩ := crossing_room hb2 A C res (l*z.q^((b-1)*res))
  obtain ⟨r₁,reach⟩ := crossing_room hb2 A C res (p*l)
  refine ⟨r₀+r₁,?_⟩
  rintro h hh i a w top lt last ⟨lo,hi,x,s,low,high⟩ big
  have cv := cover_spec hb2 (by omega : h ≤ res+h) (Nat.le_of_lt lt) last
  have mass := budget hz scale L s top low high cv (room h (by omega)).2
  rw [← cv.mass (fun le end' => cumulative_mono hz (by omega) le end')] at big
  obtain ⟨c,mem,small,share⟩ := extract mass big
  have fit := (cv.cells c mem).toFits
  obtain ⟨depth,positive⟩ := grade_bounds scale.md scale.ld hb2 small
  have width : C*crossingFloor b (res+h) A < b^c.order :=
    Nat.lt_of_lt_of_le (reach h (by omega)).2 (Nat.pow_le_pow_right (by omega) (by omega))
  have cRight : c.start+b^c.order ≤ w := fit.right
  have coeff := L.necessary (Y:=c.start) s (Nat.le_trans low fit.left) (by omega)
  refine ⟨c.start,c.order,fit,by unfold D; omega,?_,share⟩
  unfold D cellCoefficient at *
  omega

end Classification.General.CellPrice
