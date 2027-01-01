import Classification.General.PreTail

/-!
A phase at the beginning of a final ordinary suffix and the phase
of its last input determine every earlier phase of that suffix.
Propagation uses the full period of the stable doubling cycle.
In particular no inverse of two modulo the digit modulus is assumed.
-/
namespace Classification.General.PreTail

variable {r : Obstruction.Row} {a p h lo t j L i : Nat}
  {x : Nat → Int}

/-- The backwards suffix argument needs just the base and the period.
In particular, the table and the physical chain length are irrelevant. -/
structure CycleData (r : Obstruction.Row) : Prop where
  base : 2 ≤ r.b
  period : LeastKey (r.b-1) r.x r.x r.ell

theorem cycleData_of_row (hr : r ∈ Obstruction.rows) : CycleData r :=
  ⟨Nat.le_trans (by decide : 2 ≤ 11) (Obstruction.row_radix hr).1, Obstruction.row_period hr⟩

/-- The actual residue at clock t, without normalization to clock zero. -/
def residue (b a t : Nat) (y : Int) :=
  Chart.phase a ⟨t,y⟩ % ↑(b-1)

/-- A zero-lead hit at the end of an ordinary suffix. Neither the
sign nor the rule of any step before lo is prescribed. The parameter
p labels the input immediately preceding the hit. -/
structure Zero (r : Obstruction.Row) (a p h lo : Nat) (x : Nat → Int) : Prop where
  below : ∀ t, lo ≤ t → t < r.b^h → 0 ≤ x t ∧ x t < ↑(r.b*r.b^h : Nat)
  step : ∀ t, lo ≤ t → t < r.b^h →
    x (t+1) = Chart.positive r.b a t (x t).toNat
  hit : (↑(r.b*r.b^h : Nat) : Int) ≤ x (r.b^h)
  stable : ∃ i, residue r.b a lo (x lo) = ↑(2^i*r.x%(r.b-1) : Nat)
  last : residue r.b a (r.b^h-1) (x (r.b^h-1)) = ↑(phase r p 0)

theorem normal_iff {y : Int} :
    Chart.Normal r.b a ⟨t,y⟩ ↑(2^i*r.x : Nat) ↔
      residue r.b a t y = ↑(2^(t+i)*r.x%(r.b-1) : Nat) := by
  rw [Int.ofNat_emod,Nat.pow_add,Nat.mul_assoc,Int.ofNat_mul (2^t),
    Int.natCast_pow,Int.ofNat_two]
  rfl

theorem normalized_of_stable {y : Int} (hr : CycleData r)
    (start : ∃ i, residue r.b a t y = ↑(2^i*r.x%(r.b-1) : Nat)) :
    ∃ i, Chart.Normal r.b a ⟨t,y⟩ ↑(2^i*r.x : Nat) := by
  obtain ⟨v,hv⟩ := start
  have period := hr.period
  have ge := Nat.le_mul_of_pos_left t period.pos
  refine ⟨v+r.ell*t-t,normal_iff.mpr ?_⟩
  rwa [Nat.add_sub_of_le (by omega : t ≤ v+r.ell*t),return_add period.hit]

theorem stable_of_normal {y : Int}
    (norm : Chart.Normal r.b a ⟨t,y⟩ ↑(2^i*r.x : Nat)) :
    ∃ k, residue r.b a t y = ↑(2^k*r.x%(r.b-1) : Nat) :=
  ⟨t+i,normal_iff.mp norm⟩

theorem phase_zero_of_cycle (hr : CycleData r) (p : Nat) :
    phase r p 0 = 2^p*r.x%(r.b-1) := by
  have period := hr.period
  rw [phase,Nat.sub_zero,return_mod period.hit,return_add period.hit]

theorem phase_zero (hr : r ∈ Obstruction.rows) (p : Nat) :
    phase r p 0 = 2^p*r.x%(r.b-1) := phase_zero_of_cycle (cycleData_of_row hr) p

theorem retreat (hr : CycleData r)
    (last : 2^(t+j)*r.x%(r.b-1) = phase r p 0) :
    2^t*r.x%(r.b-1) = phase r p j := by
  have period := hr.period
  rw [phase_zero_of_cycle hr] at last
  let m := r.ell*(j+1)-j
  have span := Nat.le_mul_of_pos_left (j+1) period.pos
  have h := congrArg (fun z => 2^m*z%(r.b-1)) last
  dsimp only at h
  rw [Nat.mul_mod_mod,Nat.mul_mod_mod,← Nat.mul_assoc,← Nat.mul_assoc,
    ← Nat.pow_add,← Nat.pow_add,show m+(t+j)=t+r.ell*(j+1) by unfold m; omega,
    return_add period.hit,show m+p=p+r.ell*(j+1)-j by unfold m; omega] at h
  rwa [phase,return_mod period.hit]

namespace Zero

variable (z : Zero r a p h lo x)
include z

theorem nonneg (l : lo ≤ t) (u : t ≤ r.b^h) : 0 ≤ x t := by
  by_cases eq : t=r.b^h
  · rw [eq]
    have := z.hit
    omega
  exact (z.below t l (by omega)).1

theorem ordinary : ExactPortion r.b a lo (r.b^h) (fun t => (x t).toNat) := by
  intro t l u
  rw [Int.toNat_of_nonneg (z.nonneg (by omega) u)]
  exact z.step _ l u

theorem phases (hr : CycleData r) :
    ∃ i, ∀ t, lo ≤ t → t ≤ r.b^h →
      residue r.b a t (x t) = ↑(2^(t+i)*r.x%(r.b-1) : Nat) := by
  have hb := hr.base
  obtain ⟨i,norm⟩ := normalized_of_stable hr z.stable
  by_cases short : r.b^h < lo
  · exact ⟨i,by intros; omega⟩
  have ok := z.ordinary.phase (by omega) (p:=↑(2^i*r.x : Nat))
    (by rw [Int.toNat_of_nonneg (z.nonneg (Nat.le_refl _) (by omega))]; exact norm)
  refine ⟨i,?_⟩
  intro t l u
  have tag := ok t l u
  rw [Int.toNat_of_nonneg (z.nonneg l u)] at tag
  exact normal_iff.mp tag

theorem phase_before (hr : CycleData r)
    (room : lo+L+1 ≤ r.b^h) (lj : j ≤ L) :
    residue r.b a (r.b^h-1-j) (x (r.b^h-1-j)) = ↑(phase r p j) := by
  obtain ⟨i,tags⟩ := z.phases hr
  have tag := tags (r.b^h-1) (by omega) (by omega)
  rw [z.last] at tag
  rw [tags _ (by omega) (by omega)]
  apply Int.ofNat_inj.mpr
  exact retreat hr (by
    rw [show r.b^h-1-j+i+j=r.b^h-1+i by omega]
    exact Int.ofNat_inj.mp tag.symm)

end Zero
end Classification.General.PreTail
