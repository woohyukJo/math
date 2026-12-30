import Classification.General.SelectedLine
import Classification.General.EarlyTiming
import Classification.General.SiteMarks

/-! From the bounds on actual selected lines to all required finite
timing sites. Neither the full set of weights nor any additional time
slices beyond the certified ones are assumed. -/

namespace Classification.General.SelectedBounds
open Mass SiteTiming

variable {q : Request} {d a A : Int} {allow : Int → Prop}
  {depth : Nat → Nat} {xs : ∀ n, Path q.b (depth n) A allow}

theorem interval (bounds : SelectedBounds q d a A allow) (grow : ∀ n, n ≤ depth n)
    {z : Weight} (hz : z.Valid) (hb : 3 ≤ q.b)
    {s t : Nat} (hs : s < t) (ht : t ≤ q.b^8) :
    LinePrice.Approximable q z d a A depth (fun n => (xs n).sample) s t :=
  bounds.approximable hb hz (fun k => ⟨k,fun n hn => by have := grow n; omega⟩)
    (fun n => (xs n).hit) (fun n => ⟨_,(xs n).ok,(xs n).phase⟩) hs ht

theorem cuts (bounds : SelectedBounds q d a A allow) (grow : ∀ n, n ≤ depth n)
    {s x : Nat} {cs : List Cut} (tr : Trace q s x cs) :
    LinePrice.ApproxCuts q d a A depth (fun n => (xs n).sample) s cs := by
  induction tr with
  | done => exact trivial
  | more step _ ih =>
    have size := step.shape.1
    rw [LinePrice.ApproxCuts]
    exact ⟨bounds.interval grow step.weight (by omega) step.later
      (Nat.le_trans step.time_le (Nat.le_of_lt step.shape.short)),ih⟩

theorem lines (bounds : SelectedBounds q d a A allow) (grow : ∀ n, n ≤ depth n) :
    Lines q d a A depth (fun n => (xs n).sample) := by
  constructor
  · rintro s hs rfl
    have spec := scalarCases_sound hs
    have hb := spec.shape.1
    exact bounds.interval grow spec.weight (by omega)
      (Nat.mul_pos spec.shape.2.2.2.2.1 (Nat.pow_pos spec.shape.base))
      (Nat.le_of_lt spec.shape.short)
  · rintro c hc rfl
    exact bounds.cuts grow (intervalCases_sound hc).path

theorem site (bounds : SelectedBounds q d a A allow) :
    Comparison q d a A allow := fun _ _ h _ => bounds.lines h

theorem early (bounds : SelectedBounds q d d A allow) :
    EarlyTiming.Comparison q d A allow := by
  intro dep f grow samples
  have one (n) : ∃ path : Path q.b (dep n) A allow, f n = path.sample := by
    obtain ⟨lo,hi,τ,w,x,p,hit,_,hp,phase,eq⟩ := samples n
    exact ⟨⟨lo,hi,τ,w,x,p,hit,hp,phase⟩,eq⟩
  let family := fun n => Classical.choose (one n)
  have eq : f = fun n => (family n).sample :=
    funext fun n => Classical.choose_spec (one n)
  rw [eq]
  have prices := bounds.lines (xs:=family) grow
  exact ⟨prices.single,prices.many⟩

end Classification.General.SelectedBounds
