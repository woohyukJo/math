import Classification.General.WindowInverse
import Classification.General.WindowPrice
import Classification.General.PriceFailure

/-!
Extract the exact price of a candidate comparison line from an
arbitrarily large sequence of physical first-hit records. Preserve a
subsequence witnessing the terminating inverse on its whole inner cell.
-/
namespace Classification.General

open Mass CoarseExtremal TerminatingLimit LevelPair

/-- The two cells, their coordinate shifts and the inverse on an
actual sequence of records. The price and phase assertions are external
to this structure so that it applies to arbitrary phase conventions. -/
structure SelectedLine (b : Nat) (A : Int) (z : Weight) (P Q M D V : Nat)
    (W : ∀ t, RecordWindow b A z M P Q D V t) where
  index : Nat → Nat
  increases : Increasing index
  d : Nat → Nat → Nat
  p : Nat → Nat → Nat
  C : Nat
  inv : Inverse b C d p
  limits : ∀ n i, Interior b n i → Converges b
    (fun t => (W (index t)).h) (fun t => (W (index t)).passage n i) (d n i) (p n i)
  num : Nat
  den : Nat
  pos : 0 < den
  law : Proportional b z num den d p
  n : Nat
  i : Nat
  m : Nat
  k : Nat
  pair : Pair b d p n i m k
  coeff : Int
  drop : Nat
  fixed : ∀ t, (W (index t)).coreCoefficient = coeff ∧ (W (index t)).depthDrop = drop

namespace SelectedLine

variable {b P Q M D V : Nat} {A : Int} {z : Weight}
  {W : ∀ t, RecordWindow b A z M P Q D V t}

def coefficient (L : SelectedLine b A z P Q M D V W) : Int :=
  L.coeff + digits b L.i - digits b (L.p L.n L.i)

def exponent (L : SelectedLine b A z P Q M D V W) : Int :=
  (L.k : Int) - L.m - L.drop

theorem extract {r : Request} (W : ∀ t, RecordWindow r.b A z M P Q D V t) :
    ∃ L : SelectedLine r.b A z P Q M D V W,
      P * (LinePrice.line r z A L.coefficient L.exponent).den ≤
      Q * (LinePrice.line r z A L.coefficient L.exponent).num := by
  have hb := (W 0).base
  have hb2 := (W 0).base2
  have hz := (W 0).weight
  obtain ⟨C,σ,d,p,inc,inv,limits⟩ := RecordWindow.inverse hb hz W
  let S := fun t => W (σ t)
  obtain ⟨num,den,_,pos,law,ratio⟩ := RecordWindow.ratio (σ:=σ) S inc inv limits
  obtain ⟨n,i,m,k,pair,_,price⟩ :=
    (law.adjacent hb2).line_price (r:=r) inv hb2 hz 0 pos
  obtain ⟨ρ,c₀,h₀,inc',_,_,fixed,le⟩ :=
    RecordWindow.subsequence_price (σ:=σ) (r:=r) S ratio pos price
  exact ⟨⟨fun t => σ (ρ t), fun _ _ hi => inc _ _ (inc' _ _ hi),
    d,p,C,inv,fun _ _ valid => (limits _ _ valid).subseq inc',
    num,den,pos,law,n,i,m,k,pair,c₀,h₀,fixed⟩,le⟩

end SelectedLine
/-- The orbit phase of the portion is kept by restriction to a
subsequence of the recorded windows. -/
def RecordWindow.Phased {b P Q M D V t : Nat} {A : Int} {z : Weight}
    (R : RecordWindow b A z M P Q D V t) (allow : Int → Prop) : Prop :=
  ∃ p, allow p ∧ PortionPhase b A R.lo R.hi R.x p

/-- The remaining geometric assertion is a lower bound on the
coefficient of the line selected inside actual first-hit windows. -/
def SelectedBounds (r : Request) (d a A : Int) (allow : Int → Prop) : Prop :=
  ∀ {P Q M D V : Nat} {z : Weight} {W : ∀ t, RecordWindow r.b A z M P Q D V t},
    (∀ t, (W t).Phased allow) → ∀ L : SelectedLine r.b A z P Q M D V W,
      LinePrice.Permitted r d a L.coefficient L.exponent

/-- The full path sequence is allowed arbitrary entry and stopping
times. It need not satisfy a separate compactness or continuity input. -/
theorem SelectedBounds.approximable {r : Request} {d a A : Int} {allow : Int → Prop}
    {lo hi depth τ w : Nat → Nat} {x : Nat → Nat → Nat} {s t : Nat} {z : Weight}
    (price : SelectedBounds r d a A allow) (hb : 3 ≤ r.b) (hz : z.Valid)
    (deep : ∀ k, ∃ N, ∀ n ≥ N, k ≤ 8+depth n)
    (hits : ∀ n, PortionHit r.b A (r.b^(8+depth n)) (lo n) (hi n) (x n) (τ n) (w n))
    (phases : ∀ n, ∃ p, allow p ∧ PortionPhase r.b A (lo n) (hi n) (x n) p)
    (hst : s < t) (ht : t ≤ r.b^8) :
    LinePrice.Approximable r z d a A depth
      (LinePrice.recordSample r depth (hitRecords r.b (fun n => 8+depth n) lo hi x)) s t := by
  have hb2 : 2 ≤ r.b := by omega
  obtain ⟨R,_⟩ := actual_records hb2 deep hits
  apply LinePrice.approximable_of_often_high R hz hst ht
  intro i _ hit P Q hp _ high
  obtain ⟨M,D,V,σ,W,_,match'⟩ :=
    extract_windows hb hz hp deep hits (Nat.lt_of_lt_of_le hit ht) high
  have left (n) : (W n).Phased allow := by
    obtain ⟨_,l,h,ex⟩ := match' n
    unfold RecordWindow.Phased
    rw [l,h,ex]
    exact phases (σ n)
  obtain ⟨L,paid⟩ := SelectedLine.extract (r:=r) W
  exact ⟨L.coefficient,L.exponent,price left L,paid⟩

end Classification.General
