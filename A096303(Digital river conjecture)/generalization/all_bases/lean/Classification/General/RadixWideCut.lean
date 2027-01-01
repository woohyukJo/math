import Classification.General.RadixTimingCut
import Classification.General.PreObserveBand
import Classification.General.RadixWideWeight

/-! The two-digit time and one-digit position comparison for a large radix. Refinement gives an eventual bound on the exact trajectory. -/
namespace Classification.General.Radix
namespace Wide

open Mass Matched LinePortion DigitBand
variable {b i j k L R₀ g u v w : Nat} {C A d p : Int} {allow : Int → Prop}

theorem clock (hb : 128≤b) (cap : v≤b^2) :
    cumulative (z b) b 2 v≤v*(T b)^2 := by
  have base : 2≤b := by omega
  rw [← levelMass_cumulative base (valid hb) cap,← sumLevels_const]
  apply sumLevels_le
  exact fun _ hi => levelMass_le base (valid hb) (by omega)

theorem strict (hb : 128≤b) (cap : v≤b^2) (fit : w≤b)
    (gap : 128*v<127*(b-w)) : Timing.Refined b (z b) (rate b) 2 v (w*b) := by
  have hz := valid hb
  have tp : 0<T b := Nat.pow_pos hz.qpos
  have gp : 0<G b := geom_pos hz (by omega)
  have fee : v*T b<G b-before (z b) b w := by
    have weighted := Nat.mul_lt_mul_of_pos_right gap tp
    rw [Nat.mul_assoc,Nat.mul_assoc 127] at weighted
    exact Nat.lt_of_mul_lt_mul_left (Nat.lt_of_lt_of_le weighted (tail_cost hb fit))
  have le : G b*cumulative (z b) b 2 v < T b*(G b*(G b-before (z b) b w)) := by
    calc
      _ ≤ G b*(v*T b^2) := Nat.mul_le_mul_left _ (clock hb cap)
      _ = G b*T b*(v*T b) := by rw [Nat.pow_two];ac_rfl
      _ < G b*T b*(G b-before (z b) b w) := Nat.mul_lt_mul_of_pos_left fee (Nat.mul_pos gp tp)
      _ = _ := by ac_rfl
  have height := DigitBand.digit (z b) (by omega : 0<b) fit 1
  rw [Nat.pow_one,Nat.pow_one] at height
  change cumulative (z b) b 2 (w*b)=before (z b) b w*G b at height
  change G b*cumulative (z b) b 2 v+T b*cumulative (z b) b 2 (w*b)<T b*G b^2
  rw [height,Nat.pow_two,Nat.mul_comm (before _ _ _)]
  rw [Nat.mul_sub,Nat.mul_sub] at le
  omega

theorem exclusion (hb : 10000≤b) (ord : 0<v) (cap : v≤b^2) (fit : w≤b)
    (gap : 128*v<127*(b-w))
    (rot : ∀ j, R₀≤j → Rotates (b^j) allow)
    (price : Bound b (z b) A allow (rate b)) :
    ∃ N, ∀ k≥N, PreObserve.Exclusion b A allow 0 v w k := by
  have room : w*b≤b^2 := by rw [Nat.pow_two];exact Nat.mul_le_mul_right b fit
  have base : 128≤b := by omega
  obtain ⟨N,test⟩ := (strict base cap fit gap).exclude (by omega) (valid base) ord cap room rot price
  refine ⟨N,?_⟩
  intro k big l t τ s f p hit ok ph _ early init
  rw [Nat.add_comm k 2] at hit
  have entry : f l≤w*b*b^k := by rwa [Nat.mul_assoc,← Nat.pow_succ']
  exact Nat.not_lt.mpr early (test k big hit ok ph entry)
/-- The narrow-range comparison is retained for the small bases. -/
def Span (b : Nat) (g d : Int) :=
  5*(g-d)≤3*(b:Int) ∨ (10000≤b ∧ 25*(g-d)≤17*(b:Int))

theorem Span.bound (h : Span b A d) : 25*(A-d)≤17*(b:Int) := by
  unfold Span at h;omega

theorem initial (hb : 128≤b) (span : Span b g d) (gcap : g≤b)
    (rot : ∀ j, R₀≤j → Rotates (b^j) allow)
    (peak : LinearPeak b d L allow) (fast : ∀ c, Realizes b c 1 allow → ↑g≤c)
    (high : A≤↑g) (ord : 0<v) (cap : v≤b^2) (fit : w≤b)
    (gap : 5*((g:Int)-d)≤3*(b:Int) → 12*v<11*(b-w))
    (strong : 10000≤b → 128*v<127*(b-w)) :
    ∃ N, ∀ k≥N, PreObserve.Exclusion b A allow 0 v w k := by
  have cost := span.bound
  rcases span with old|⟨big,_⟩
  · exact PreObserve.eventual hb ord cap fit (by rw [Nat.sub_zero];exact gap old) rot
      (PreObserve.line_bound hb (by omega : (g:Int)-d≤↑b) (by omega) high peak fast)
  exact exclusion big ord cap fit (strong big) rot (lines big (by omega) gcap high peak fast)

end Wide

end Classification.General.Radix
