import Classification.General.PreObserveWeight
import Classification.General.WideMove

/-! Every realized line has price at most L at each comparison
coefficient up to g. The weak weight works uniformly in that range. -/
namespace Classification.General.PreObserve

open Mass LinePrice LinePortion Matched DigitBand
open OrderedCharge (Compare)

variable {b L : Nat} {g d A c v : Int} {allow : Int → Prop}

def rate (b : Nat) : Rate := ⟨G b,T b⟩

private theorem down (hb : 128 ≤ b) (n : Nat) :
    Compare (z b) ((T b)^n*T b) ((G b)^n*G b) 0 b := by
  have le : T b ≤ G b := PreNarrow.head_le (valid hb) (by omega)
  unfold Compare
  rw [Nat.pow_zero,Nat.pow_zero,Nat.mul_one,Nat.mul_one,Nat.mul_assoc,Nat.mul_assoc (G b^n)]
  exact Nat.mul_le_mul (Nat.pow_le_pow_left le n) (slow hb)

private theorem up (hb : 128 ≤ b) (n : Nat) :
    Compare (z b) ((G b)^(n+1)*T b) ((T b)^(n+1)*G b) (M b*n) 0 := by
  unfold Compare
  rw [Nat.pow_zero,Nat.pow_zero,Nat.mul_one,Nat.mul_one,Nat.pow_succ (G b) n,
    Nat.pow_succ (T b) n,Nat.pow_mul _ (M b),Nat.pow_mul _ (M b)]
  calc
    _ = (G b*(z b).n^M b)^n*(G b*T b) := by rw [Nat.mul_pow]; ac_rfl
    _ ≤ (T b*(z b).q^M b)^n*(G b*T b) :=
      Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (fast hb) _)
    _ = _ := by rw [Nat.mul_pow]; ac_rfl

theorem comparison (hb : 128 ≤ b) (span : g-d ≤ ↑b) (cap : g ≤ ↑b) (high : A ≤ g)
    (peak : LinearPeak b d L allow) (speed : ∀ c, Realizes b c 1 allow → g ≤ c)
    (line : Realizes b c v allow) :
    let W := Rate.pow (rate b) v
    Compare (z b) (W.num*T b) (W.den*G b) (c-A).toNat (-(c-A)).toNat := by
  have floor := line.coefficient_lower (by omega) peak
  simp only [rate,Rate.pow]
  cases v with
  | negSucc n =>
    simp only [Int.toNat_negSucc,Int.neg_negSucc,Int.toNat_ofNat,Nat.pow_zero,Nat.one_mul]
    exact OrderedCharge.Compare.move (valid hb) (down hb (n+1)) (by omega)
  | ofNat j =>
    have neg : (-(Int.ofNat j)).toNat = 0 := by rw [Int.ofNat_eq_coe];omega
    rw [neg]
    simp only [Int.ofNat_eq_coe,Int.toNat_ofNat,Nat.pow_zero,Nat.mul_one]
    cases j with
    | zero =>
      exact OrderedCharge.Compare.move (valid hb) (down hb 0) (by omega)
    | succ n =>
      apply OrderedCharge.Compare.move (valid hb) (up hb n)
      cases n with
      | zero =>
        have := speed _ line
        rw [Nat.mul_zero]
        omega
      | succ n =>
        have large := line.high_line (by omega) (by omega)
        have bound := exponent hb n
        change (↑(b^(n+2)/2 : Nat) : Int) < c at large
        omega

theorem line_bound (hb : 128 ≤ b) (span : g-d ≤ ↑b) (cap : g ≤ ↑b) (high : A ≤ g)
    (peak : LinearPeak b d L allow) (speed : ∀ c, Realizes b c 1 allow → g ≤ c) :
    Bound b (z b) A allow (rate b) := by
  intro c v line
  let W := Rate.pow (rate b) v
  let i := (c-A).toNat
  let j := (-(c-A)).toNat
  have strict := comparison hb span cap high peak speed line
  change W.num*((z b).n^i*(z b).q^j)*T b ≤ G b*(W.den*((z b).q^i*(z b).n^j))
  calc
    _ = W.num*T b*(z b).n^i*(z b).q^j := by ac_rfl
    _ ≤ W.den*G b*(z b).q^i*(z b).n^j := strict
    _ = _ := by ac_rfl

end Classification.General.PreObserve
