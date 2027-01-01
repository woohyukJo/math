import Classification.General.RadixTimingDelay
import Classification.General.PreObservePrice

/-! Bound every realized line by one normalized price. Peak growth handles negative exponents, the two price floors handle exponents zero and one, and the high-line bound handles the rest. -/
namespace Classification.General.Radix
namespace Timing

open Mass Mass.Slack DigitBand LinePrice LinePortion Matched

variable {b k j d t w u v N T W G X E P Q M : Nat}
  {A a c slope : Int} {z : Weight} {rate : Rate} {allow : Int → Prop}

open OrderedCharge (Compare)
variable {p s R L K : Nat} {D C g : Int}

def ratio (z : Weight) (j : Nat) : Rate := ⟨z.q^j,z.n^j⟩

structure WeightBounds (b : Nat) (z : Weight) (T p : Nat) : Prop where
  valid : z.Valid
  slow : z.q^(b-1)*z.q^T≤geom z b*z.n^T
  fast : geom z b*z.n^p≤z.q^(b-1)*z.q^p

structure Floors (b : Nat) (D a : Int) (p : Nat) (allow : Int → Prop) : Prop where
  peak : ∃ K, LinearPeak b D K allow
  unit : ∀ c, Realizes b c 0 allow → a≤c
  speed : ∀ c, Realizes b c 1 allow → a+p≤c

theorem high_cost (hb : 128≤b) (cap : p≤b) (n : Nat) :
    b+p*(n+2)≤b^(n+2)/2 := by
  have grow := Nat.mul_le_mul_right b (pow_grows (by omega : 2≤b) n)
  have square := Nat.mul_le_mul_right (b^(n+1)) (by omega : 8≤b)
  have full := Nat.mul_le_mul_right (n+2) cap
  rw [← Nat.pow_succ,Nat.succ_eq_add_one,Nat.succ_mul] at grow
  rw [← Nat.pow_succ',Nat.succ_eq_add_one] at square
  rw [Nat.mul_add b,Nat.mul_comm b n] at full
  change 8*b^(n+1)≤b^(n+2) at square
  omega

theorem WeightBounds.compare (w : WeightBounds b z T p) (hb : 128≤b) (cap : p≤b)
    (top : a≤↑b) (span : a-D≤↑T) (prices : Floors b D a p allow)
    (offset : A-a≤↑j) (line : Realizes b c slope allow) :
    let W := Rate.pow ⟨geom z b,z.q^(b-1)⟩ slope
    Compare z W.num W.den ((c-A).toNat+j) (-(c-A)).toNat := by
  obtain ⟨_,peak⟩ := prices.peak
  have floor := line.coefficient_lower (by omega) peak
  have larger : z.q^(b-1)≤geom z b := PreNarrow.head_le w.valid (by omega)
  simp only [Rate.pow]
  cases slope with
  | negSucc n =>
    simp only [Int.toNat_negSucc,Int.neg_negSucc,Int.toNat_ofNat,Nat.pow_zero,Nat.one_mul]
    have low : Compare z ((z.q^(b-1))^(n+1)) ((geom z b)^(n+1)) 0 T := by
      rw [Compare,Nat.pow_zero,Nat.pow_zero,Nat.mul_one,Nat.mul_one,
        Nat.pow_succ _ n,Nat.pow_succ _ n,Nat.mul_assoc,Nat.mul_assoc (geom z b^n)]
      exact Nat.mul_le_mul (Nat.pow_le_pow_left larger _) w.slow
    exact low.move w.valid (by omega)
  | ofNat n =>
    have neg : (-(Int.ofNat n)).toNat=0 := by rw [Int.ofNat_eq_coe];omega
    rw [neg]
    simp only [Int.ofNat_eq_coe,Int.toNat_ofNat,Nat.pow_zero,Nat.mul_one]
    cases n with
    | zero =>
      have cost := prices.unit _ line
      exact OrderedCharge.Compare.move w.valid
        (by simp [Compare] : Compare z ((geom z b)^0) ((z.q^(b-1))^0) 0 0) (by omega)
    | succ n =>
      have pay : Compare z ((geom z b)^(n+1)) ((z.q^(b-1))^(n+1)) (p*(n+1)) 0 := by
        rw [Compare,Nat.pow_zero,Nat.pow_zero,Nat.mul_one,Nat.mul_one,
          Nat.pow_mul _ p,Nat.pow_mul _ p,← Nat.mul_pow,← Nat.mul_pow]
        exact Nat.pow_le_pow_left w.fast _
      apply pay.move w.valid
      cases n with
      | zero =>
        have cost := prices.speed _ line
        rw [Nat.mul_one];omega
      | succ n =>
        have high := line.high_line (by omega) (by omega)
        change (↑(b^(n+2)/2:Nat):Int)<c at high
        have bound : b+p*(n+1+1)≤b^(n+2)/2 := high_cost hb cap n
        omega

theorem WeightBounds.bound (w : WeightBounds b z T p) (hb : 128≤b) (cap : p≤b)
    (top : a≤↑b) (span : a-D≤↑T) (prices : Floors b D a p allow)
    (offset : A-a≤↑j) : Bound b z A allow (ratio z j) := by
  intro c v line
  have e := w.compare hb cap top span prices offset line
  let W := Rate.pow ⟨geom z b,z.q^(b-1)⟩ v
  let l := (c-A).toNat
  let r := (-(c-A)).toNat
  change W.num*(z.n^l*z.q^r)*z.n^j≤z.q^j*(W.den*(z.q^l*z.n^r))
  calc
    _ = W.num*z.n^(l+j)*z.q^r := by rw [Nat.pow_add];ac_rfl
    _ ≤ W.den*z.q^(l+j)*z.n^r := e
    _ = _ := by rw [Nat.pow_add];ac_rfl
end Timing

end Classification.General.Radix
