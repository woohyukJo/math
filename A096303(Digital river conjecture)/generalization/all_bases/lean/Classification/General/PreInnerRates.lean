import Classification.General.PreInnerPrice
import Classification.General.HighLine

/-!
The two coarse price tests require just two bounds for realized lines.
The high exponents use the existing bound c > floor(b^v / 2).
The weak weight can therefore be chosen without a separate v = 2
charge estimate.
-/
namespace Classification.General.PreInner

open Mass LinePrice DigitBand Projection
open LinePortion (Realizes)
open OrderedCharge (Compare)

def slow (b : Nat) := (b+1)/2+5
def fast (b : Nat) := b^2/2-1

def Calibrated (b : Nat) (z : Weight) : Prop :=
  z.Valid ∧ z.q^(b-1)*z.q^(slow b) ≤ geom z b*z.n^(slow b) ∧
    geom z b*z.n^(fast b) ≤ z.q^(b-1)*z.q^(fast b)

/-- These conditions involve no weights or clock cuts. -/
structure Rates (b : Nat) : Prop where
  low : ∀ c v, v ≤ 0 → Realizes b c v (StableNonzero b) → 2-↑(slow b) ≤ c
  unit : ∀ c, Realizes b c 1 (StableNonzero b) → 2 ≤ c

variable {b j d K : Nat} {A c v : Int} {z y : Weight}

theorem exponent (hb : 128 ≤ b) (n : Nat) : fast b*(n+1)+1 ≤ b^(n+2)/2 := by
  have sq := Nat.mul_le_mul hb hb
  rw [← Nat.pow_two b] at sq
  have step : 2*(fast b+1) ≤ b^2 := by unfold fast; omega
  have big := Nat.mul_le_mul step (pow_grows (by omega : 2 ≤ b) n)
  rw [Nat.mul_assoc,Nat.succ_mul (fast b),← Nat.pow_add,Nat.add_comm 2] at big
  rw [show n.succ=n+1 from rfl] at big
  omega

private theorem down (hb : 128 ≤ b) (cal : Calibrated b z) (n : Nat) :
    Compare z ((z.q^(b-1))^n*z.q^(b-1)) ((geom z b)^n*geom z b) 0 (slow b) := by
  have le := PreNarrow.head_le cal.1 (by omega : 1 ≤ b)
  unfold Compare
  rw [Nat.pow_zero,Nat.pow_zero,Nat.mul_one,Nat.mul_one,Nat.mul_assoc,Nat.mul_assoc (geom z b^n)]
  exact Nat.mul_le_mul (Nat.pow_le_pow_left le n) cal.2.1

private theorem up (cal : Calibrated b z) (n : Nat) :
    Compare z ((geom z b)^(n+1)*z.q^(b-1)) ((z.q^(b-1))^(n+1)*geom z b) (fast b*n) 0 := by
  unfold Compare
  rw [Nat.pow_zero,Nat.pow_zero,Nat.mul_one,Nat.mul_one,Nat.pow_succ (geom z b) n,
    Nat.pow_succ (z.q^(b-1)) n,Nat.pow_mul _ (fast b),Nat.pow_mul _ (fast b)]
  calc
    _ = (geom z b*z.n^(fast b))^n*(geom z b*z.q^(b-1)) := by rw [Nat.mul_pow]; ac_rfl
    _ ≤ (z.q^(b-1)*z.q^(fast b))^n*(geom z b*z.q^(b-1)) :=
      Nat.mul_le_mul_right _ (Nat.pow_le_pow_left cal.2.2 _)
    _ = _ := by rw [Nat.mul_pow]; ac_rfl

private theorem compare_price (hb : 128 ≤ b) (rates : Rates b)
    (cal : Calibrated b z) (line : Realizes b c v (StableNonzero b)) :
    let W := Rate.pow ⟨geom z b,z.q^(b-1)⟩ v
    Compare z (W.num*z.q^(b-1)) (W.den*geom z b) (c-2).toNat (-(c-2)).toNat := by
  simp only [Rate.pow]
  cases v with
  | negSucc n =>
    have := rates.low _ _ (by omega) line
    simp only [Int.toNat_negSucc,Int.neg_negSucc,Int.toNat_ofNat,Nat.pow_zero,Nat.one_mul]
    exact OrderedCharge.Compare.move cal.1 (down hb cal (n+1)) (by omega)
  | ofNat j =>
    have neg : (-(Int.ofNat j)).toNat = 0 := by rw [Int.ofNat_eq_coe]; omega
    rw [neg]
    simp only [Int.ofNat_eq_coe,Int.toNat_ofNat,Nat.pow_zero,Nat.mul_one]
    cases j with
    | zero =>
      have := rates.low _ _ (by decide) line
      exact OrderedCharge.Compare.move cal.1 (down hb cal 0) (by omega)
    | succ n =>
      apply OrderedCharge.Compare.move cal.1 (up cal n)
      cases n with
      | zero =>
        have := rates.unit _ line
        rw [Nat.mul_zero]
        omega
      | succ n =>
        have large := line.high_line (by omega) (by omega)
        have bound := exponent hb n
        change (↑(b^(n+2)/2 : Nat) : Int) < c at large
        omega

theorem Rates.support (rates : Rates b) (hb : 128 ≤ b) (cal : Calibrated b z) :
    Supports b z := by
  refine ⟨cal.1,?_⟩
  intro c v line
  let W := Rate.pow ⟨geom z b,z.q^(b-1)⟩ v
  let i := (c-2).toNat
  let k := (-(c-2)).toNat
  have le := compare_price hb rates cal line
  change W.num*(z.n^i*z.q^k)*z.q^(b-1) ≤ geom z b*(W.den*(z.q^i*z.n^k))
  calc
    _ = W.num*z.q^(b-1)*z.n^i*z.q^k := by ac_rfl
    _ ≤ W.den*geom z b*z.q^i*z.n^k := le
    _ = _ := by ac_rfl

theorem Rates.local_exit {m α : Nat} (rates : Rates b) (band : Band b A)
    (left : Calibrated b z) (right : Calibrated b y) (tests : Tests b j d A z y)
    (fac : b-1 = 2^α*m) (hm : m%2=1) (hK : denominator b ≤ K) :
    ∃ T W, LocalExitLaw b m T W K A :=
  tests.local_exit band (rates.support band.base left) (rates.support band.base right) fac hm hK

end Classification.General.PreInner
