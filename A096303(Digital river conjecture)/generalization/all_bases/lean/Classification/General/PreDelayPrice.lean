import Classification.General.PreDelayEval
import Classification.General.PreObservePrice

/-! The weak weight from the two observations and a stronger weight
(b-5)/b share one line-price bound after a leading-digit shift. -/
namespace Classification.General.PreDelay

open Mass Matched LinePortion LinePrice DigitBand
open OrderedCharge (Compare)
open PreObserve (M)

variable {b j L : Nat} {z : Weight} {g A d c v : Int} {allow : Int → Prop}

def rate (b : Nat) (z : Weight) : Rate := ⟨N b z,D b z⟩

structure Calibrated (b j : Nat) (z : Weight) : Prop where
  weight : z.Valid
  low : T b z*z.q^j ≤ G b z*z.n^j
  high : G b z*z.n^M b ≤ T b z*z.q^M b

theorem valid (hb : 128 ≤ b) (strong : Bool) : (wt b strong).Valid := by
  cases strong
  · exact PreObserve.valid hb
  change 0 < b-5 ∧ b-5 < b
  omega

theorem choose (hb : 128 ≤ b) (pass : validStrong b = true) (strong : Bool) :
    ∃ j ≥ 3*b/5, Calibrated b j (wt b strong) := by
  cases strong
  · exact ⟨b,by omega,PreObserve.valid hb,PreObserve.slow hb,PreObserve.fast hb⟩
  have hz := valid hb true
  obtain ⟨lo,hi⟩ := of_decide_eq_true pass
  refine ⟨3*b/5,Nat.le_refl _,hz,lo,?_⟩
  have enough : 2*b ≤ M b := by
    have big := Nat.le_mul_of_pos_right (12*b) (by omega : 0 < (b-4)/24)
    unfold M
    omega
  obtain ⟨i,eq⟩ := Nat.exists_eq_add_of_le enough
  rw [eq,Nat.pow_add,Nat.pow_add,← Nat.mul_assoc,← Nat.mul_assoc]
  exact Nat.mul_le_mul hi (Nat.pow_le_pow_left (Nat.le_of_lt hz.2) _)

private theorem down (hb : 128 ≤ b) (price : Calibrated b j z) (n : Nat) :
    Compare z ((T b z)^n*T b z) ((G b z)^n*G b z) 0 j := by
  have le : T b z ≤ G b z := PreNarrow.head_le price.weight (by omega)
  unfold Compare
  rw [Nat.pow_zero,Nat.pow_zero,Nat.mul_one,Nat.mul_one,Nat.mul_assoc,Nat.mul_assoc (G b z^n)]
  exact Nat.mul_le_mul (Nat.pow_le_pow_left le n) price.low

private theorem up (price : Calibrated b j z) (n : Nat) :
    Compare z ((G b z)^(n+1)*T b z) ((T b z)^(n+1)*G b z) (M b*n) 0 := by
  unfold Compare
  rw [Nat.pow_zero,Nat.pow_zero,Nat.mul_one,Nat.mul_one,Nat.pow_succ (G b z) n,
    Nat.pow_succ (T b z) n,Nat.pow_mul _ (M b),Nat.pow_mul _ (M b)]
  calc
    _ = (G b z*z.n^M b)^n*(G b z*T b z) := by rw [Nat.mul_pow]; ac_rfl
    _ ≤ (T b z*z.q^M b)^n*(G b z*T b z) :=
      Nat.mul_le_mul_right _ (Nat.pow_le_pow_left price.high _)
    _ = _ := by rw [Nat.mul_pow]; ac_rfl

def level (b : Nat) (z : Weight) (v : Int) := Rate.pow ⟨G b z,T b z⟩ v

theorem comparison (hb : 128 ≤ b) (span : g-d ≤ ↑j) (cap : g ≤ ↑b) (high : A ≤ g)
    (peak : LinearPeak b d L allow) (speed : ∀ c, Realizes b c 1 allow → g ≤ c)
    (price : Calibrated b j z) (line : Realizes b c v allow) :
    let W := level b z v
    Compare z (W.num*T b z) (W.den*G b z) (c-A).toNat (-(c-A)).toNat := by
  have low := line.coefficient_lower (by omega) peak
  simp only [level,Rate.pow]
  cases v with
  | negSucc n =>
    simp only [Int.toNat_negSucc,Int.neg_negSucc,Int.toNat_ofNat,Nat.pow_zero,Nat.one_mul]
    exact OrderedCharge.Compare.move price.weight (down hb price (n+1)) (by omega)
  | ofNat k =>
    have neg : (-(Int.ofNat k)).toNat = 0 := by rw [Int.ofNat_eq_coe];omega
    rw [neg]
    simp only [Int.ofNat_eq_coe,Int.toNat_ofNat,Nat.pow_zero,Nat.mul_one]
    cases k with
    | zero =>
      exact OrderedCharge.Compare.move price.weight (down hb price 0) (by omega)
    | succ n =>
      apply OrderedCharge.Compare.move price.weight (up price n)
      cases n with
      | zero =>
        have := speed _ line
        rw [Nat.mul_zero]
        omega
      | succ n =>
        have large := line.high_line (by omega) (by omega)
        have bound := PreObserve.exponent hb n
        change (↑(b^(n+2)/2 : Nat) : Int) < c at large
        omega

theorem line_price (hb : 128 ≤ b) (span : 5*(g-d) ≤ 3*(b:Int)) (cap : g ≤ ↑b)
    (peak : LinearPeak b d L allow) (speed : ∀ c, Realizes b c 1 allow → g ≤ c)
    (pass : validStrong b = true) (high : A ≤ g) (strong : Bool) :
    Bound b (wt b strong) (A-↑(bump b)) allow (rate b (wt b strong)) := by
  obtain ⟨j,low,price⟩ := choose hb pass strong
  intro c v line
  let z := wt b strong
  let i := (c-(A-↑(bump b))).toNat
  let k := (-(c-(A-↑(bump b)))).toNat
  have h := comparison hb (by omega : g-d ≤ ↑j) cap high peak speed price line
  have moved := OrderedCharge.Compare.move (k:=i) (l:=k+bump b) price.weight h
    (by unfold i k; omega)
  let R := level b z v
  change R.num*(z.n^i*z.q^k)*(T b z*z.q^bump b) ≤
    G b z*z.n^bump b*(R.den*(z.q^i*z.n^k))
  calc
    _ = R.num*T b z*z.n^i*z.q^(k+bump b) := by rw [Nat.pow_add z.q k (bump b)]; ac_rfl
    _ ≤ R.den*G b z*z.q^i*z.n^(k+bump b) := moved
    _ = _ := by rw [Nat.pow_add z.n k (bump b)]; ac_rfl

end Classification.General.PreDelay
