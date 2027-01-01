import Classification.General.RadixPowerGap
import Classification.General.PreDelayPrice

/-! A near-uniform digit mass retaining at least 127/128 of every digit. This permits a gap of 17b/25 at large radices. -/
namespace Classification.General.Radix
namespace Wide

open Mass Matched LinePortion DigitBand
variable {b i j k L R₀ g u v w : Nat} {C A d p : Int} {allow : Int → Prop}

def z (b : Nat) : Weight := ⟨128*b-1,128*b⟩
def T (b : Nat) := (z b).q^(b-1)
def G (b : Nat) := geom (z b) b

theorem valid (hb : 128 ≤ b) : (z b).Valid := by
  change 0 < 128*b-1 ∧ 128*b-1 < 128*b
  omega

theorem one_digit (hb : 128 ≤ b) (hi : i ≤ b) :
    127*(z b).q^i ≤ 128*(z b).n^i := by
  have h := power_difference (q:=128*b) (n:=128*b-1) (by omega) i
  have le := Nat.mul_le_mul_right ((128*b)^i) hi
  rw [Nat.mul_comm _ (128*b),Nat.mul_comm ((128*b-1)^i)] at h
  change 127*(128*b)^i ≤ 128*(128*b-1)^i
  apply Nat.le_of_mul_le_mul_left _ (by omega : 0 < b)
  rw [← Nat.mul_assoc,← Nat.mul_assoc b 128,Nat.mul_comm b 128]
  have aux : 128*b*(128*b)^i = b*127*(128*b)^i+b*(128*b)^i := by
    rw [← Nat.add_mul,show b*127+b=128*b by omega]
  omega

theorem digit_cost (hb : 128 ≤ b) (hi : i < b) :
    127*T b ≤ 128*digit (z b) b i := by
  have h := Nat.mul_le_mul_right ((z b).q^(b-1-i))
    (one_digit hb (Nat.le_of_lt hi))
  rw [Nat.mul_assoc,Nat.mul_assoc 128,← Nat.pow_add,Nat.add_sub_of_le (by omega : i ≤ b-1)] at h
  exact h

theorem tail_cost (hb : 128 ≤ b) (hj : j ≤ b) :
    127*((b-j)*T b) ≤ 128*(G b-before (z b) b j) := by
  have hz := valid hb
  have all : before (z b) b j + sumLevels (fun i => digit (z b) b (j+i)) (b-j) = G b := by
    rw [← sumLevels_digit hz hj,← sumLevels_split,Nat.add_sub_of_le hj,
      sumLevels_digit hz (Nat.le_refl b),before_all]
    rfl
  change _ ≤ 128*(G b-_)
  rw [← all,Nat.add_sub_cancel_left,← sumLevels_const (T b) (b-j),← sumLevels_mul,← sumLevels_mul]
  apply sumLevels_le
  intro i hi
  exact digit_cost hb (by omega)

theorem slow (hb : 128 ≤ b) : T b*(z b).q^b ≤ G b*(z b).n^b := by
  have total := tail_cost hb (Nat.zero_le b)
  rw [before_zero,Nat.sub_zero,Nat.sub_zero] at total
  have size := Nat.mul_le_mul_right (T b) hb
  have large : 2*T b ≤ G b := by omega
  have cost := one_digit hb (Nat.le_refl b)
  calc
    _ ≤ T b*(2*(z b).n^b) := Nat.mul_le_mul_left _ (by omega)
    _ = 2*T b*(z b).n^b := by ac_rfl
    _ ≤ _ := Nat.mul_le_mul_right _ large

theorem scale (hb : 10000≤b) : 128*b*60^(b/320)≤163^(b/320) := by
  let e := b/320
  have big (i : Nat) (l : 31≤i) : 128*(320*i+319)≤2^i := by
    obtain ⟨n,rfl⟩ := Nat.exists_eq_add_of_le l
    clear l
    induction n with
    | zero => decide
    | succ n ih =>
      rw [show 31+n.succ=31+n+1 by omega,Nat.pow_succ];omega
  have bound : 128*b≤2^e := Nat.le_trans (by unfold e;omega : 128*b≤128*(320*e+319))
    (big e (by unfold e;omega))
  apply Nat.le_trans (Nat.mul_le_mul_right _ bound)
  rw [← Nat.mul_pow]
  exact Nat.pow_le_pow_left (by decide) _

theorem calibrated (hb : 10000≤b) : PreDelay.Calibrated b b (z b) := by
  have ok : 128≤b := by omega
  refine ⟨valid ok,slow ok,?_⟩
  have le : 128*b*(b/320)≤PreObserve.M b := by
    have large := Nat.mul_le_mul_right b
      (by omega : 128*(b/320)≤12*((b-4)/24))
    rw [Nat.mul_right_comm 128,Nat.mul_right_comm 12] at large
    exact large
  have rate := Crossing.power_gap (by omega : 2≤128*b) (scale hb) le
  have bound : b*(z b).n^PreObserve.M b≤(z b).q^PreObserve.M b :=
    Nat.le_trans (Nat.mul_le_mul_right _ (by omega : b≤128*b)) rate
  have cap := PreNarrow.cap (valid ok) (by omega : 1≤b)
  exact Nat.le_trans (Nat.mul_le_mul_right _ cap)
    (by rw [Nat.mul_comm b,Nat.mul_assoc];exact Nat.mul_le_mul_left _ bound)

def rate (b : Nat) : LinePrice.Rate := ⟨G b,T b⟩

theorem lines (hb : 10000≤b) (span : (g:Int)-d≤↑b)
    (top : g≤b) (le : A≤↑g)
    (peak : LinearPeak b d L allow) (fast : ∀ c, Realizes b c 1 allow → ↑g≤c) :
    Bound b (z b) A allow (rate b) := by
  intro c v line
  have high : (g:Int)≤↑b := by omega
  have h := PreDelay.comparison (by omega) span high le peak fast (calibrated hb) line
  let W := PreDelay.level b (z b) v
  let l := (c-A).toNat
  let r := (-(c-A)).toNat
  change W.num*((z b).n^l*(z b).q^r)*T b≤G b*(W.den*((z b).q^l*(z b).n^r))
  calc
    _ = W.num*T b*(z b).n^l*(z b).q^r := by ac_rfl
    _ ≤ W.den*G b*(z b).q^l*(z b).n^r := h
    _ = _ := by ac_rfl
end Wide

end Classification.General.Radix
