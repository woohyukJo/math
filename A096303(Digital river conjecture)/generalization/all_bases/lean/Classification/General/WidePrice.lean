import Classification.General.DigitBand
import Classification.General.StartCriterion

/-!
Two Bernoulli weights for the width-three groups. The first keeps
the path below the first cut for two short clock cells. The second
bounds what can be gained after delaying at the first cut.
-/
namespace Classification.General.WidePrice

open Mass LinePortion LinePrice DigitBand Matched

def lower : Weight := ⟨3,4⟩
def upper (b : Nat) : Weight := ⟨2^(b+1)+3,2^(b+2)⟩

def left (b : Nat) : Request := ⟨b,5,0,0,2,2⟩
def right (b : Nat) : Request := ⟨b,5,1,1,1,0⟩
def power (z : Weight) (m : Nat) : Rate := ⟨z.n^m,z.q^m⟩

def gapCheck (b : Nat) (z : Weight) (R : Rate) (u v w : Nat) : Bool :=
  decide (R.num*(before z b v-before z b u) < R.den*(geom z b-before z b w))

def check (b : Nat) :=
  scalarCheck (left b) lower && gapCheck b lower ⟨1,1⟩ 0 2 2 &&
  scalarCheck (right b) (upper b) &&
  gapCheck b (upper b) (power (upper b) (b-2)) 2 b (b-1)

theorem prices : (List.range 85).all (fun n => check (43+n)) = true := by
  decide +kernel

variable {b K m : Nat} {a c d v : Int} {z : Weight} {allow : Int → Prop}

theorem tests (hb : 43 ≤ b) (top : b ≤ 127) :
    Scalar (left b) lower ∧ Gap b lower ⟨1,1⟩ 0 2 2 ∧
    Scalar (right b) (upper b) ∧ Gap b (upper b) (power (upper b) (b-2)) 2 b (b-1) := by
  have ok : check (43+(b-43)) = true :=
    List.all_eq_true.mp prices _ (List.mem_range.mpr (show b-43 < 85 by omega))
  rw [Nat.add_sub_of_le hb] at ok
  simp only [check,Bool.and_eq_true,gapCheck,decide_eq_true_eq] at ok
  exact ⟨scalar_sound ok.1.1.1,ok.1.1.2,scalar_sound ok.1.2,ok.2⟩

theorem shift (hz : z.Valid) (h : (lineRate b z a c v).LE ⟨1,1⟩) (m : Nat) :
    (lineRate b z (a-m) c v).LE (power z m) := by
  let R := Rate.pow ⟨geom z b,z.q^(b-1)⟩ v
  have ok : OrderedCharge.Compare z R.num R.den (c-a).toNat (-(c-a)).toNat := by
    change R.num*(_*_)*1 ≤ 1*(R.den*(_*_)) at h
    rw [Nat.mul_one,Nat.one_mul,← Nat.mul_assoc,← Nat.mul_assoc] at h
    exact h
  have raised := OrderedCharge.Compare.move (k:=(c-(a-m)).toNat)
    (l:=(-(c-(a-m))).toNat+m) hz ok (by omega)
  unfold OrderedCharge.Compare at raised
  rw [Nat.pow_add z.q, Nat.pow_add z.n _ m, ← Nat.mul_assoc, ← Nat.mul_assoc,
    Nat.mul_comm _ (z.n^m), Nat.mul_assoc R.num, Nat.mul_assoc R.den] at raised
  exact raised

theorem left_price (hb : 43 ≤ b) (top : b ≤ 127) (cap : d ≤ ↑((b+2)/3 : Nat))
    (peak : LinearPeak b d K allow)
    (speed : ∀ c, Realizes b c 1 allow → d+5 ≤ c) :
    Bound b lower d allow ⟨1,1⟩ := by
  intro c v line
  have P : Parameters (left b) d d d d := ⟨by omega,by omega,cap,by simp [left],by simp [left]⟩
  have h := scalar_bound (tests hb top).1 P
    (line.permitted_of_peak (q:=left b) (by change 11 ≤ b; omega) peak
      (fun _ => line.coefficient_lower (by omega) peak)
      (fun eq => speed c (eq ▸ line)))
  rw [show (left b).u-(d-d).toNat = 0 by simp [left],Nat.pow_zero,Nat.pow_zero] at h
  exact h

theorem right_price (hb : 43 ≤ b) (top : b ≤ 127) (cap : a ≤ ↑((b+2)/3 : Nat))
    (peak : LinearPeak b (a-1) K allow)
    (unit : ∀ c, Realizes b c 0 allow → a ≤ c)
    (speed : ∀ c, Realizes b c 1 allow → a+5 ≤ c) :
    Bound b (upper b) (a-↑(b-2 : Nat)) allow (power (upper b) (b-2)) := by
  intro c v line
  have P : Parameters (right b) (a-1) a a a :=
    ⟨by omega,by omega,cap,by simp [right]; omega,by simp [right]; omega⟩
  have h := scalar_bound (tests hb top).2.2.1 P
    (line.permitted_of_peak (q:=right b) (by change 11 ≤ b; omega) peak
      (fun eq => unit c (eq ▸ line)) (fun eq => speed c (eq ▸ line)))
  rw [show (right b).u-(a-(a-1)).toNat = 0 by simp [right]; omega,Nat.pow_zero,Nat.pow_zero] at h
  exact shift (tests hb top).2.2.1.weight h (b-2)

structure Cuts (b : Nat) (a : Int) (allow : Int → Prop) (K k : Nat) : Prop where
  first : Excludes b (a-1) allow 0 2 2 0 k
  last : Excludes b (a-↑(b-2 : Nat)) allow 2 b (b-1) K (k+1)

theorem eventually (hb : 43 ≤ b) (top : b ≤ 127) (cap : a ≤ ↑((b+2)/3 : Nat))
    (rot : ∀ j, 8 ≤ j → Rotates (b^j) allow)
    (peak : LinearPeak b (a-1) K allow)
    (unit : ∀ c, Realizes b c 0 allow → a ≤ c)
    (speed : ∀ c, Realizes b c 1 allow → a+5 ≤ c) (L : Nat) :
    ∃ H, ∀ k ≥ H, Cuts b a allow L k := by
  have T := tests hb top
  have slow (c : Int) (line : Realizes b c 1 allow) : (a-1)+5 ≤ c := by
    have := speed c line
    omega
  obtain ⟨I,first⟩ := DigitBand.eventual (by omega : 3 ≤ b) T.1.weight
    (by decide : 0 < 2) (by omega) (by omega : 2 ≤ b) rot
    (left_price hb top (by omega) peak slow) T.2.1 0
  obtain ⟨J,last⟩ := DigitBand.eventual (by omega : 3 ≤ b) T.2.2.1.weight
    (by omega : 2 < b) (Nat.le_refl _) (by omega : b-1 ≤ b) rot
    (right_price hb top cap peak unit speed) T.2.2.2 L
  exact ⟨I+J,fun k hk => ⟨first k (by omega), last _ (by omega)⟩⟩

end Classification.General.WidePrice
