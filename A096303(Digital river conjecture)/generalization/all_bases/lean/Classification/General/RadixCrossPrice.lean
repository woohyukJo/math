import Classification.General.RadixCrossExclusion

/-! An exact price comparison at a child cut excludes every cofinal family of polynomial-size launches. The launch constant need not be known beforehand. -/
namespace Classification.General.Radix
namespace Crossing
open Matched

variable {b k h j i m n t r u w y F K H E L M R Q U W V N d s p q l lo hi : Nat}
  {D A π : Int} {allow : Int → Prop} {x : Nat → Nat}

variable {τ : Nat → Nat}

variable {σ : Nat → Nat}

open Mass LinePrice DigitBand
variable {T : Nat} {z : Weight} {rate : Rate} {a : Int}

theorem exclude_child (hb : 3≤b) (hz : z.Valid) (short : U<b) (time : M+1≤U)
    (rotate : ∀ k, N≤k → Rotates (b^k) allow) (price : Bound b z A allow rate)
    (gap : Timing.Strict b z rate U 0) : ¬Reaches b 0 M A allow := by
  rintro ⟨E,many⟩
  obtain ⟨d,l,r,strict⟩ := gap.refine hb hz short (by omega)
  obtain ⟨K,stop⟩ := strict.exclude hb hz (Nat.succ_pos _) l r rotate price
  obtain ⟨J,room⟩ := SiteTiming.cubic_small (by omega : 2≤b) (b^(d+1)*E)
  obtain ⟨h,large,⟨tr⟩⟩ := many (J+K+d)
  obtain ⟨k,eq⟩ := Nat.exists_eq_add_of_le (by omega : d≤h)
  have size := room (h+1) (by omega)
  dsimp only at size
  rw [Nat.mul_assoc,show h+1=d+1+k by omega,Nat.pow_add b (d+1) k] at size
  have le := Nat.le_of_mul_le_mul_left size (Nat.pow_pos (by omega))
  have start := tr.start
  rw [Nat.zero_mul,Nat.zero_add,show h+1=d+1+k by omega] at start
  have low : tr.x tr.lo≤(0*b^d+1)*b^k := by
    rw [Nat.zero_mul,Nat.zero_add,Nat.one_mul]
    rw [Nat.mul_add] at le;omega
  have input := tr.hit
  rw [show h+1=d+1+k by omega] at input
  have endAt := stop k (by omega) input tr.ok tr.phase low
  have top := tr.time
  have more := Nat.mul_le_mul_right (b^h) time
  have power : b^h=b^d*b^k := by rw [eq,Nat.pow_add]
  rw [power] at top more
  rw [Nat.succ_mul, Nat.mul_assoc] at endAt
  omega

def signedRate (z : Weight) (d m : Nat) : Rate :=
  ⟨z.q^d*z.n^m,z.n^d*z.q^m⟩

theorem adjust (hb : 128≤b) (weight : Timing.WeightBounds b z T p)
    (cap : p≤b) (top : a≤↑b) (span : a-D≤↑T)
    (prices : Timing.Floors b D a p allow)
    (offset : A-a+↑m≤↑d) : Bound b z A allow (signedRate z d m) := by
  intro c v line
  have base := weight.compare hb cap top span prices (A:=a) (j:=0) (by omega) line
  let X := Rate.pow ⟨geom z b,z.q^(b-1)⟩ v
  let l := (c-A).toNat
  let r := (-(c-A)).toNat
  have le : OrderedCharge.Compare z X.num X.den (l+d) (r+m) :=
    OrderedCharge.Compare.move weight.valid base (by unfold l r;omega)
  change X.num*(z.n^l*z.q^r)*(z.n^d*z.q^m)≤z.q^d*z.n^m*(X.den*(z.q^l*z.n^r))
  calc
    _ = X.num*z.n^(l+d)*z.q^(r+m) := by rw [Nat.pow_add,Nat.pow_add];ac_rfl
    _ ≤ X.den*z.q^(l+d)*z.n^(r+m) := le
    _ = _ := by rw [Nat.pow_add,Nat.pow_add];ac_rfl
end Crossing

end Classification.General.Radix
