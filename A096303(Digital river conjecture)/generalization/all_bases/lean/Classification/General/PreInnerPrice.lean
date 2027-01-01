import Classification.General.PreInnerDual
import Classification.General.PreNarrowGap
import Classification.General.OrderedStep

/-!
Two rational weight tests for FastBand. Both prices are compared at
coefficient two. Multiplying by the power for the difference of the
actual coefficient then recovers the desired two strict inequalities.
-/
namespace Classification.General.PreInner

open Mass LinePrice DigitBand Projection
open OrderedCharge (Compare)

variable {b k j d m l K : Nat} {A a : Int} {z y : Weight}

def Supports (b : Nat) (z : Weight) : Prop :=
  z.Valid ∧ Bound b z 2 (StableNonzero b) ⟨geom z b,z.q^(b-1)⟩

def Tests (b j d : Nat) (A : Int) (z y : Weight) : Prop :=
  0 < j ∧ j < b ∧ 0 < d ∧ d < b ∧
  z.q^(A-2).toNat * before z b d < z.n^(A-2).toNat * (geom z b-before z b j) ∧
  y.q^(A-1).toNat * (geom y b-before y b d) < y.n^(A-1).toNat * before y b j

private theorem Supports.adjust (src : Supports b z) (cost : a ≤ 2+↑l-↑m) :
    Bound b z a (StableNonzero b)
      ⟨geom z b*z.q^l*z.n^m,z.q^(b-1)*z.n^l*z.q^m⟩ := by
  intro c v line
  let W := Rate.pow ⟨geom z b,z.q^(b-1)⟩ v
  let X := W.num*z.q^(b-1)
  let Y := W.den*geom z b
  let e := (c-2).toNat
  let f := (-(c-2)).toNat
  let i := (c-a).toNat
  let j := (-(c-a)).toNat
  have base := src.2 c v line
  change W.num*(z.n^e*z.q^f)*z.q^(b-1) ≤ geom z b*(W.den*(z.q^e*z.n^f)) at base
  have compare : Compare z X Y e f := by
    unfold Compare X Y
    exact Nat.le_trans (Nat.le_of_eq (by ac_rfl)) (Nat.le_trans base (Nat.le_of_eq (by ac_rfl)))
  have adjusted := OrderedCharge.Compare.move (k := i+l) (l := j+m) src.1 compare
    (by unfold e f i j; omega)
  change W.num*(z.n^i*z.q^j)*(z.q^(b-1)*z.n^l*z.q^m) ≤
    geom z b*z.q^l*z.n^m*(W.den*(z.q^i*z.n^j))
  calc
    _ = X*z.n^(i+l)*z.q^(j+m) := by unfold X; rw [Nat.pow_add _ i, Nat.pow_add _ j]; ac_rfl
    _ ≤ Y*z.q^(i+l)*z.n^(j+m) := adjusted
    _ = _ := by unfold Y; rw [Nat.pow_add _ i, Nat.pow_add _ j]; ac_rfl

theorem Tests.coarse (test : Tests b j d A z y) (hb : 3 ≤ b)
    (left : Supports b z) (right : Supports b y) : Coarse b A := by
  obtain ⟨hj,hj',hd,hd',first,last⟩ := test
  refine dual hb hj hj' hd hd' ?_ ?_
  · let l := (A-2).toNat
    refine ⟨z,_,left.1,left.adjust (l := l) (m := 0) (by unfold l; omega),?_⟩
    rw [before_zero,Nat.sub_zero]
    change geom z b*z.q^l*z.n^0*(z.q^(b-1)*before z b d) <
      z.q^(b-1)*z.n^l*z.q^0*(geom z b*(geom z b-before z b j))
    have h := Nat.mul_lt_mul_of_pos_left first
      (Nat.mul_pos (geom_pos left.1 (by omega : 0 < b)) (Nat.pow_pos (n := b-1) left.1.qpos))
    rw [Nat.pow_zero,Nat.pow_zero,Nat.mul_one,Nat.mul_one]
    unfold l
    exact Nat.lt_of_le_of_lt (Nat.le_of_eq (by ac_rfl)) (Nat.lt_of_lt_of_le h (Nat.le_of_eq (by ac_rfl)))
  intro a ha
  let l := (A-1).toNat
  let m := b-j
  refine ⟨y,_,right.1,right.adjust (l := l) (m := m) (by unfold m l; omega),?_⟩
  rw [before_all]
  have tail : geom y b - before y b (b-j) = y.n^m*geom y j := by
    have e := PreNarrow.join right.1 (b-j) j
    rw [Nat.sub_add_cancel (by omega)] at e
    rw [before,Nat.sub_sub_self (by omega),e,Nat.add_sub_cancel_left]
  rw [tail]
  rw [show before y b j = geom y j*y.q^(b-j) from rfl] at last
  change geom y b*y.q^l*y.n^m*(y.q^(b-1)*(geom y b-before y b d)) <
    y.q^(b-1)*y.n^l*y.q^m*(geom y b*(y.n^m*geom y j))
  have h := Nat.mul_lt_mul_of_pos_left last
    (Nat.mul_pos (Nat.mul_pos (geom_pos right.1 (by omega : 0 < b))
      (Nat.pow_pos (n := b-1) right.1.qpos)) (Nat.pow_pos (n := m) right.1.1))
  unfold m l at *
  exact Nat.lt_of_le_of_lt (Nat.le_of_eq (by ac_rfl)) (Nat.lt_of_lt_of_le h (Nat.le_of_eq (by ac_rfl)))

theorem Tests.local_exit {M α : Nat} (test : Tests b j d A z y) (band : Band b A)
    (left : Supports b z) (right : Supports b y)
    (fac : b-1 = 2^α*M) (hm : M%2=1) (hK : denominator b ≤ K) :
    ∃ T W, LocalExitLaw b M T W K A := by
  have hb := band.base
  exact band.local_exit fac hm hK (test.coarse (by omega) left right)

end Classification.General.PreInner
