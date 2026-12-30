import Classification.General.OrderedWide

/-!
OrderedCharge (2) and (5). The potential is an integer in units of 1/S.
Finite transitions can be enumerated by the signed row displacement l
and the destination units digit. The phase congruence determines exactly
the allowed jumps J = b*l + v − w.
-/

namespace Classification.General.OrderedCharge
open Mass

structure Data where
  p : Nat
  M : Nat
  T : Nat
  S : Nat
  H : Nat → Nat → Nat

def Data.A (D : Data) := D.M + D.T - 1
def Data.gap (D : Data) (b : Nat) := b*(D.T+1) - (D.p + 2*(b-1))
def Data.atRow (D : Data) (q d w : Nat) := q*D.S + D.H d w

def double (b d : Nat) := 2*d % (b-1)
def jump (b w v : Nat) (l : Int) := (b : Int)*l + v - w

abbrev Compare (z : Weight) (X Y i j : Nat) :=
  X*z.n^i*z.q^j ≤ Y*z.q^i*z.n^j

/-- X ≤ Y (n/q)^e, with the sign of the exponent handled before rounding. -/
abbrev Quote (z : Weight) (X Y : Nat) (e : Int) :=
  Compare z X Y (-e).toNat e.toNat

def Edge (b : Nat) (D : Data) (d w v : Nat) (l : Int) : Prop :=
  Quote (weight b) (l*D.S + D.H (double b d) v - D.H d w).toNat D.S
    ((D.p : Int)+w-jump b w v l)

structure Certificate (b : Nat) (allowed : Nat → Prop) (D : Data) : Prop where
  base : 11 ≤ b
  price : D.p ≤ b/2
  units : 0 < D.S
  shifts : 1 ≤ D.M ∧ D.M ≤ 9
  split : D.T = if D.M ≤ 5 then 4 else 5
  bound : ∀ d, allowed d → ∀ w < b, D.H d w ≤ D.M*D.S
  test : ∀ d, allowed d → ∀ w < b, ∀ v < b, ∀ l : Int,
    -(D.M : Int) < l → l ≤ D.T →
    (jump b w v l - 1) % ↑(b-1) = (d : Int) → Edge b D d w v l

variable {b n s t q u v w d g i j k l m X Y U : Nat}
  {z : Weight} {e a : Int} {D : Data} {allowed : Nat → Prop}

theorem Certificate.valid (cert : Certificate b allowed D) : (weight b).Valid :=
  OrderedCharge.valid (Nat.le_trans (by decide) cert.base)

theorem Certificate.wide (cert : Certificate b allowed D) : Wide (weight b) b D.A (D.gap b) :=
  wide_of_size cert.base cert.shifts cert.split cert.price

theorem Certificate.offset (cert : Certificate b allowed D) : D.A+1 = D.M+D.T := by
  have := cert.shifts.1
  unfold Data.A
  omega

theorem Certificate.margin (cert : Certificate b allowed D) :
    D.gap b + D.p + 2*(b-1) = b*(D.T+1) := by
  have split := cert.split
  have hT : 4 ≤ D.T := by split at split <;> omega
  have h := Nat.mul_le_mul_left b (by omega : 5 ≤ D.T+1)
  have := cert.price
  unfold Data.gap
  omega

private theorem shift (hz : z.Valid) :
    Compare z X Y (i+k) (j+k) ↔ Compare z X Y i j := by
  have pos : 0 < z.n^k*z.q^k := Nat.mul_pos (Nat.pow_pos hz.1) (Nat.pow_pos hz.qpos)
  have left : X*z.n^(i+k)*z.q^(j+k) = X*z.n^i*z.q^j*(z.n^k*z.q^k) := by
    rw [Nat.pow_add, Nat.pow_add]; ac_rfl
  have right : Y*z.q^(i+k)*z.n^(j+k) = Y*z.q^i*z.n^j*(z.n^k*z.q^k) := by
    rw [Nat.pow_add, Nat.pow_add]; ac_rfl
  unfold Compare
  rw [left, right]
  exact ⟨fun h => Nat.le_of_mul_le_mul_right h pos, Nat.mul_le_mul_right _⟩

theorem Compare.move (hz : z.Valid) (h : Compare z X Y i j)
    (le : i+l ≤ k+j) : Compare z X Y k l := by
  obtain ⟨m, eq⟩ := Nat.exists_eq_add_of_le le
  have inc := Nat.mul_le_mul ((shift (k := l) hz).mpr h)
    (Nat.pow_le_pow_left (Nat.le_of_lt hz.2) m)
  apply (shift (k := j) hz).mp
  unfold Compare
  rw [eq, Nat.add_comm l j, Nat.pow_add z.n (i+l), Nat.pow_add z.q (i+l),
    ← Nat.mul_assoc X, ← Nat.mul_assoc Y, Nat.mul_right_comm _ (z.n^m),
    Nat.mul_right_comm _ (z.q^m)]
  exact inc

theorem Quote.lower (hz : z.Valid) (h : Quote z X Y e) (le : a ≤ e) :
    Quote z X Y a := Compare.move hz h (by omega)

theorem Quote.scale (h : Quote z X Y e) (small : U ≤ X*m) : Quote z U (Y*m) e := by
  apply Nat.le_trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ small))
  unfold Quote Compare at *
  calc
    _ = X*z.n^(-e).toNat*z.q^e.toNat*m := by ac_rfl
    _ ≤ Y*z.q^(-e).toNat*z.n^e.toNat*m := Nat.mul_le_mul_right _ h
    _ = _ := by ac_rfl

/-- Transport a signed quote from the source row to the clock digit
    weight. The exponent relation is exact for a step at a = p−j. -/
theorem Quote.charge (hz : z.Valid) (h : Quote z X (Y*scaled z n s) e)
    (hs : s ≤ n) (ht : t ≤ n) (save : (t : Int)+j ≤ (s : Int)+e) :
    z.q^j * X ≤ z.n^j * Y * scaled z n t := by
  let i := (-e).toNat
  let l := e.toNat
  have raised : Compare z X (Y*z.q^n) i (l+s) := by
    unfold Compare
    rw [Nat.pow_add, Nat.pow_add]
    calc
      _ = X*z.n^i*z.q^l*z.q^s := by ac_rfl
      _ ≤ Y*scaled z n s*z.q^i*z.n^l*z.q^s := Nat.mul_le_mul_right _ h
      _ = Y*(scaled z n s*z.q^s)*z.q^i*z.n^l := by ac_rfl
      _ = _ := by rw [scaled_exact hs]; ac_rfl
  have out := Compare.move hz raised (by unfold i l; omega : i+(j+t) ≤ 0+(l+s))
  simp only [Compare, Nat.pow_zero, Nat.mul_one, Nat.pow_add] at out
  apply Nat.le_of_mul_le_mul_right _ (Nat.pow_pos hz.qpos (n := t))
  calc
    _ = X*(z.q^j*z.q^t) := by ac_rfl
    _ ≤ Y*z.q^n*(z.n^j*z.n^t) := out
    _ = z.n^j*Y*(z.n^t*z.q^n) := by ac_rfl
    _ = _ := by rw [← scaled_exact ht]; ac_rfl

theorem Certificate.large_exponent (cert : Certificate b allowed D) (hw : w < b)
    (size : u = q+D.T+1+s) (v : Nat) :
    (D.p : Int)+w-jump b w v ((u : Int)-q) ≤ -↑(D.gap b+b*s) := by
  have eq : (b : Int)*((u : Int)-q) = ↑(b*(D.T+1)+b*s : Nat) := by
    rw [show (u : Int)-q = ↑(D.T+1+s : Nat) by omega, ← Int.ofNat_mul,
      Nat.mul_add b (D.T+1)]
  rw [jump, eq]
  have := cert.margin
  omega

/-- The endpoint shifts are given in integer units of 1/S. The argument
    includes negative jumps with a positive net change in potential. -/
theorem Certificate.step (cert : Certificate b allowed D)
    (hd : allowed d) (next : allowed (double b d)) (hw : w < b) (hv : v < b)
    (hq : q < b^n) (phase : (jump b w v ((u : Int)-q)-1) % ↑(b-1) = (d : Int)) :
    let z := weight b
    let V := integral z b D.A n D.S
    Quote z (V (D.atRow u (double b d) v) - V (D.atRow q d w))
      (D.S * levelMass z b n q) ((D.p : Int)+w-jump b w v ((u : Int)-q)) := by
  let z := weight b
  let V := integral z b D.A n D.S
  let x := D.atRow q d w
  let y := D.atRow u (double b d) v
  have hb : 2 ≤ b := Nat.le_trans (by decide) cert.base
  have lo : q*D.S ≤ x := Nat.le_add_right _ _
  have high : y ≤ (u+D.M)*D.S := by
    unfold y Data.atRow
    rw [Nat.add_mul]
    exact Nat.add_le_add_left (cert.bound _ next _ hv) _
  change Quote z (V y-V x) _ _
  by_cases rising : x < y
  · by_cases short : u ≤ q+D.T
    · have start : q < u+D.M := by
        apply Nat.lt_of_not_le
        intro le
        have := Nat.mul_le_mul_right D.S le
        omega
      have tests := cert.test _ hd _ hw _ hv ((u : Int)-q) (by omega) (by omega) phase
      have finish : y ≤ (q+D.A+1)*D.S := by
        have := cert.offset
        exact Nat.le_trans high (Nat.mul_le_mul_right _ (by omega))
      have inc : V y ≤ V x + (y-x)*levelMass z b n q :=
        integral_bound hb cert.valid cert.units lo finish
      have length : (((u : Int)-q)*D.S + D.H (double b d) v - D.H d w).toNat = y-x := by
        rw [Int.sub_mul, ← Int.ofNat_mul, ← Int.ofNat_mul]
        unfold x y Data.atRow
        omega
      unfold Edge at tests
      rw [length] at tests
      rw [Nat.add_comm] at inc
      exact Quote.scale tests (Nat.sub_le_iff_le_add.mpr inc)
    · obtain ⟨s, size⟩ := Nat.exists_eq_add_of_le (by omega : q+D.T+1 ≤ u)
      have finish : y ≤ (q+(D.A+1+(s+1)))*D.S := by
        have := cert.offset
        exact Nat.le_trans high (Nat.mul_le_mul_right _ (by omega))
      have long : Quote z (V y-V x) (D.S*levelMass z b n q) (-↑(D.gap b+b*s)) := by
        simp only [Quote, Compare, Int.neg_neg, Int.toNat_ofNat,
          Int.toNat_of_nonpos (by omega : -(↑(D.gap b+b*s : Nat) : Int) ≤ 0),
          Nat.pow_zero, Nat.mul_one]
        exact cert.wide.integral_bound hb cert.valid hq cert.units s lo finish
      exact Quote.lower cert.valid long (cert.large_exponent hw size v)
  · have le : V y ≤ V x := integral_mono _ _ _ _ _ (Nat.le_of_not_gt rising)
    simp [Quote, Compare, Nat.sub_eq_zero_of_le le]

end Classification.General.OrderedCharge
