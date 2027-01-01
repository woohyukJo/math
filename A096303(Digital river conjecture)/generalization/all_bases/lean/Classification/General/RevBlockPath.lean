import Classification.General.RevBlockStep

/-! The physical clock decreases, so prefix mass is summed by
reversing the interval. A sufficiently deep common digit denominator
can always be chosen after the finite portion is fixed. -/
namespace Classification.General.RevBlock
open Mass Block
open OrderedCharge (Quote Compare weight)

def num (b : Nat) (A : Int) := (b-1)^A.toNat * b^(-A).toNat
def divr (b : Nat) (A : Int) := b^A.toNat * (b-1)^(-A).toNat

variable {b X Y n s t x y e u lo hi : Nat} {a A δ : Int}
  {r : Obstruction.Row} {D : Data} {f : Nat → Nat}

theorem divr_pos (hb : 2 ≤ b) (a : Int) : 0 < divr b a :=
  Nat.mul_pos (Nat.pow_pos (by omega)) (Nat.pow_pos (by omega))

private theorem pay_clock (hb : 2 ≤ b)
    (price : Quote (weight b) X (Y*scaled (weight b) n s) δ)
    (hs : s ≤ n) (ht : t ≤ n) (enough : (t : Int)+a ≤ s+δ) :
    divr b a*X ≤ num b a*Y*scaled (weight b) n t := by
  let z := weight b
  let i := (-δ).toNat
  let j := δ.toNat
  have lifted : Compare z X (Y*z.q^n) i (j+s) := by
    unfold Compare
    rw [Nat.pow_add,Nat.pow_add]
    calc
      _ = X*z.n^i*z.q^j*z.q^s := by ac_rfl
      _ ≤ Y*scaled z n s*z.q^i*z.n^j*z.q^s := Nat.mul_le_mul_right _ price
      _ = Y*(scaled z n s*z.q^s)*z.q^i*z.n^j := by ac_rfl
      _ = _ := by rw [scaled_exact hs]; ac_rfl
  have hz : z.Valid := OrderedCharge.valid hb
  have cmp := Compare.move hz lifted
    (by unfold i j; omega : i+(a.toNat+t) ≤ (-a).toNat+(j+s))
  change z.q^a.toNat*z.n^(-a).toNat*X ≤ z.n^a.toNat*z.q^(-a).toNat*Y*scaled z n t
  apply Nat.le_of_mul_le_mul_right _ (Nat.pow_pos hz.qpos (n:=t))
  calc
    _ = X*z.n^(-a).toNat*z.q^(a.toNat+t) := by rw [Nat.pow_add]; ac_rfl
    _ ≤ Y*z.q^n*z.q^(-a).toNat*z.n^(a.toNat+t) := cmp
    _ = z.n^a.toNat*z.q^(-a).toNat*Y*(z.n^t*z.q^n) := by rw [Nat.pow_add]; ac_rfl
    _ = _ := by rw [← scaled_exact ht]; ac_rfl

theorem Graph.charge (G : Graph r D) (hr : r ∈ Obstruction.rows)
    (big : JumpBounds r.b D) (cheap : a ≤ A)
    (move : (y:Int) ≤ Chart.positive r.b (-A) u x)
    (same : (y:Int)%↑(r.b-1) = Chart.positive r.b (-A) u x % ↑(r.b-1))
    (phase : ((x:Int)-u-A+1) % ↑(r.b-1) = (-(↑(2^(e+t)*r.x : Nat) : Int)) % ↑(r.b-1))
    (hx : row r.b D x < r.b^n) (hy : row r.b D y < r.b^n) (ht : u < r.b^n) :
    divr r.b a * potential r D n e (t+1) y ≤
    divr r.b a * potential r D n e t x + num r.b a*D.S*levelMass (weight r.b) r.b n u := by
  have hb : 2 ≤ r.b := Nat.le_trans (by decide) G.base
  have quote := G.step hr big same phase hx hy
  have cost := actual_le hb D move
  have pay := pay_clock hb quote (digits_power_bound hb hx) (digits_power_bound hb ht)
    (by omega : (digits r.b u:Int)+a ≤ ↑(digits r.b (row r.b D x))-actual r.b D x y)
  rw [Nat.mul_sub] at pay
  rw [Nat.add_comm (divr _ _ * potential _ _ _ _ _ _)]
  exact Nat.sub_le_iff_le_add.mp pay

theorem Graph.path (G : Graph r D) (hr : r ∈ Obstruction.rows)
    (big : JumpBounds r.b D) (cheap : a ≤ A) (span : lo ≤ hi)
    (clock : hi-lo ≤ r.b^n)
    (inside : ∀ t, lo ≤ t → t ≤ hi → row r.b D (f t) < r.b^n)
    (path : Portion r A lo hi f) :
    ∃ e, divr r.b a * potential r D n e hi (f hi) ≤
      divr r.b a * potential r D n e lo (f lo) +
      num r.b a*D.S*sumLevels (levelMass (weight r.b) r.b n) (hi-lo) := by
  obtain ⟨e,move,same,phase⟩ := path
  refine ⟨e,?_⟩
  have suffix (l : Nat) (start : lo ≤ l) (endtime : l ≤ hi) :
      divr r.b a * potential r D n e hi (f hi) ≤
      divr r.b a * potential r D n e l (f l) +
      num r.b a*D.S*sumLevels (levelMass (weight r.b) r.b n) (hi-l) := by
    suffices aux : ∀ m j, j+m=hi → lo ≤ j →
        divr r.b a * potential r D n e hi (f hi) ≤
        divr r.b a * potential r D n e j (f j) +
        num r.b a*D.S*sumLevels (levelMass (weight r.b) r.b n) m from
      aux (hi-l) l (Nat.add_sub_of_le endtime) start
    intro m
    induction m with
    | zero =>
      intro j h _
      rw [show j=hi by omega]
      exact Nat.le_add_right _ _
    | succ m ih =>
      intro j h live
      have one := G.charge hr big cheap (move j live (by omega)) (same j live (by omega))
        (phase j live (by omega)) (inside _ live (by omega))
        (inside (j+1) (by omega) (by omega)) (by omega)
      rw [show hi-1-j=m by omega] at one
      have post := ih (j+1) (by omega) (by omega)
      rw [sumLevels,Nat.mul_add]
      omega
  exact suffix lo (Nat.le_refl _) span

end Classification.General.RevBlock
