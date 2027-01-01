import Classification.General.RevBlockRequest
import Classification.General.BlockWindow

/-! A reverse edge has just one clock slot. The actual output may
have an extra downward correction by a multiple of the digit modulus,
so we extract the offset from the output, rather than from the clock. -/
namespace Classification.General.RevBlock

open Block Mass
open OrderedCharge (Quote Compare weight)

def Legal (r : Obstruction.Row) (x i : Nat) (δ : Int) : Prop :=
  ((x : Int)+δ+1+↑(2^i*r.x%(r.b-1) : Nat)) % ↑(r.b-1) = 0

def target (r : Obstruction.Row) (D : Data) (i y : Nat) :=
  if D.size r.b ≤ y then D.C else D.table y (advance r i)

structure Graph (r : Obstruction.Row) (D : Data) : Prop where
  base : 11 ≤ r.b
  period : 0 < r.ell
  order : 0 < D.k
  width : 0 < D.W ∧ D.W < D.size r.b
  units : 0 < D.S
  cap : 0 < D.C
  cut : Quote (weight r.b) D.C D.S (-↑D.cut)
  prices : ∀ e : Int, -(D.cut : Int) < e → e ≤ D.high r.b →
    Quote (weight r.b) (D.price e) D.S e
  bound : ∀ x < D.size r.b, ∀ i < r.ell, D.table x i ≤ D.C
  zero : ∀ x < D.W, ∀ i < r.ell, D.table x i = 0
  free : ∀ x < D.size r.b, ∀ y, y+8*(r.b-1) ≤ x →
    ∀ i < r.ell, ∀ j < r.ell, D.table y j ≤ D.table x i
  edge : ∀ x < D.size r.b, ∀ i < r.ell, ∀ δ : Int,
    -↑(D.low r.b) ≤ δ → δ < D.cut → Legal r x i δ →
    ∀ y : Nat, trial r.b 0 x δ = y → target r D i y ≤ D.table x i + D.pay r.b (-δ)

variable {r : Obstruction.Row} {D : Data} {i x y e b t u : Nat} {δ A : Int}

theorem Graph.valid (G : Graph r D) : (weight r.b).Valid :=
  OrderedCharge.valid (Nat.le_trans (by decide) G.base)

theorem Graph.payment (G : Graph r D) (a : Int) :
    Quote (weight r.b) (D.pay r.b a) D.S a := by
  rw [Data.pay]
  split
  · next low => exact Quote.lower G.valid G.cut low
  split
  · next no high => exact G.prices a (by omega) high
  simp [Quote, Compare]

theorem Graph.all_edges (G : Graph r D) (hx : x < D.size r.b) (hi : i < r.ell)
    (law : Legal r x i δ) (step : trial r.b 0 x δ = y) :
    target r D i y ≤ D.table x i + D.pay r.b (-δ) := by
  have next : advance r i < r.ell := Nat.mod_lt _ G.period
  by_cases neg : δ < -↑(D.low r.b)
  · have hb := G.base
    have cap := digits_power_bound (by omega : 2 ≤ r.b) (show x < r.b^D.k from hx)
    rw [Data.low,Nat.add_mul,Nat.mul_comm D.k] at neg
    unfold trial at step
    have far : y+8*(r.b-1) ≤ x := by omega
    rw [target,if_neg (by omega)]
    exact Nat.le_trans (G.free x hx y far i hi _ next) (Nat.le_add_right _ _)
  by_cases full : (D.cut : Int) ≤ δ
  · rw [Data.pay,if_pos (by omega : -δ ≤ -↑D.cut)]
    apply Nat.le_trans _ (Nat.le_add_left _ _)
    unfold target
    split
    · exact Nat.le_refl _
    exact G.bound _ (by omega) _ next
  exact G.edge x hx i hi δ (by omega) (by omega) law y step

def actual (b : Nat) (D : Data) (x y : Nat) :=
  (y:Int) - x - digits b (residue b D x)

theorem trial_step (b : Nat) (D : Data) (x y : Nat) :
    trial b 0 (residue b D x) (actual b D x y) =
      (y:Int)-↑(row b D x*D.size b : Nat) := by
  have := decompose b D x
  unfold trial actual
  omega

theorem actual_le (hb : 2 ≤ b) (D : Data) (move : (y:Int) ≤ Chart.positive b (-A) u x) :
    actual b D x y ≤ (digits b (row b D x) : Int)-A-digits b u := by
  rw [Chart.positive,row_digits hb D x] at move
  unfold actual
  omega

private theorem digit_dvd (hb : 2 ≤ b) (x : Nat) :
    (↑(b-1 : Nat) : Int) ∣ (digits b x : Int) - x := by
  apply Int.dvd_of_emod_eq_zero
  rw [← Int.emod_eq_emod_iff_emod_sub_eq_zero,← Int.ofNat_emod,← Int.ofNat_emod,digits_mod hb]

theorem legal (hr : r ∈ Obstruction.rows) (D : Data)
    (same : (y:Int)%↑(r.b-1) = Chart.positive r.b (-A) u x % ↑(r.b-1))
    (phase : ((x:Int)-u-A+1) % ↑(r.b-1) = (-(↑(2^(e+t)*r.x : Nat) : Int)) % ↑(r.b-1)) :
    Legal r (residue r.b D x) (index r e t) (actual r.b D x y) := by
  have hb := (Obstruction.row_radix hr).1
  have base : 2 ≤ r.b := by omega
  let B := (↑(r.b-1 : Nat) : Int)
  have move : B ∣ (y:Int)-Chart.positive r.b (-A) u x :=
    Int.dvd_of_emod_eq_zero (Int.emod_eq_emod_iff_emod_sub_eq_zero.mp same)
  have visible : B ∣ ((x:Int)-u-A+1)-(-(↑(2^(e+t)*r.x : Nat) : Int)) :=
    Int.dvd_of_emod_eq_zero (Int.emod_eq_emod_iff_emod_sub_eq_zero.mp phase)
  have debit := Int.dvd_sub (digit_dvd base x) (digit_dvd base u)
  have cost := Int.dvd_sub debit (digit_dvd base (residue r.b D x))
  rw [Legal,index, Nat.add_comm t e,return_mod (Obstruction.row_period hr).hit,
    Int.ofNat_emod,Int.add_emod,Int.emod_emod,← Int.add_emod]
  apply Int.emod_eq_zero_of_dvd
  have h := Int.dvd_add (Int.dvd_add move cost) visible
  rw [show (residue r.b D x:Int)+actual r.b D x y+1+↑(2^(e+t)*r.x : Nat) =
    ((y:Int)-Chart.positive r.b (-A) u x+
      ((↑(digits r.b x):Int)-x-((↑(digits r.b u):Int)-u)-
        ((↑(digits r.b (residue r.b D x)):Int)-residue r.b D x)))+
    (((x:Int)-u-A+1)-(-(↑(2^(e+t)*r.x : Nat) : Int))) by unfold actual Chart.positive; omega]
  exact h

end Classification.General.RevBlock
