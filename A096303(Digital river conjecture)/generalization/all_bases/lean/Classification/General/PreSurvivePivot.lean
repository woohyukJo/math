import Classification.General.WideFinish

/-!
Track a trajectory of price g by the two-digit witness at price C.
The translation by g-C preserves the phase. In a loss its unshifted
input must itself lie above the pivot. This lets the original exact
recovery at g do all subsequent work.
-/
namespace Classification.General.PreSurvive

open WideTrack

variable {b t k Y : Nat} {C g p x y : Int} {U f : Nat → Int}

theorem translate (hb : 128 ≤ b) (price : C ≤ g) (pos : 0 ≤ x)
    (tag : Chart.Normal b g ⟨t,x⟩ p) (step : y = Chart.positive b g t x.toNat) :
    Chart.Normal b C ⟨t,x+(g-C)⟩ p ∧
    Chart.positive b C t (x+(g-C)).toNat ≤ y+(g-C) := by
  constructor
  · unfold Chart.Normal Chart.phase at tag ⊢
    simp only at tag ⊢
    rwa [show x+(g-C)-↑t+C-1=x-↑t+g-1 by omega]
  have sum := digits_add_le b x.toNat (g-C).toNat
  rw [show x.toNat+(g-C).toNat = (x+(g-C)).toNat by omega] at sum
  have small := digits_le_value (by omega : 2 ≤ b) (g-C).toNat
  unfold Chart.positive at step ⊢
  omega

/-- Just below Y, the translated state could be above Y. In that
case the deficit has at most two digits and the actual output
cannot fall below the window left by the witness. -/
theorem unshift (hb : 128 ≤ b) (cost : -(↑(b/4 : Nat):Int) ≤ C)
    (cap : g ≤ b) (pos : 0 ≤ x)
    (pivot : Recover.Pivot b k Y) (high : b+4 ≤ k)
    (before : t < Y) (near : Y ≤ t+(b-1)*k)
    (over : (Y:Int) ≤ x+(g-C)) (step : y = Chart.positive b g t x.toNat)
    (lost : y+(g-C)+↑(22*b : Nat) < (Y:Int)) :
    (Y:Int) ≤ x := by
  apply Int.le_of_not_gt
  intro left
  have room : 3*b ≤ b^2 := by
    rw [Nat.pow_two]
    exact Nat.mul_le_mul_right _ (by omega)
  have big := Nat.pow_le_pow_right (by omega : 0 < b) (by omega : 2 ≤ k)
  have state := pivot.before (by omega : x.toNat < Y) (by omega)
  have small := digits_power_bound pivot.hb (by omega : Y-1-x.toNat < b^2)
  have window := WideRecover.wide_space hb high
  have posR : 0 < Recover.radius b k := by
    unfold Recover.radius
    exact Nat.mul_pos (by omega) (by omega)
  have := Nat.le_mul_of_pos_right (b*k+20*b+1) posR
  have := Nat.mul_le_mul_right k (Nat.sub_le b 1)
  have clock := pivot.before before (by omega)
  unfold Chart.positive at step
  omega

/-- A failed comparison for the translated image gives a recovery
trial for the original path, with its own unchanged coefficient. -/
theorem loss (hb : 128 ≤ b) (cost : -(↑(b/4 : Nat):Int) ≤ C)
    (price : C ≤ g) (cap : g ≤ b) (w : Good b C p U)
    (tag : Chart.Normal b g ⟨t,f t⟩ p) (pos : 0 ≤ f t)
    (tracking : U t ≤ f t+(g-C)+↑(b^2 : Nat))
    (steps : ∀ j, t ≤ j → 0 ≤ f j → f (j+1) = Chart.positive b g j (f j).toNat)
    (lost : f (t+1)+(g-C)+↑(b^2 : Nat) < U (t+1)) :
    ∃ k Y, WideRecover.Trial b k Y t g f := by
  have step := steps t (Nat.le_refl _) pos
  obtain ⟨phase,move⟩ := translate hb price pos tag step
  let h := (f t+(g-C)).toNat+4
  have enough := pow_grows (by omega : 2 ≤ b) h
  obtain ⟨k,Y,high,_,div,nd,before,near,over,inside,_⟩ :=
    lost_pivot (h:=h) hb cost w phase (by omega) tracking rfl
      (by omega) (by unfold h; omega) (by unfold h at *; omega)
  have pivot : Recover.Pivot b k Y := ⟨by omega,by omega,div,nd⟩
  have := w.upper (t+1)
  have above := unshift hb cost cap pos pivot high before near over step (by omega)
  exact ⟨k,Y,pivot,hb,high,by omega,cap,before,near,above,by omega,by omega,
    fun i l _ => steps i l⟩

end Classification.General.PreSurvive
