import Classification.General.ExitDeficit

/-! A successful finite backward-clock computation forces a hit
of any sufficiently large power. Only the input before a step has
to be nonnegative. The signed comparison cannot escape the test by
falling below zero in the final cell. -/
namespace Classification.General.ExitEval

open PeakWord

variable {b h t u n v w η : Nat} {a z : Int} {x : Nat → Int}

def debt (P : Nat) (y : Int) : Nat := ((P:Int)-1-y).toNat

def Miss (b : Nat) (A : Int) (P t : Nat) (x : Nat → Int) :=
  (∀ i, t ≤ i → i ≤ P → x i < (P:Int)) ∧
  (∀ i, t ≤ i → i < P → 0 ≤ x i → x (i+1) = Chart.positive b A i (x i).toNat)

theorem Miss.tail {P : Nat} (m : Miss b a P t x) : Miss b a P (t+1) x :=
  ⟨fun i l h => m.1 i (by omega) h,fun i l h => m.2 i (by omega) h⟩

theorem fit (hb : 11 ≤ b) (hh : 6 ≤ h) : b^5+b < b^h := by
  have lower := Nat.pow_le_pow_right (by omega : 0 < b) (by decide : 1 ≤ 5)
  rw [Nat.pow_one] at lower
  have mul := Nat.mul_lt_mul_of_pos_right (by omega : 2 < b)
    (Nat.pow_pos (n:=5) (by omega : 0 < b))
  have wider := Nat.pow_le_pow_right (by omega : 0 < b) hh
  rw [Nat.pow_succ' (n:=5)] at wider
  omega

theorem actual (hb : 11 ≤ b) (hh : 6 ≤ h)
    (time : t+(u+1) = b^h) (miss : Miss b (a+η) (b^h) t x)
    (small : debt (b^h) (x t) < b^5+b) :
    (debt (b^h) (x (t+1)) : Int) =
      debt (b^h) (x t)+(digits b (debt (b^h) (x t)) : Int)-(a+η)-digits b u := by
  have base : 2 ≤ b := by omega
  have enough := fit hb hh
  have before := miss.1 t (Nat.le_refl _) (by omega)
  have after := miss.1 (t+1) (by omega) (by omega)
  have pos : 0 ≤ x t := by unfold debt at small; omega
  have step := miss.2 _ (Nat.le_refl _) (by omega) pos
  have place := digits_complement base h (x t).toNat (by omega)
  have clock := digits_complement base h t (by omega)
  rw [show b^h-1-t=u by omega] at clock
  rw [show b^h-1-(x t).toNat=debt (b^h) (x t) by unfold debt; omega] at place
  unfold Chart.positive at step
  have first : (debt (b^h) (x t) : Int) = ↑(b^h : Nat)-1-x t := by unfold debt; omega
  have last : (debt (b^h) (x (t+1)) : Int) = ↑(b^h : Nat)-1-x (t+1) := by unfold debt; omega
  omega

theorem final_step (hb : 11 ≤ b) (hh : 6 ≤ h) (shift : η < b) (clock : u < b^4)
    (time : t+u = b^h) (miss : Miss b (a+η) (b^h) t x)
    (neg : z < 0) (ok : success b a η u z = true)
    (small : (debt (b^h) (x t) : Int) ≤ z+η) : False := by
  rcases of_decide_eq_true ok with immediate|⟨one,last⟩
  · omega
  have step := actual (a:=a) (η:=η) hb hh
    (by omega : t+(u-1+1)=b^h) miss (by omega)
  rw [digits_small (by omega) (debt (b^h) (x t)) (by omega)] at step
  rw [sum4_eq (by omega) (by omega : u-1 < b^4)] at last
  omega

theorem impossible (hb : 11 ≤ b) (hh : 6 ≤ h) (shift : η < b)
    (clock : n ≤ b^4) (time : t+n = b^h) (miss : Miss b (a+η) (b^h) t x)
    (ok : wins b a η n v = true)
    (bound : debt (b^h) (x t) ≤ v+η) (same : Aligned b η (debt (b^h) (x t)) v) : False := by
  induction n generalizing t v with
  | zero => rw [wins] at ok; exact Bool.false_ne_true ok
  | succ u ih =>
    simp only [wins] at ok
    split at ok
    · rename_i small
      have step := actual hb hh time miss (by omega)
      obtain ⟨le,tag⟩ := update hb shift clock small bound same step
      split at ok
      · rename_i neg
        exact final_step hb hh shift clock (by omega : t+1+u = b^h) miss.tail neg ok le
      rename_i nonneg
      exact ih (by omega) (by omega : t+1+u = b^h) miss.tail ok (by omega)
        (tag (by omega))
    exact Bool.false_ne_true ok

end Classification.General.ExitEval
