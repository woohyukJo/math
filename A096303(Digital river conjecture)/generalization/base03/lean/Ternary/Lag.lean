import Ternary.Kernel
namespace Ternary
open Base

/-- Translated strict lag below a diagonal. -/
structure Lag (k : Nat) (y : Nat → Int) : Prop where
  below : ∀ i ≤ 3^k, y i < i
  step : ∀ i < 3^k, y (i+1) + s i ≤ max (2*(k:Int)-1) ((F (y i).toNat : Int)+1)

def capHint (m i : Nat) := (m >>> (13*i))%8192

def capTest (m a i : Nat) : Bool :=
  decide (capHint m i < 6561) &&
    (decide (a+i ≤ capHint m (i+1)) ||
      (decide (15 ≤ capHint m (i+1)+ds (a+i)) &&
        allN (fun d => let x := capHint m i - d
                       decide (x+ds x+1 ≤ capHint m (i+1)+ds (a+i))) 17))

theorem capBlock {y : Nat → Int} (h : Lag 8 y) (m a : Nat)
    (bound : a+81 ≤ 6561) (ok : allN (capTest m a) 81 = true)
    (init : y a ≤ capHint m 0) : y (a+81) ≤ capHint m 81 := by
  suffices ∀ n ≤ 81, y (a+n) ≤ capHint m n from this 81 (by decide)
  intro n hn
  induction n with
  | zero => exact init
  | succ n ih =>
    have b := ih (by omega)
    have t := allN_spec ok n hn
    simp only [capTest,Bool.and_eq_true,Bool.or_eq_true,ds_eq,decide_eq_true_eq] at t
    rw [← Nat.add_assoc]
    rcases t.2 with e | e
    · have := h.below (a+n+1) (by change _ ≤ 6561; omega)
      omega
    have z := h.step (a+n) (by change _ < 6561; omega)
    unfold F at z
    by_cases l : capHint m n - (y (a+n)).toNat < 17
    · have u := of_decide_eq_true (allN_spec e.2 _ l)
      rw [show capHint m n - (capHint m n - (y (a+n)).toNat)=(y (a+n)).toNat by omega] at u
      omega
    have d := s_le_of_lt_pow 8 (y (a+n)).toNat (by change _ < 6561; omega)
    have u := of_decide_eq_true (allN_spec e.2 0 (by decide))
    omega

end Ternary
